import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareySingularSeries
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.WeightedSelberg

/-!
Holder exact Ramanujan identity for general moduli and the comb-averaged GRH `L^2` error bound
valid for arbitrary `(q, r)` including `gcd(q, r) > 1`.
-/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

/-- Holder's exact Ramanujan identity for EVERY modulus `M ≥ 1` and EVERY integer `a`:
`ramanujanSum M a / φ(M) = μ(M / gcd(a, M)) / φ(M / gcd(a, M))`. -/
lemma ramanujanSum_div_totient_eq {M : ℕ} (hM : 1 ≤ M) (a : ℕ) :
    ramanujanSum M a / (Nat.totient M : ℂ) =
      ((ArithmeticFunction.moebius (M / Nat.gcd a M) : ℝ) / (Nat.totient (M / Nat.gcd a M) : ℝ) : ℂ) := by
  haveI : NeZero M := ⟨by omega⟩
  set g : ℕ := Nat.gcd a M
  set m : ℕ := M / g
  set a' : ℕ := a / g
  have hgM : g ∣ M := Nat.gcd_dvd_right a M
  have hga : g ∣ a := Nat.gcd_dvd_left a M
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right a hM
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hM hgM) hg1
  haveI : NeZero m := ⟨by omega⟩
  have hmM : m ∣ M := Nat.div_dvd_of_dvd hgM
  have hcop_am : Nat.Coprime a' m := by
    have h := Nat.coprime_div_gcd_div_gcd hg1 (m := a) (n := M)
    exact h
  -- Rewrite ramanujanSum M a as sum over (ZMod M)ˣ
  have hsum_units : ∀ (N : ℕ) [NeZero N] (b : ℕ),
      ramanujanSum N b = ∑ v : (ZMod N)ˣ, e (((((v : ZMod N).val) * b : ℕ) : ℝ) / (N : ℝ)) := by
    intro N _ b
    unfold ramanujanSum
    refine Finset.sum_bij (fun k hk => ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2)
      (fun _ _ => Finset.mem_univ _) (fun x hx y hy hxy => ?_) (fun v _ => ?_) (fun k hk => ?_)
    · have hval := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) hxy
      simp only [ZMod.coe_unitOfCoprime] at hval
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
      have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
      by_cases hN_eq : N = 1
      · omega
      · have hxlt : x < N := by
          by_contra hge; have hxN : x = N := by omega
          have hcop := (Finset.mem_filter.mp hx).2; rw [hxN] at hcop
          have := (Nat.coprime_self N).mp hcop; omega
        have hylt : y < N := by
          by_contra hge; have hyN : y = N := by omega
          have hcop := (Finset.mem_filter.mp hy).2; rw [hyN] at hcop
          have := (Nat.coprime_self N).mp hcop; omega
        have h1 := congrArg ZMod.val hval
        rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at h1
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
      let k := if (v : ZMod N).val = 0 then N else (v : ZMod N).val
      have hk_cop : Nat.Coprime k N := by
        have hv_cop : Nat.Coprime (v : ZMod N).val N := (ZMod.isUnit_iff_coprime _ N).mp (by simpa using v.isUnit)
        dsimp only [k]; split_ifs with h0
        · rw [h0] at hv_cop; have hN1' := (Nat.coprime_zero_left N).mp hv_cop; rw [hN1']; exact Nat.coprime_one_left 1
        · exact hv_cop
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk_cop⟩, ?_⟩
      · dsimp only [k]; split_ifs <;> omega
      · dsimp only [k]; split_ifs with h0
        · exact le_rfl
        · exact (ZMod.val_lt (v : ZMod N)).le
      · apply Units.ext; simp only [ZMod.coe_unitOfCoprime]
        dsimp only [k]; split_ifs with h0
        · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val (v : ZMod N), h0, Nat.cast_zero]
        · exact ZMod.natCast_zmod_val (v : ZMod N)
    · have hmod : (((ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2 : (ZMod N)ˣ) : ZMod N).val) = k % N := by
        simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      rw [hmod]
      have h1 : (k : ℝ) = ((k % N : ℕ) : ℝ) + (N : ℝ) * ((k / N : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div k N).symm
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
      set sh : ℤ := (((k / N) * b : ℕ) : ℤ)
      have heq : (((k * b : ℕ) : ℝ) / (N : ℝ)) = (((((k % N) * b : ℕ) : ℝ) / (N : ℝ))) + (sh : ℝ) := by
        dsimp only [sh]
        rw [Int.cast_natCast, Nat.cast_mul k b, h1, Nat.cast_mul (k % N) b, Nat.cast_mul (k / N) b]
        field_simp [hNne]
      rw [heq, e_periodic]
  -- Group v : (ZMod M)ˣ by proj(v) = ZMod.unitsMap hmM v : (ZMod m)ˣ!
  let proj : (ZMod M)ˣ →* (ZMod m)ˣ := ZMod.unitsMap hmM
  have hsurj : Function.Surjective proj := ZMod.unitsMap_surjective hmM
  have hfib_card : ∀ u : (ZMod m)ˣ, (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = u)).card * Nat.totient m = Nat.totient M := by
    intro u
    obtain ⟨v₀, rfl⟩ := hsurj u
    have hbij : (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = proj v₀)).card =
        (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = 1)).card := by
      refine Finset.card_bij (fun v _ => v * v₀⁻¹) (fun v hv => ?_) (fun a _ b _ h => mul_right_cancel h)
        (fun k hk => ⟨k * v₀, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [map_mul, map_inv, hv, mul_inv_cancel]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [map_mul, hk, one_mul]
    have htot_eq : (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = 1)).card * Fintype.card (ZMod m)ˣ =
        Fintype.card (ZMod M)ˣ := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := proj) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have heq_all : ∀ w ∈ (Finset.univ : Finset (ZMod m)ˣ),
          (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = w)).card =
          (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = 1)).card := by
        intro w _; obtain ⟨v₁, rfl⟩ := hsurj w
        refine Finset.card_bij (fun v _ => v * v₁⁻¹) (fun v hv => ?_) (fun a _ b _ h => mul_right_cancel h)
          (fun k hk => ⟨k * v₁, ?_, by simp⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [map_mul, map_inv, hv, mul_inv_cancel]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rw [map_mul, hk, one_mul]
      rw [Finset.sum_congr rfl heq_all, Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.card_univ, mul_comm] at hpart
      exact hpart.symm
    rw [hbij, ← ZMod.card_units_eq_totient m, ← ZMod.card_units_eq_totient M]
    exact htot_eq
  have hval_e : ∀ v : (ZMod M)ˣ,
      e (((((v : ZMod M).val) * a : ℕ) : ℝ) / (M : ℝ)) =
      e ((((((proj v : (ZMod m)ˣ) : ZMod m).val) * a' : ℕ) : ℝ) / (m : ℝ)) := by
    intro v
    have hcast : ((proj v : (ZMod m)ˣ) : ZMod m) = ((v : ZMod M).val : ZMod m) := by
      dsimp only [proj]
      rw [ZMod.unitsMap_val]
      conv_lhs => rw [← ZMod.natCast_zmod_val (v : ZMod M)]
      rw [ZMod.cast_natCast hmM]
    have hmod : (((proj v : (ZMod m)ˣ) : ZMod m).val) = (v : ZMod M).val % m := by
      rw [hcast, ZMod.val_natCast]
    rw [hmod]
    have ha_eq : (a : ℝ) / (M : ℝ) = (a' : ℝ) / (m : ℝ) := by
      have h1 : g * a' = a := Nat.mul_div_cancel' hga
      have h2 : g * m = M := Nat.mul_div_cancel' hgM
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      rw [div_eq_div_iff hMR hmR]
      have : ((a * m : ℕ) : ℝ) = ((a' * M : ℕ) : ℝ) := by
        exact_mod_cast (by calc a * m = (g * a') * m := by rw [h1]
          _ = a' * (g * m) := by ring
          _ = a' * M := by rw [h2])
      push_cast at this; exact this
    have hdiv : ((v : ZMod M).val : ℝ) = (((v : ZMod M).val % m : ℕ) : ℝ) + (m : ℝ) * (((v : ZMod M).val / m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div (v : ZMod M).val m).symm
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    set sh : ℤ := ((((v : ZMod M).val / m) * a' : ℕ) : ℤ)
    have harg : (((((v : ZMod M).val) * a : ℕ) : ℝ) / (M : ℝ)) =
        (((((v : ZMod M).val % m) * a' : ℕ) : ℝ) / (m : ℝ)) + (sh : ℝ) := by
      dsimp only [sh]
      rw [Int.cast_natCast, Nat.cast_mul ((v : ZMod M).val) a, mul_div_assoc, ha_eq, ← mul_div_assoc, hdiv,
        Nat.cast_mul ((v : ZMod M).val % m) a', Nat.cast_mul ((v : ZMod M).val / m) a']
      field_simp [hmR]
    rw [harg, e_periodic]
  have hram_M : ramanujanSum M a =
      (((Nat.totient M : ℝ) / (Nat.totient m : ℝ) : ℝ) : ℂ) * ramanujanSum m a' := by
    rw [hsum_units M a, hsum_units m a']
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hinner : ∀ u ∈ (Finset.univ : Finset (ZMod m)ˣ),
        ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = u), e (((((v : ZMod M).val) * a : ℕ) : ℝ) / (M : ℝ)) =
        (((Nat.totient M : ℝ) / (Nat.totient m : ℝ) : ℝ) : ℂ) * e (((((u : ZMod m).val) * a' : ℕ) : ℝ) / (m : ℝ)) := by
      intro u _
      have hcongr : ∀ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = u),
          e (((((v : ZMod M).val) * a : ℕ) : ℝ) / (M : ℝ)) = e (((((u : ZMod m).val) * a' : ℕ) : ℝ) / (m : ℝ)) := by
        intro v hv; rw [hval_e v, (Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfc := hfib_card u
      have htot_m_ne : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm1).ne'
      have hR : ((Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = u)).card : ℝ) =
          (Nat.totient M : ℝ) / (Nat.totient m : ℝ) := by
        rw [eq_div_iff htot_m_ne]; exact_mod_cast hfc
      rw [← hR]; simp
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  -- Evaluate ramanujanSum m a' = ramanujanSum m 1 = μ(m) using coprimality (a', m) = 1!
  have hram_m : ramanujanSum m a' = (ArithmeticFunction.moebius m : ℂ) := by
    have hperm : ramanujanSum m a' = ramanujanSum m 1 := by
      rw [hsum_units m a', hsum_units m 1]
      let u_a : (ZMod m)ˣ := ZMod.unitOfCoprime a' hcop_am
      refine Finset.sum_bij (fun u _ => u * u_a) (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => mul_right_cancel h) (fun w _ => ⟨w * u_a⁻¹, Finset.mem_univ _, by simp⟩) (fun u _ => ?_)
      have hmod : (((u * u_a : (ZMod m)ˣ) : ZMod m).val) = ((u : ZMod m).val * a') % m := by
        rw [Units.val_mul, ZMod.coe_unitOfCoprime]
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod m)]
        rw [← Nat.cast_mul, ZMod.val_natCast]
      rw [hmod, mul_one]
      have hdiv : (((u : ZMod m).val * a' : ℕ) : ℝ) = ((((u : ZMod m).val * a') % m : ℕ) : ℝ) +
          (m : ℝ) * ((((u : ZMod m).val * a') / m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div ((u : ZMod m).val * a') m).symm
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      set sh : ℤ := ((((u : ZMod m).val * a') / m : ℕ) : ℤ)
      have harg : ((((u : ZMod m).val * a' : ℕ) : ℝ) / (m : ℝ)) =
          (((((u : ZMod m).val * a') % m : ℕ) : ℝ) / (m : ℝ)) + (sh : ℝ) := by
        dsimp only [sh]; rw [Int.cast_natCast, hdiv]; field_simp [hmR]
      rw [harg, e_periodic]
    rw [hperm, ramanujanSum_eq_moebius_sum hm1 1]
    have h1m : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hne; rw [if_neg (fun h => hne (Nat.dvd_one.mp h))]
    · intro h; exact absurd h1m h
  rw [hram_M, hram_m]
  have htotM_ne : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM).ne'
  have htotm_ne : (Nat.totient m : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm1).ne'
  push_cast
  field_simp [htotM_ne, htotm_ne]

/-- Comb-averaged GRH `L^2` major-arc error bound for ARBITRARY `q, r` (including `gcd(q, r) > 1`!). -/
theorem comb_delta_L2_bound (hGRH : GRHProp) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ (X q r c : ℕ) (Δ : ℝ),
      1000 ≤ X → 1 ≤ q → 1 ≤ r → q * r ≤ X → 0 < Δ → 1 / (2 * Δ) ≤ (X : ℝ) / 100 → 1 ≤ 1 / (2 * Δ) →
      ∑ j ∈ Finset.range q,
        ∫ θ in (-Δ)..Δ,
          ‖P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
            ((ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
              (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) : ℂ) * vSum X θ‖ ^ 2 ≤
      C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_W, hCW_pos, hCW⟩ := selberg_imprimitive_weighted_L2 hGRH
  refine ⟨20 * C_W + 2000, by positivity, ?_⟩
  intro X q r c Δ hX hq1 hr1 hqrX hΔpos hhX hh1
  set M : ℕ := q * r
  have hM1 : 1 ≤ M := Nat.mul_pos hq1 hr1
  haveI : NeZero M := ⟨by omega⟩
  set h : ℝ := 1 / (2 * Δ)
  have hh_pos : 0 < h := by linarith
  have hΔ_eq : Δ = 1 / (2 * h) := by dsimp only [h]; field_simp [hΔpos.ne']
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog_sq_le : (Real.log (X : ℝ)) ^ 2 ≤ 4 * (X : ℝ) := by
    have hsq : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have h1 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hXpos)).trans (by linarith)
      rw [Real.log_sqrt hXpos.le] at h1; linarith
    have h2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by linarith)]) hsq 2
    rw [mul_pow, Real.sq_sqrt hXpos.le] at h2; linarith
  -- Define character sums S_χ(θ) and non-coprime remainder P_bad_j(θ)
  let S_χ (χ : DirichletCharacter ℂ M) (θ : ℝ) : ℂ :=
    ∑ n ∈ Finset.Icc 1 X,
      ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
        (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) * e ((n : ℝ) * θ)
  let P_cop (j : ℕ) (θ : ℝ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n M),
      ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / (M : ℝ)) + θ))
  let P_bad (j : ℕ) (θ : ℝ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n M),
      ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / (M : ℝ)) + θ))
  let coef (j : ℕ) : ℂ :=
    ((ArithmeticFunction.moebius (M / Nat.gcd (c + r * j) M) : ℝ) /
      (Nat.totient (M / Nat.gcd (c + r * j) M) : ℝ) : ℂ)
  -- Step 1: Pointwise bound on P_bad j θ (≤ 4 (log X)^2)
  have hP_bad_le : ∀ j θ, ‖P_bad j θ‖ ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
    intro j θ
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n M),
        ‖((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / (M : ℝ)) + θ))‖ ≤
        ∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n M), ArithmeticFunction.vonMangoldt n := by
      calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n M), ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_e, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)]
            exact (mul_le_mul_of_nonneg_right (tentW_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega)))
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact h1.trans (euler_loss_sum_le (by omega) hM1 hqrX)
  -- Step 2: Character expansion of P_cop j θ - coef j * vSum X θ!
  let A (θ : ℝ) (v : (ZMod M)ˣ) : ℂ :=
    (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * S_χ χ θ
  have hcop_expand : ∀ (j : ℕ) (θ : ℝ),
      P_cop j θ - coef j * vSum X θ =
      ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v := by
    intro j θ
    -- Expand RHS by swapping v and χ
    have hRHS : ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v =
        (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
          (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) * S_χ χ θ := by
      dsimp only [A]
      simp_rw [← mul_assoc, mul_comm (e _) (1 / (Nat.totient M : ℂ)), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
    -- Compute P_cop j θ using character orthogonality
    have hPcop_eq : P_cop j θ =
        (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
          (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) *
          (∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) := by
      -- Swap χ and n, then use DirichletCharacter.sum_char_inv_mul_char_eq!
      have hswap :
          (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
            (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) *
            (∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) =
          ∑ n ∈ Finset.Icc 1 X,
            ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
            ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
              (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) := by
        have hLHS :
            (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
              (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) *
              (∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) =
            ∑ χ : DirichletCharacter ℂ M, ∑ v : (ZMod M)ˣ, ∑ n ∈ Finset.Icc 1 X,
              (1 / (Nat.totient M : ℂ)) *
                (e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹ *
                  (((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        have hRHS' :
            ∑ n ∈ Finset.Icc 1 X,
              ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
              ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
                (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) =
            ∑ n ∈ Finset.Icc 1 X, ∑ v : (ZMod M)ˣ, ∑ χ : DirichletCharacter ℂ M,
              (1 / (Nat.totient M : ℂ)) *
                (e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹ *
                  (((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ))) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => by rw [Complex.ofReal_mul]; ring
        rw [hLHS, hRHS']
        calc ∑ χ : DirichletCharacter ℂ M, ∑ v : (ZMod M)ˣ, ∑ n ∈ Finset.Icc 1 X,
              (1 / (Nat.totient M : ℂ)) *
                (e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹ *
                  (((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)))
            = ∑ v : (ZMod M)ˣ, ∑ χ : DirichletCharacter ℂ M, ∑ n ∈ Finset.Icc 1 X, _ := Finset.sum_comm
          _ = ∑ v : (ZMod M)ˣ, ∑ n ∈ Finset.Icc 1 X, ∑ χ : DirichletCharacter ℂ M, _ :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      dsimp only [P_cop]
      have hred_sum :
          ∑ n ∈ Finset.Icc 1 X,
            ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
            ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
              (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) =
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n M),
            ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
            ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
              (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnc => ?_
        have hncop : ¬ Nat.Coprime n M := fun hc => hnc (Finset.mem_filter.mpr ⟨hn, hc⟩)
        have hzero : ∀ v : (ZMod M)ˣ, (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M)) = 0 := fun v => by
          rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) v.isUnit (n : ZMod M), if_neg]
          intro heq
          have hu : IsUnit (n : ZMod M) := heq ▸ v.isUnit
          exact hncop ((ZMod.isUnit_iff_coprime n M).mp hu)
        simp only [hzero, mul_zero, Finset.sum_const_zero]
      rw [hred_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hcop : Nat.Coprime n M := (Finset.mem_filter.mp hn).2
      have htot_ne : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
      let v_n : (ZMod M)ˣ := ZMod.unitOfCoprime n hcop
      have hsum_v : (1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ,
          e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
            (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M)) =
          e (((n : ℝ) * ((c + r * j : ℕ) : ℝ)) / (M : ℝ)) := by
        have horth : ∀ v : (ZMod M)ˣ,
            (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M)) =
            if v = v_n then (Nat.totient M : ℂ) else 0 := fun v => by
          rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) v.isUnit (n : ZMod M)]
          have hiff : (v : ZMod M) = (n : ZMod M) ↔ v = v_n := by
            constructor
            · intro heq; apply Units.ext; rw [heq]; simp [v_n]
            · intro heq; rw [heq]; simp [v_n]
          simp only [hiff]
        simp_rw [horth]
        rw [Finset.sum_eq_single v_n]
        · rw [if_pos rfl, ← mul_assoc, mul_comm (1 / _) _, mul_assoc, one_div_mul_cancel htot_ne, mul_one]
          have hmod : ((v_n : (ZMod M)ˣ) : ZMod M).val = n % M := by simp [v_n, ZMod.val_natCast]
          rw [hmod]
          have hdiv : (n : ℝ) = ((n % M : ℕ) : ℝ) + (M : ℝ) * ((n / M : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mod_add_div n M).symm
          have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
          set sh : ℤ := (((n / M) * (c + r * j) : ℕ) : ℤ)
          have harg : ((n : ℝ) * ((c + r * j : ℕ) : ℝ)) / (M : ℝ) =
              ((((n % M) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) + (sh : ℝ) := by
            dsimp only [sh]
            rw [Int.cast_natCast, hdiv, Nat.cast_mul (n % M) (c + r * j), Nat.cast_mul (n / M) (c + r * j)]
            field_simp [hMR]
          rw [harg, e_periodic]
        · intro v _ hne; rw [if_neg hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ v_n) h
      rw [hsum_v, mul_add, e_add, mul_div_assoc]; ring
    -- Compute the χ = 1 subtraction: (1 / φ(M)) * (∑ v, e(v a_j / M)) * vSum X θ = coef j * vSum X θ!
    have hmain_sub :
        (1 / (Nat.totient M : ℂ)) * (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * (1 : DirichletCharacter ℂ M) (v : ZMod M)⁻¹) =
        coef j := by
      have hv_inv_unit : ∀ v : (ZMod M)ˣ, IsUnit ((v : ZMod M)⁻¹) := fun v =>
        isUnit_iff_exists_inv.mpr ⟨(v : ZMod M), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ v.isUnit⟩
      have h1 : ∀ v : (ZMod M)ˣ, (1 : DirichletCharacter ℂ M) (v : ZMod M)⁻¹ = 1 := fun v => by
        rw [MulChar.one_apply (hv_inv_unit v)]
      simp_rw [h1, mul_one]
      have hram_eq : ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
          ramanujanSum M (c + r * j) := by
        unfold ramanujanSum
        symm
        refine Finset.sum_bij (fun k hk => ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2)
          (fun _ _ => Finset.mem_univ _) (fun x hx y hy hxy => ?_) (fun v _ => ?_) (fun k hk => ?_)
        · have hval := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hxy
          simp only [ZMod.coe_unitOfCoprime] at hval
          have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
          have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
          by_cases hM_eq : M = 1
          · omega
          · have hxlt : x < M := by
              by_contra hge; have hxM : x = M := by omega
              have hcop := (Finset.mem_filter.mp hx).2; rw [hxM] at hcop
              have := (Nat.coprime_self M).mp hcop; omega
            have hylt : y < M := by
              by_contra hge; have hyM : y = M := by omega
              have hcop := (Finset.mem_filter.mp hy).2; rw [hyM] at hcop
              have := (Nat.coprime_self M).mp hcop; omega
            have h1' := congrArg ZMod.val hval
            rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at h1'
        · let k := if (v : ZMod M).val = 0 then M else (v : ZMod M).val
          have hk_cop : Nat.Coprime k M := by
            have hv_cop : Nat.Coprime (v : ZMod M).val M := (ZMod.isUnit_iff_coprime _ M).mp (by simpa using v.isUnit)
            dsimp only [k]; split_ifs with h0
            · rw [h0] at hv_cop; have hM1' := (Nat.coprime_zero_left M).mp hv_cop; rw [hM1']; exact Nat.coprime_one_left 1
            · exact hv_cop
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk_cop⟩, ?_⟩
          · dsimp only [k]; split_ifs <;> omega
          · dsimp only [k]; split_ifs with h0
            · exact le_rfl
            · exact (ZMod.val_lt (v : ZMod M)).le
          · apply Units.ext; simp only [ZMod.coe_unitOfCoprime]
            dsimp only [k]; split_ifs with h0
            · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val (v : ZMod M), h0, Nat.cast_zero]
            · exact ZMod.natCast_zmod_val (v : ZMod M)
        · have hmod : (((ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2 : (ZMod M)ˣ) : ZMod M).val) = k % M := by
            simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
          rw [hmod]
          have hdiv : (k : ℝ) = ((k % M : ℕ) : ℝ) + (M : ℝ) * ((k / M : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mod_add_div k M).symm
          have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
          set sh : ℤ := (((k / M) * (c + r * j) : ℕ) : ℤ)
          have harg : (((k * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
              (((((k % M) * (c + r * j) : ℕ) : ℝ) / (M : ℝ))) + (sh : ℝ) := by
            dsimp only [sh]
            rw [Int.cast_natCast, Nat.cast_mul k (c + r * j), hdiv, Nat.cast_mul (k % M) (c + r * j), Nat.cast_mul (k / M) (c + r * j)]
            field_simp [hMR]
          rw [harg, e_periodic]
      rw [hram_eq, one_div_mul_eq_div, ramanujanSum_div_totient_eq hM1 (c + r * j)]
    rw [hRHS, hPcop_eq]
    have hS_split : ∀ χ : DirichletCharacter ℂ M,
        S_χ χ θ = (∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) -
          (if χ = 1 then vSum X θ else 0) := by
      intro χ
      dsimp only [S_χ, vSum]
      split_ifs with h1
      · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
      · rw [sub_zero]; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hS_split, mul_sub, Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ M)]
    · rw [if_pos rfl, ← mul_assoc, hmain_sub]
    · intro χ _ hne; rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 3: Exact Parseval in j ∈ Finset.range q + fiber Cauchy-Schwarz (valid for ALL q, r including gcd(q, r) > 1!)
  have hcomb_pt : ∀ θ : ℝ,
      ∑ j ∈ Finset.range q, ‖P_cop j θ - coef j * vSum X θ‖ ^ 2 ≤
      ((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 := by
    intro θ
    simp_rw [hcop_expand]
    -- Group v : (ZMod M)ˣ by its residue u = (v : ZMod M).val % q ∈ Finset.range q!
    let B (u : ℕ) : ℂ :=
      ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u),
        e (((((v : ZMod M).val) * c : ℕ) : ℝ) / (M : ℝ)) * A θ v
    have hgroup : ∀ j ∈ Finset.range q,
        ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v =
        ∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u := by
      intro j _
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := fun v : (ZMod M)ˣ => (v : ZMod M).val % q)
        (t := Finset.range q) (fun v _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1))]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [B]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hmod : (v : ZMod M).val % q = u := (Finset.mem_filter.mp hv).2
      have hdiv : ((v : ZMod M).val : ℝ) = (u : ℝ) + (q : ℝ) * (((v : ZMod M).val / q : ℕ) : ℝ) := by
        have := (Nat.mod_add_div (v : ZMod M).val q).symm; rw [hmod] at this; exact_mod_cast this
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      set sh : ℤ := ((((v : ZMod M).val / q) * j : ℕ) : ℤ)
      have harg : (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
          (((u * j : ℕ) : ℝ) / (q : ℝ) + (((((v : ZMod M).val) * c : ℕ) : ℝ) / (M : ℝ))) + (sh : ℝ) := by
        dsimp only [M, sh]
        rw [Int.cast_natCast, Nat.cast_mul ((v : ZMod M).val) (c + r * j), Nat.cast_add, Nat.cast_mul r j,
          Nat.cast_mul q r, Nat.cast_mul u j, Nat.cast_mul ((v : ZMod M).val) c, Nat.cast_mul ((v : ZMod M).val / q) j]
        have h1 : ((v : ZMod M).val : ℝ) * ((c : ℝ) + (r : ℝ) * (j : ℝ)) / ((q : ℝ) * (r : ℝ)) =
            ((v : ZMod M).val : ℝ) * (c : ℝ) / ((q : ℝ) * (r : ℝ)) + ((v : ZMod M).val : ℝ) * (j : ℝ) / (q : ℝ) := by
          field_simp [hqR, hrR]
        rw [h1, hdiv]; field_simp [hqR, hrR]; ring
      have heq : e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
          e (((u * j : ℕ) : ℝ) / (q : ℝ)) * e (((((v : ZMod M).val) * c : ℕ) : ℝ) / (M : ℝ)) := by
        rw [harg, e_periodic, e_add]
      rw [heq, mul_assoc]
    have hparseval_j :
        ∑ j ∈ Finset.range q, ‖∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v‖ ^ 2 =
        (q : ℝ) * ∑ u ∈ Finset.range q, ‖B u‖ ^ 2 := by
      have hcongr :
          ∑ j ∈ Finset.range q, ‖∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v‖ ^ 2 =
          ∑ j ∈ Finset.range q, ‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [hgroup j hj]
      rw [hcongr]
      have hC : ((∑ j ∈ Finset.range q, ‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u‖ ^ 2 : ℝ) : ℂ) =
          (((q : ℝ) * ∑ u ∈ Finset.range q, ‖B u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
        have h1 : ∀ j : ℕ, ((‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u‖ ^ 2 : ℝ) : ℂ) =
            ∑ u₁ ∈ Finset.range q, ∑ u₂ ∈ Finset.range q,
              B u₁ * starRingEnd ℂ (B u₂) * e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) := fun j => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [map_mul, ← e_neg]
          have he : e (((u₁ * j : ℕ) : ℝ) / (q : ℝ)) * e (-(((u₂ * j : ℕ) : ℝ) / (q : ℝ))) =
              e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
            rw [← e_add]; congr 1; push_cast; ring
          calc _ = (B u₁ * starRingEnd ℂ (B u₂)) * (e (((u₁ * j : ℕ) : ℝ) / (q : ℝ)) * e (-(((u₂ * j : ℕ) : ℝ) / (q : ℝ)))) := by ring
            _ = _ := by rw [he]
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ u₁ ∈ Finset.range q,
            ∑ j ∈ Finset.range q, ∑ u₂ ∈ Finset.range q,
              B u₁ * starRingEnd ℂ (B u₂) * e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
            (q : ℂ) * ((‖B u₁‖ ^ 2 : ℝ) : ℂ) := by
          intro u₁ hu₁
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single u₁]
          · simp only [sub_self, zero_mul, Int.cast_zero, zero_div, e_zero, mul_one,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · intro u₂ hu₂ hne
            rw [← Finset.mul_sum]
            set ζ : ℂ := e ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))
            have hζ_ne : ζ ≠ 1 := by
              intro h1'
              have hnorm := norm_one_sub_e ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))
              rw [show e _ = ζ from rfl, h1', sub_self, norm_zero] at hnorm
              have hsin0 : Real.sin (Real.pi * ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))) = 0 := abs_eq_zero.mp (by linarith)
              rw [Real.sin_eq_zero_iff] at hsin0
              obtain ⟨k, hk⟩ := hsin0
              have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
              have hk' : (k : ℝ) * (q : ℝ) = (((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) := by
                have := mul_right_cancel₀ Real.pi_ne_zero (by linarith : (k : ℝ) * Real.pi = ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ)) * Real.pi)
                field_simp [hqR] at this; exact this
              have hkZ : k * (q : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) := by exact_mod_cast hk'
              have hu1' := Finset.mem_range.mp hu₁
              have hu2' := Finset.mem_range.mp hu₂
              have hk0 : k = 0 := by
                by_contra hkne
                have habs : 1 ≤ |k| := Int.one_le_abs hkne
                have h1'' : (q : ℤ) ≤ |k| * (q : ℤ) := by nlinarith
                have h2'' : |k * (q : ℤ)| < (q : ℤ) := by rw [hkZ]; exact abs_lt.mpr ⟨by omega, by omega⟩
                rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (q : ℤ) by omega)] at h2''; omega
              subst hk0; simp at hkZ; exact hne (by omega)
            have hpow : ∀ j : ℕ, e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) = ζ ^ j := fun j => by
              induction j with
              | zero => simp [e_zero]
              | succ m ih => rw [pow_succ, ← ih]; dsimp [ζ]; rw [← e_add]; congr 1; push_cast; ring
            simp_rw [hpow]
            have hgeom : (1 - ζ) * ∑ j ∈ Finset.range q, ζ ^ j = 0 := by
              rw [mul_comm, geom_sum_mul_neg]
              have hζq : ζ ^ q = 1 := by
                rw [← hpow q]
                have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
                have harg : ((((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) = (((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) := by
                  push_cast; field_simp [hqR]
                rw [harg, e_int]
              rw [hζq, sub_self]
            rw [(mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne.symm), mul_zero]
          · intro h; exact absurd hu₁ h
        rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
      exact_mod_cast hC
    -- Fiber size ≤ r for EVERY u < q!
    have hfib_le : ∀ u ∈ Finset.range q,
        ‖B u‖ ^ 2 ≤ (r : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u), ‖A θ v‖ ^ 2 := by
      intro u _
      let F := Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u)
      have hcard_F : F.card ≤ r := by
        have hinj : F.card = (F.image (fun v : (ZMod M)ˣ => (v : ZMod M).val / q)).card := by
          symm; refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq => ?_
          have hm1 : (v₁ : ZMod M).val % q = u := (Finset.mem_filter.mp hv₁).2
          have hm2 : (v₂ : ZMod M).val % q = u := (Finset.mem_filter.mp hv₂).2
          have hval_eq : (v₁ : ZMod M).val = (v₂ : ZMod M).val := by
            rw [← Nat.mod_add_div (v₁ : ZMod M).val q, ← Nat.mod_add_div (v₂ : ZMod M).val q, hm1, hm2, heq]
          exact Units.ext ((ZMod.val_injective M) hval_eq)
        rw [hinj]
        refine (Finset.card_le_card (s := F.image (fun v : (ZMod M)ˣ => (v : ZMod M).val / q)) (t := Finset.range r) ?_).trans (by simp)
        intro t ht
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
        have hvlt : (v : ZMod M).val < q * r := ZMod.val_lt (v : ZMod M)
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hvlt)
      have htri : ‖B u‖ ≤ ∑ v ∈ F, ‖A θ v‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => by rw [norm_mul, norm_e, one_mul])
      have hcs : (∑ v ∈ F, ‖A θ v‖) ^ 2 ≤ (F.card : ℝ) * ∑ v ∈ F, ‖A θ v‖ ^ 2 := by
        simpa [one_mul, mul_one] using sq_sum_le_card_mul_sum_sq (s := F) (f := fun v => ‖A θ v‖)
      calc ‖B u‖ ^ 2 ≤ (∑ v ∈ F, ‖A θ v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (F.card : ℝ) * ∑ v ∈ F, ‖A θ v‖ ^ 2 := hcs
        _ ≤ (r : ℝ) * ∑ v ∈ F, ‖A θ v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_F) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    -- Character Plancherel: ∑ v : (ZMod M)ˣ, ‖A θ v‖^2 = (1 / φ(M)) * ∑ χ, ‖S_χ χ θ‖^2!
    have hplanch : ∑ v : (ZMod M)ˣ, ‖A θ v‖ ^ 2 =
        (1 / (Nat.totient M : ℝ)) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 := by
      have htot_ne : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
      have hC : ((∑ v : (ZMod M)ˣ, ‖A θ v‖ ^ 2 : ℝ) : ℂ) =
          (((1 / (Nat.totient M : ℝ)) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_natCast, Complex.ofReal_sum]
        have hv_inv_unit : ∀ v : (ZMod M)ˣ, IsUnit ((v : ZMod M)⁻¹) := fun v =>
          isUnit_iff_exists_inv.mpr ⟨(v : ZMod M), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ v.isUnit⟩
        have hnorm_unit : ∀ (χ : DirichletCharacter ℂ M) (x : ZMod M), IsUnit x → ‖χ x‖ = 1 := by
          intro χ x hx
          have hle : ‖χ x‖ ≤ 1 := DirichletCharacter.norm_le_one χ x
          have hge : 1 ≤ ‖χ x‖ := by
            have h1 : χ x * χ ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
              rw [← map_mul]; have hm : x * ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
                have := Units.mul_inv hx.unit; rwa [hx.unit_spec] at this
              rw [hm, map_one]
            have h2 := congrArg norm h1
            rw [norm_mul, norm_one] at h2
            have h3 := DirichletCharacter.norm_le_one χ ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M)
            nlinarith [norm_nonneg (χ x), norm_nonneg (χ ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M))]
          exact le_antisymm hle hge
        have h1 : ∀ v : (ZMod M)ˣ, ((‖A θ v‖ ^ 2 : ℝ) : ℂ) =
            (1 / ((Nat.totient M : ℂ) ^ 2)) *
              ∑ χ₁ : DirichletCharacter ℂ M, ∑ χ₂ : DirichletCharacter ℂ M,
                S_χ χ₁ θ * starRingEnd ℂ (S_χ χ₂ θ) * (χ₁ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹)) := fun v => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          dsimp only [A]
          rw [map_mul, map_sum, map_div₀, map_one, Complex.conj_natCast]
          have hpull : ∀ f : DirichletCharacter ℂ M → ℂ,
              (1 / (Nat.totient M : ℂ)) * (∑ χ₁, f χ₁) * ((1 / (Nat.totient M : ℂ)) * ∑ χ₂, starRingEnd ℂ (f χ₂)) =
              (1 / ((Nat.totient M : ℂ) ^ 2)) * ∑ χ₁, ∑ χ₂, f χ₁ * starRingEnd ℂ (f χ₂) := fun f => by
            have hprod : (∑ χ₁, f χ₁) * (∑ χ₂, starRingEnd ℂ (f χ₂)) = ∑ χ₁, ∑ χ₂, f χ₁ * starRingEnd ℂ (f χ₂) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ₁ _ => Finset.mul_sum _ _ _
            rw [← hprod]; ring
          have h' := hpull (fun χ => χ (v : ZMod M)⁻¹ * S_χ χ θ)
          calc _ = (1 / ((Nat.totient M : ℂ) ^ 2)) *
                ∑ χ₁ : DirichletCharacter ℂ M, ∑ χ₂ : DirichletCharacter ℂ M,
                  (χ₁ (v : ZMod M)⁻¹ * S_χ χ₁ θ) * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹ * S_χ χ₂ θ) := h'
            _ = _ := by
                apply congrArg ((1 / ((Nat.totient M : ℂ) ^ 2)) * ·)
                refine Finset.sum_congr rfl fun χ₁ _ => Finset.sum_congr rfl fun χ₂ _ => by rw [map_mul]; ring
        simp_rw [h1, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 : ∀ χ₁ : DirichletCharacter ℂ M,
            ∑ v : (ZMod M)ˣ, ∑ χ₂ : DirichletCharacter ℂ M,
              S_χ χ₁ θ * starRingEnd ℂ (S_χ χ₂ θ) * (χ₁ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹)) =
            (Nat.totient M : ℂ) * ((‖S_χ χ₁ θ‖ ^ 2 : ℝ) : ℂ) := by
          intro χ₁
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single χ₁]
          · rw [← Finset.mul_sum]
            have hunit : ∀ v : (ZMod M)ˣ, χ₁ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₁ (v : ZMod M)⁻¹) = 1 := fun v => by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_unit χ₁ _ (hv_inv_unit v)]; norm_num
            simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              ZMod.card_units_eq_totient, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; ring
          · intro χ₂ _ hne
            rw [← Finset.mul_sum]
            -- ∑_{v ∈ (ZMod M)ˣ} (χ₁ * χ₂⁻¹)(v⁻¹) = 0 since χ₁ * χ₂⁻¹ ≠ 1!
            have hconj : ∀ v : (ZMod M)ˣ, starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹) = χ₂⁻¹ (v : ZMod M)⁻¹ := fun v => by
              have hmul : χ₂ (v : ZMod M)⁻¹ * χ₂⁻¹ (v : ZMod M)⁻¹ = 1 := by
                rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (hv_inv_unit v)]
              have hunit : χ₂ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹) = 1 := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_unit χ₂ _ (hv_inv_unit v)]; norm_num
              have hnz : χ₂ (v : ZMod M)⁻¹ ≠ 0 := fun hz => by rw [hz, zero_mul] at hunit; exact zero_ne_one hunit
              exact mul_left_cancel₀ hnz (hunit.trans hmul.symm)
            simp_rw [hconj, ← MulChar.mul_apply]
            have hne1 : χ₁ * χ₂⁻¹ ≠ 1 := fun heq => hne (mul_inv_eq_one.mp heq).symm
            have hsum0 : ∑ v : (ZMod M)ˣ, (χ₁ * χ₂⁻¹) (v : ZMod M)⁻¹ = 0 := by
              have hsum_all : ∑ v : (ZMod M)ˣ, (χ₁ * χ₂⁻¹) (v : ZMod M) = 0 := by
                have hnz : ∃ u : (ZMod M)ˣ, (χ₁ * χ₂⁻¹) (u : ZMod M) ≠ 1 := by
                  by_contra hall; push_neg at hall
                  apply hne1; ext a
                  exact (hall a).trans (MulChar.one_apply a.isUnit).symm
                obtain ⟨u, hu⟩ := hnz
                refine eq_zero_of_mul_eq_self_left hu ?_
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun v _ => u * v) (fun _ _ => Finset.mem_univ _)
                  (fun a _ b _ h => mul_left_cancel h) (fun w _ => ⟨u⁻¹ * w, Finset.mem_univ _, by simp⟩) (fun v _ => ?_)
                rw [Units.val_mul, map_mul]
              rw [← hsum_all]
              refine Finset.sum_bij (fun v _ => v⁻¹) (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => inv_injective h) (fun w _ => ⟨w⁻¹, Finset.mem_univ _, inv_inv w⟩) (fun v _ => ?_)
              have hinv_eq : (v : ZMod M)⁻¹ = ((v⁻¹ : (ZMod M)ˣ) : ZMod M) := by
                have h1 : (v : ZMod M) * (v : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ v.isUnit
                have h2 : (v : ZMod M) * ((v⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := Units.mul_inv v
                exact v.isUnit.mul_left_cancel (h1.trans h2.symm)
              rw [hinv_eq]
            rw [hsum0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ χ₁) h
        rw [Finset.sum_congr rfl (fun χ₁ _ => h2 χ₁), ← Finset.mul_sum]
        field_simp [htot_ne]
      exact_mod_cast hC
    calc ∑ j ∈ Finset.range q, ‖∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v‖ ^ 2
        = (q : ℝ) * ∑ u ∈ Finset.range q, ‖B u‖ ^ 2 := hparseval_j
      _ ≤ (q : ℝ) * ∑ u ∈ Finset.range q,
            (r : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u), ‖A θ v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfib_le) (Nat.cast_nonneg q)
      _ = ((q * r : ℕ) : ℝ) * ∑ v : (ZMod M)ˣ, ‖A θ v‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, Nat.cast_mul]
          congr 1
          exact Finset.sum_fiberwise_of_maps_to (g := fun v : (ZMod M)ˣ => (v : ZMod M).val % q)
            (t := Finset.range q) (fun v _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1)) _
      _ = ((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 := by
          rw [hplanch]; ring
  -- Step 4: Integrate over [-Δ, Δ] and apply Gallagher + Selberg to each χ!
  have hSχ_cont : ∀ χ : DirichletCharacter ℂ M, Continuous (fun θ : ℝ => ‖S_χ χ θ‖ ^ 2) := fun χ =>
    (continuous_sum_finset _ _ fun n _ => continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).norm.pow 2
  have hPcop_cont : ∀ j : ℕ, Continuous (fun θ : ℝ => ‖P_cop j θ - coef j * vSum X θ‖ ^ 2) := fun j =>
    (((continuous_sum_finset _ _ fun n _ => continuous_const.mul (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)))).sub
      (continuous_const.mul (continuous_vSum X))).norm.pow 2)
  have hP_full_cont : ∀ j : ℕ, Continuous (fun θ : ℝ => ‖P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) - coef j * vSum X θ‖ ^ 2) := fun j =>
    ((((continuous_P X).comp (continuous_const.add continuous_id)).sub (continuous_const.mul (continuous_vSum X))).norm.pow 2)
  have hsplit_P : ∀ j θ, P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) = P_cop j θ + P_bad j θ := fun j θ => by
    dsimp only [P, P_cop, P_bad]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => Nat.Coprime n M) _).symm
  have h2sq : ∀ j θ,
      ‖P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) - coef j * vSum X θ‖ ^ 2 ≤
      2 * ‖P_cop j θ - coef j * vSum X θ‖ ^ 2 + 2 * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 := by
    intro j θ
    rw [hsplit_P j θ, add_sub_right_comm]
    set z₁ : ℂ := P_cop j θ - coef j * vSum X θ
    set z₂ : ℂ := P_bad j θ
    have htri : ‖z₁ + z₂‖ ≤ ‖z₁‖ + 4 * (Real.log (X : ℝ)) ^ 2 :=
      (norm_add_le z₁ z₂).trans (add_le_add le_rfl (hP_bad_le j θ))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, sq_nonneg (‖z₁‖ - 4 * (Real.log (X : ℝ)) ^ 2)]
  have hstep_int :
      ∑ j ∈ Finset.range q, ∫ θ in (-Δ)..Δ, ‖P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) - coef j * vSum X θ‖ ^ 2 ≤
      2 * (∫ θ in (-Δ)..Δ, ∑ j ∈ Finset.range q, ‖P_cop j θ - coef j * vSum X θ‖ ^ 2) +
      64 * (q : ℝ) * Δ * (Real.log (X : ℝ)) ^ 4 := by
    have h1 : ∀ j ∈ Finset.range q,
        ∫ θ in (-Δ)..Δ, ‖P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) - coef j * vSum X θ‖ ^ 2 ≤
        2 * (∫ θ in (-Δ)..Δ, ‖P_cop j θ - coef j * vSum X θ‖ ^ 2) + 64 * Δ * (Real.log (X : ℝ)) ^ 4 := by
      intro j _
      have hm := intervalIntegral.integral_mono_on (by linarith : -Δ ≤ Δ)
        ((hP_full_cont j).intervalIntegrable (-Δ) Δ)
        ((((hPcop_cont j).intervalIntegrable (-Δ) Δ).const_mul 2).add (intervalIntegrable_const (μ := volume)))
        (fun θ _ => h2sq j θ)
      rw [intervalIntegral.integral_add (((hPcop_cont j).intervalIntegrable (-Δ) Δ).const_mul 2) (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith [show (Δ - -Δ) * (2 * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2) = 64 * Δ * (Real.log (X : ℝ)) ^ 4 by ring]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← intervalIntegral_sum_finset _ _ _ _ (fun j _ => (hPcop_cont j).intervalIntegrable _ _)]
    linarith [show (q : ℝ) * (64 * Δ * (Real.log (X : ℝ)) ^ 4) = 64 * (q : ℝ) * Δ * (Real.log (X : ℝ)) ^ 4 by ring]
  have hmain_int :
      ∫ θ in (-Δ)..Δ, ∑ j ∈ Finset.range q, ‖P_cop j θ - coef j * vSum X θ‖ ^ 2 ≤
      (Real.pi ^ 2 / 2) * C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : -Δ ≤ Δ)
      (intervalIntegrable_sum_finset _ _ _ _ fun j _ => (hPcop_cont j).intervalIntegrable _ _)
      ((intervalIntegrable_sum_finset _ _ _ _ fun χ _ => (hSχ_cont χ).intervalIntegrable _ _).const_mul (((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ)))
      (fun θ _ => hcomb_pt θ)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_sum_finset _ _ _ _ (fun χ _ => (hSχ_cont χ).intervalIntegrable _ _)] at hmono
    have hχ_bd : ∀ χ : DirichletCharacter ℂ M,
        ∫ θ in (-Δ)..Δ, ‖S_χ χ θ‖ ^ 2 ≤ (Real.pi ^ 2 / 2) * C_W * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      intro χ
      have hG := gallagher_L2_interval (by omega : 1 ≤ X)
        (fun n => ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0))
        hh_pos hΔ_eq
      have hW := hCW X M χ h hX hqrX hh1 hhX
      have hcomb := hG.trans (mul_le_mul_of_nonneg_left hW (sq_nonneg _))
      have hscale : (Real.pi / (2 * h)) ^ 2 * (C_W * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) =
          (Real.pi ^ 2 / 2) * C_W * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        dsimp only [h]; field_simp [hΔpos.ne']
      rwa [hscale] at hcomb
    have hsum_χ : ∑ χ : DirichletCharacter ℂ M, ∫ θ in (-Δ)..Δ, ‖S_χ χ θ‖ ^ 2 ≤
        (Nat.totient M : ℝ) * ((Real.pi ^ 2 / 2) * C_W * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
      refine (Finset.sum_le_sum fun χ _ => hχ_bd χ).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M]
    have htot_ne : (Nat.totient M : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
    calc _ ≤ (((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ)) *
            ((Nat.totient M : ℝ) * ((Real.pi ^ 2 / 2) * C_W * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hsum_χ (by positivity))
      _ = (Real.pi ^ 2 / 2) * C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          rw [Nat.cast_mul]; field_simp [htot_ne]
  have hpi_sq : Real.pi ^ 2 ≤ 10 := by
    have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    nlinarith [Real.pi_pos]
  have hbad_absorb : 64 * (q : ℝ) * Δ * (Real.log (X : ℝ)) ^ 4 ≤
      256 * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have h1 : (Real.log (X : ℝ)) ^ 4 = (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
    rw [h1]
    have h2 : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 ≤ 4 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hlog_sq_le (sq_nonneg _)
    have h3 : 64 * (q : ℝ) * Δ * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2) ≤
        64 * (q : ℝ) * Δ * (4 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 256 * (q : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
        256 * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hnn : 0 ≤ 256 * (q : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
      nlinarith only [hrR, hnn]
    linarith
  have hmain_2 : 2 * ((Real.pi ^ 2 / 2) * C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤
      10 * C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hnn : 0 ≤ C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    nlinarith only [hpi_sq, hnn]
  have htot_nn : 0 ≤ (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
  nlinarith only [hstep_int, hmain_int, hmain_2, hbad_absorb, hCW_pos, htot_nn]

end SingleN2sMain

