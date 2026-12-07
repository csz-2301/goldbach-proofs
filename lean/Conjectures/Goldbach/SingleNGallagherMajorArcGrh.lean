import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmDirichletZeroCount

/-!
GRH major-arc mean square (Gallagher / Selberg variance type), frequency-side proof.

Conventions in the comments:  e(t) = exp(2 pi i t),  T0 = 8 * pi * N * Delta.

Every lemma in this file is fully proved; the only imported inputs are Mathlib and the
verified community modules GmSmoothedExplicitFormula and GmDirichletZeroCount.

Main steps, by group:
  A  ramanujan_sum_coprime, coprime_residue_parseval, coprime_sum_le_character_sum
  B  charSum_sub_primitive_bound
  C  mangoldtExpSum_eq_explicit
  D  main_term_bound
  E  trivSum_bound
  F  nonstationary_phase_cubic
  G  zeroHigh_bound
  H  fourier_window_L2_le, lowKernelFun_energy_bound, low_sum_L2_kernel_bound
  I  zero_pair_sum_bound, zeroLow_L2_bound, zeroLowPrim_L2_bound
  final assembly  charSum_add_zeroLow_bound, charSum_L2_bound, then the frozen theorem.
-/

namespace GoldbachGallagherArc

open MeasureTheory

/-! ### Definitions -/

/-- The additive character, written exactly as in the frozen statement. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- The W-smoothed prime exponential sum P(alpha) of the frozen statement. -/
noncomputable def primeSum (W : ℝ → ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n =>
    ((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
      ee ((n : ℝ) * α))

/-- The smooth exponential sum: sum over n of W(n/N) e(n beta). -/
noncomputable def smoothSum (W : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n => (W ((n : ℝ) / (N : ℝ)) : ℂ) * ee ((n : ℝ) * β))

/-- Character-twisted prime sum with the principal main term removed.
For a level q that is nonzero, conductor = 1 is the same as chi = 1. -/
noncomputable def charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) *
    (((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
      ee ((n : ℝ) * β))) -
    (if χ.conductor = 1 then smoothSum W N β else 0)

/-- von Mangoldt weighted twisted smooth exponential sum (finite form of mangoldtSum). -/
noncomputable def mangoldtExpSum {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (W : ℝ → ℝ) (N : ℕ)
    (β : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n => ψ (n : ZMod Q) *
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((W ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
      ee ((n : ℝ) * β))

/-- Real part of the logarithmic weight v -> W(exp v / N) e(beta exp v). -/
noncomputable def hcos (W : ℝ → ℝ) (N : ℕ) (β : ℝ) (v : ℝ) : ℝ :=
  W (Real.exp v / (N : ℝ)) * Real.cos (2 * Real.pi * β * Real.exp v)

/-- Imaginary part of the logarithmic weight v -> W(exp v / N) e(beta exp v). -/
noncomputable def hsin (W : ℝ → ℝ) (N : ℕ) (β : ℝ) (v : ℝ) : ℝ :=
  W (Real.exp v / (N : ℝ)) * Real.sin (2 * Real.pi * β * Real.exp v)

/-- Laplace transform of the complex weight v -> W(exp v / N) e(beta exp v), i.e. the Mellin
transform of x -> W(x/N) e(beta x) at z. -/
noncomputable def LC (W : ℝ → ℝ) (N : ℕ) (β : ℝ) (z : ℂ) : ℂ :=
  GoldbachR581.laplaceTransform (hcos W N β) z +
    Complex.I * GoldbachR581.laplaceTransform (hsin W N β) z

/-- Trivial-zero sum of the explicit formula. -/
noncomputable def trivSum {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (W : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  ∑' n : ℕ, LC W N β (GoldbachR581.dirichletTrivialZero ψ n)

/-- Critical zeros with ordinate at most T in absolute value. -/
noncomputable def zeroLow {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (W : ℝ → ℝ) (N : ℕ)
    (T β : ℝ) : ℂ :=
  ∑' z : ℂ, if |z.im| ≤ T then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0

/-- Critical zeros with ordinate larger than T in absolute value. -/
noncomputable def zeroHigh {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (W : ℝ → ℝ) (N : ℕ)
    (T β : ℝ) : ℂ :=
  ∑' z : ℂ, if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0

/-! ### Group A: orthogonality over the numerators a -/

section A_ramanujan

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Sum of the primitive n-th roots of unity. -/
theorem A_sumPrimitive (n : ℕ) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (μ n : ℂ) := by
  classical
  let F : ArithmeticFunction ℂ := ⟨fun k => ∑ z ∈ primitiveRoots k ℂ, z, by simp⟩
  have hF : F * (ζ : ArithmeticFunction ℂ) = 1 := by
    ext k
    by_cases hk : k = 0
    · subst k
      simp
    let : NeZero k := ⟨hk⟩
    have hk' := Nat.pos_of_ne_zero hk
    let z := Complex.exp (2 * Real.pi * Complex.I / k)
    have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk
    rw [coe_mul_zeta_apply]
    change (∑ i ∈ k.divisors, ∑ t ∈ primitiveRoots i ℂ, t) = _
    rw [← Finset.sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij),
      ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    have hall : (∑ j ∈ Finset.range k, z ^ j) = ∑ t ∈ nthRootsFinset k (1 : ℂ), t := by
      apply Finset.sum_bij (fun j _ => z ^ j)
      · intro j _
        apply (mem_nthRootsFinset hk' _).mpr
        rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      · intro i hi j hj eq
        exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
      · intro x hx
        obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hk' _).mp hx)
        exact ⟨j, Finset.mem_range.mpr hj, he⟩
      · intros
        rfl
    rw [← hall]
    by_cases h : k = 1
    · subst k
      simp
    · rw [hz.geom_sum_eq_zero (by omega)]
      simp [h]
  have hμ : F = (μ : ArithmeticFunction ℂ) := by
    calc
      F = (F * (ζ : ArithmeticFunction ℂ)) * (μ : ArithmeticFunction ℂ) := by
        rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
      _ = _ := by rw [hF, one_mul]
  exact congrArg (fun f : ArithmeticFunction ℂ => f n) hμ

/-- Ramanujan sum over reduced residues in range q, at a coprime numerator. -/
theorem A_ramanujan_range (q h : ℕ) (hq : 0 < q) (hh : h.Coprime q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Complex.exp (((2 * Real.pi * (h : ℝ) * a / q : ℝ) : ℂ) * Complex.I)) = (μ q : ℂ) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let θ : ℂ := 2 * Real.pi * Complex.I * ((h : ℂ) / q)
  have hz : IsPrimitiveRoot (Complex.exp θ) q :=
    Complex.isPrimitiveRoot_exp_of_coprime h q hq.ne' hh
  rw [← A_sumPrimitive q]
  apply Finset.sum_bij (fun i _ => Complex.exp θ ^ i)
  · intro i hi
    exact (mem_primitiveRoots hq).mpr (hz.pow_of_coprime i (Finset.mem_filter.mp hi).2)
  · intro i hi j hj
    exact hz.pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  · intro x hx
    obtain ⟨i, hi, hc, he⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hq).mp hx)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hc⟩, he⟩
  · intro i _
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring

end A_ramanujan

/-- Ramanujan sum at a numerator coprime to the modulus. -/
theorem ramanujan_sum_coprime (q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    Finset.sum ((Finset.Icc 1 q).filter (fun r => Nat.Coprime r q))
      (fun r => ee ((r : ℝ) * ((a : ℝ) / (q : ℝ)))) =
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) := by
  rcases Nat.eq_or_lt_of_le hq with h1 | h2
  · subst h1
    have hset : (Finset.Icc 1 1).filter (fun r => Nat.Coprime r 1) = {1} := by
      ext r
      simp
    rw [hset, Finset.sum_singleton]
    have hexp : ee (((1 : ℕ) : ℝ) * ((a : ℝ) / ((1 : ℕ) : ℝ))) = 1 := by
      unfold ee
      rw [Complex.exp_eq_one_iff]
      refine ⟨(a : ℤ), ?_⟩
      push_cast
      ring
    rw [hexp]
    simp
  · have hset : (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q) =
        (Finset.range q).filter (fun r => Nat.Coprime r q) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hle⟩, hc⟩
        refine ⟨lt_of_le_of_ne hle ?_, hc⟩
        rintro rfl
        rw [Nat.coprime_self] at hc
        omega
      · rintro ⟨hlt, hc⟩
        refine ⟨⟨?_, hlt.le⟩, hc⟩
        rcases Nat.eq_zero_or_pos r with h0 | hpos
        · subst h0
          rw [Nat.coprime_zero_left] at hc
          omega
        · exact hpos
    rw [hset]
    have key := A_ramanujan_range q a (by omega) ha
    have hcast : (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) =
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, ← key]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have e : (2 * Real.pi * ((r : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) =
        2 * Real.pi * (a : ℝ) * r / q := by ring
    unfold ee
    rw [e]

/-- Casting to ZMod q is injective on Icc 1 q. -/
theorem A_cast_injOn (q : ℕ) :
    Set.InjOn (fun r : ℕ => (r : ZMod q)) (Finset.Icc 1 q : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have hab' : a ≡ b [MOD q] := (ZMod.natCast_eq_natCast_iff a b q).mp hab
  rcases le_total a b with h | h
  · have hd : q ∣ b - a := (Nat.modEq_iff_dvd' h).mp hab'
    have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd : q ∣ a - b := (Nat.modEq_iff_dvd' h).mp hab'.symm
    have h0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- A sum over Icc 1 q of a function of the residue class is a sum over ZMod q. -/
theorem A_sum_zmod (q : ℕ) [NeZero q] {M : Type*} [AddCommMonoid M] (F : ZMod q → M) :
    ∑ r ∈ Finset.Icc 1 q, F (r : ZMod q) = ∑ x : ZMod q, F x := by
  classical
  have himg : (Finset.Icc 1 q).image (fun r : ℕ => (r : ZMod q)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (A_cast_injOn q), Nat.card_Icc, ZMod.card]
    simp
  rw [← himg, Finset.sum_image (A_cast_injOn q)]

/-- The additive character of the frozen statement is the standard character of ZMod q. -/
theorem A_ee_eq (q : ℕ) [NeZero q] (n a : ℕ) :
    ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) = ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) := by
  have h := ZMod.stdAddChar_coe (N := q) ((n * a : ℕ) : ℤ)
  have hcast : ((n : ZMod q) * (a : ZMod q)) = (((n * a : ℕ) : ℤ) : ZMod q) := by
    push_cast
    ring
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [hcast, h]
  unfold ee
  congr 1
  push_cast
  field_simp

theorem A_normsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj']
  push_cast
  rfl

/-- Parseval for the discrete Fourier transform on ZMod q. -/
theorem A_dft_parseval (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ a : ZMod q, ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * a)‖ ^ 2 =
      (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, A_normsq]
  calc ∑ a : ZMod q, (∑ x : ZMod q, f x * ZMod.stdAddChar (x * a)) *
        (starRingEnd ℂ) (∑ y : ZMod q, f y * ZMod.stdAddChar (y * a))
      = ∑ a : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
          f x * (starRingEnd ℂ) (f y) * ZMod.stdAddChar (a * (x - y)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        have hcj : (starRingEnd ℂ) (f y * ZMod.stdAddChar (y * a)) =
            (starRingEnd ℂ) (f y) * ZMod.stdAddChar (-(y * a)) := by
          rw [map_mul (starRingEnd ℂ), AddChar.map_neg_eq_conj]
        have hsp : ZMod.stdAddChar (a * (x - y)) =
            ZMod.stdAddChar (x * a) * ZMod.stdAddChar (-(y * a)) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        rw [hcj, hsp]
        ring
    _ = ∑ x : ZMod q, ∑ y : ZMod q, f x * (starRingEnd ℂ) (f y) *
          ∑ a : ZMod q, ZMod.stdAddChar (a * (x - y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ x : ZMod q, ∑ y : ZMod q, if y = x then (q : ℂ) * (f x * (starRingEnd ℂ) (f x)) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
        by_cases hxy : y = x
        · subst hxy
          simp
          ring
        · have hne : x - y ≠ 0 := fun h0 => hxy (sub_eq_zero.mp h0).symm
          simp [hxy, hne]
    _ = (q : ℂ) * ∑ x : ZMod q, f x * (starRingEnd ℂ) (f x) := by
        simp [Finset.mul_sum]

/-- Parseval on the character group, for functions supported on the units. -/
theorem A_char_parseval (q : ℕ) [NeZero q] (f : ZMod q → ℂ)
    (hf : ∀ x : ZMod q, ¬ IsUnit x → f x = 0) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ x * f x‖ ^ 2 =
      (Nat.totient q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, A_normsq]
  calc ∑ χ : DirichletCharacter ℂ q, (∑ x : ZMod q, χ x * f x) *
        (starRingEnd ℂ) (∑ y : ZMod q, χ y * f y)
      = ∑ χ : DirichletCharacter ℂ q, ∑ x : ZMod q, ∑ y : ZMod q,
          (χ x * f x) * (starRingEnd ℂ) (χ y * f y) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [map_sum, Finset.sum_mul_sum]
    _ = ∑ x : ZMod q, ∑ y : ZMod q, ∑ χ : DirichletCharacter ℂ q,
          (χ x * f x) * (starRingEnd ℂ) (χ y * f y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ x : ZMod q, ∑ y : ZMod q,
          if y = x then (Nat.totient q : ℂ) * (f x * (starRingEnd ℂ) (f x)) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        by_cases hy : IsUnit y
        · have hterm : ∀ χ : DirichletCharacter ℂ q,
              (χ x * f x) * (starRingEnd ℂ) (χ y * f y) =
                (f x * (starRingEnd ℂ) (f y)) * (χ y⁻¹ * χ x) := by
            intro χ
            have hnorm : ‖χ y‖ = 1 := by
              have := χ.unit_norm_eq_one hy.unit
              simpa using this
            have hinv : χ y⁻¹ = (starRingEnd ℂ) (χ y) := by
              have h1 : χ y⁻¹ * χ y = 1 := by
                rw [← map_mul, ZMod.inv_mul_of_unit y hy, map_one]
              have h2 : (starRingEnd ℂ) (χ y) * χ y = 1 := by
                rw [mul_comm, Complex.mul_conj', hnorm]
                simp
              have hne : χ y ≠ 0 := by
                intro h0
                rw [h0] at hnorm
                simp at hnorm
              exact mul_right_cancel₀ hne (h1.trans h2.symm)
            rw [map_mul, hinv]
            ring
          simp only [hterm]
          rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
          by_cases hxy : y = x
          · subst hxy
            simp
            ring
          · simp [hxy]
        · have hy0 : f y = 0 := hf y hy
          by_cases hxy : y = x
          · subst hxy
            simp [hy0]
          · simp [hxy, hy0]
    _ = (Nat.totient q : ℂ) * ∑ x : ZMod q, f x * (starRingEnd ℂ) (f x) := by
        simp [Finset.mul_sum]

/-- Parseval on Z/q and on the character group, for coefficients supported on residues coprime
to q, with the Ramanujan main term removed. -/
theorem coprime_residue_parseval (q N : ℕ) [NeZero q] (c : ℕ → ℂ) (t : ℂ)
    (hc : ∀ n ∈ Finset.Icc 1 N, c n ≠ 0 → Nat.Coprime n q) :
    Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
      (fun a => ‖Finset.sum (Finset.Icc 1 N) (fun n => c n * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t‖ ^ 2) ≤
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ χ : DirichletCharacter ℂ q,
          ‖Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) * c n) -
            (if χ.conductor = 1 then t else 0)‖ ^ 2 := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hφC : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  set Ac : ZMod q → ℂ :=
    fun x => ∑ n ∈ Finset.Icc 1 N, if (n : ZMod q) = x then c n else 0 with hAc
  set f : ZMod q → ℂ :=
    fun x => Ac x - (if IsUnit x then t / (Nat.totient q : ℂ) else 0) with hf
  have hAc_swap : ∀ g : ZMod q → ℂ,
      ∑ x : ZMod q, Ac x * g x = ∑ n ∈ Finset.Icc 1 N, c n * g (n : ZMod q) := by
    intro g
    simp only [hAc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp [ite_mul]
  have hf_nonunit : ∀ x : ZMod q, ¬ IsUnit x → f x = 0 := by
    intro x hx
    simp only [hf, hAc, hx, ite_false, sub_zero]
    refine Finset.sum_eq_zero (fun n hn => ?_)
    split_ifs with h
    · by_contra hne
      exact hx (h ▸ (ZMod.isUnit_iff_coprime n q).mpr (hc n hn hne))
    · rfl
  have h1 : ∀ a : ℕ, Nat.Coprime a q →
      Finset.sum (Finset.Icc 1 N) (fun n => c n * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t =
      ∑ x : ZMod q, f x * ZMod.stdAddChar (x * (a : ZMod q)) := by
    intro a ha
    have hram : ∑ x : ZMod q, (if IsUnit x then ZMod.stdAddChar (x * (a : ZMod q)) else 0) =
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) := by
      rw [← A_sum_zmod q (fun x => if IsUnit x then ZMod.stdAddChar (x * (a : ZMod q)) else 0),
        ← ramanujan_sum_coprime q a hq0 ha, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [ZMod.isUnit_iff_coprime, A_ee_eq q r a]
    have hmul : ∀ x : ZMod q,
        (if IsUnit x then t / (Nat.totient q : ℂ) else 0) * ZMod.stdAddChar (x * (a : ZMod q)) =
          t / (Nat.totient q : ℂ) *
            (if IsUnit x then ZMod.stdAddChar (x * (a : ZMod q)) else 0) := by
      intro x
      split_ifs <;> simp
    have hsplit : ∑ x : ZMod q, f x * ZMod.stdAddChar (x * (a : ZMod q)) =
        ∑ x : ZMod q, Ac x * ZMod.stdAddChar (x * (a : ZMod q)) -
          t / (Nat.totient q : ℂ) *
            ∑ x : ZMod q, (if IsUnit x then ZMod.stdAddChar (x * (a : ZMod q)) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← hmul x]
      simp only [hf]
      ring
    have e1 : Finset.sum (Finset.Icc 1 N) (fun n => c n * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) =
        ∑ n ∈ Finset.Icc 1 N, c n * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [A_ee_eq q n a]
    have e2 : ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t =
        t / (Nat.totient q : ℂ) * (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [hsplit, hAc_swap, hram, e1, e2]
  have h2 : ∀ χ : DirichletCharacter ℂ q,
      ∑ x : ZMod q, χ x * f x =
        Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) * c n) -
          (if χ.conductor = 1 then t else 0) := by
    intro χ
    have hmul : ∀ x : ZMod q, χ x * (if IsUnit x then t / (Nat.totient q : ℂ) else 0) =
        t / (Nat.totient q : ℂ) * χ x := by
      intro x
      split_ifs with hx
      · ring
      · rw [MulChar.map_nonunit χ hx]
        ring
    have hs : ∑ x : ZMod q, χ x * (if IsUnit x then t / (Nat.totient q : ℂ) else 0) =
        if χ.conductor = 1 then t else 0 := by
      simp only [hmul, ← Finset.mul_sum]
      split_ifs with hχ
      · have hχ1 : χ = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hχ
        rw [hχ1, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
        field_simp
      · have hχ1 : χ ≠ 1 := fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mp h)
        rw [MulChar.sum_eq_zero_of_ne_one hχ1, mul_zero]
    have hA : ∑ x : ZMod q, χ x * Ac x =
        Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) * c n) := by
      calc ∑ x : ZMod q, χ x * Ac x = ∑ x : ZMod q, Ac x * χ x :=
            Finset.sum_congr rfl (fun x _ => mul_comm _ _)
        _ = ∑ n ∈ Finset.Icc 1 N, c n * χ (n : ZMod q) := hAc_swap (fun x => χ x)
        _ = _ := Finset.sum_congr rfl (fun n _ => mul_comm _ _)
    rw [← hs, ← hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [hf]
    ring
  have hL : Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
      (fun a => ‖Finset.sum (Finset.Icc 1 N) (fun n => c n * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t‖ ^ 2) ≤
      (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
    calc Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
          (fun a => ‖Finset.sum (Finset.Icc 1 N)
            (fun n => c n * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
            ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t‖ ^ 2)
        = ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * (a : ZMod q))‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          rw [h1 a (Finset.mem_filter.mp ha).2]
      _ ≤ ∑ a ∈ Finset.Icc 1 q, ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * (a : ZMod q))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = ∑ a : ZMod q, ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * a)‖ ^ 2 :=
          A_sum_zmod q (fun a => ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * a)‖ ^ 2)
      _ = (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := A_dft_parseval q f
  have hR : ∑ χ : DirichletCharacter ℂ q,
      ‖Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) * c n) -
        (if χ.conductor = 1 then t else 0)‖ ^ 2 =
      (Nat.totient q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
    rw [← A_char_parseval q f hf_nonunit]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [h2 χ]
  rw [hR]
  refine le_of_le_of_eq hL ?_
  field_simp

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Orthogonality step of the frozen statement. -/
theorem coprime_sum_le_character_sum (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N q : ℕ) [NeZero q]
    (hq : q ^ 4 ≤ N) (β : ℝ) :
    Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
      (fun a => ‖primeSum W N ((a : ℝ) / (q : ℝ) + β) -
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          smoothSum W N β‖ ^ 2) ≤
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ χ : DirichletCharacter ℂ q, ‖charSum χ W N β‖ ^ 2 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : ∀ n ∈ Finset.Icc 1 N,
      ((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
        ee ((n : ℝ) * β) ≠ 0 → Nat.Coprime n q := by
    intro n hn hne
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := lt_of_lt_of_le hn1 (Finset.mem_Icc.mp hn).2
      exact_mod_cast this
    have hθ : W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) ≠ 0 := by
      intro h0
      apply hne
      rw [h0]
      simp
    have hW0 : W ((n : ℝ) / (N : ℝ)) ≠ 0 := left_ne_zero_of_mul hθ
    have hp : Nat.Prime n := by
      by_contra hnp
      apply hθ
      simp [hnp]
    have hmem := hsupp (Function.mem_support.mpr hW0)
    have h5 : (N : ℝ) ≤ 5 * (n : ℝ) := by
      have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hNpos).mp hmem.1
      linarith
    have h5' : N ≤ 5 * n := by exact_mod_cast h5
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hnq : n ≤ q := Nat.le_of_dvd hq0 hdvd
    have hq1 : q = 1 := by
      by_contra hne1
      have hq2 : 2 ≤ q := by omega
      have h8 : 8 * q ≤ q ^ 4 := by
        have h3 : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq2 3
        calc 8 * q = 2 ^ 3 * q := by norm_num
          _ ≤ q ^ 3 * q := Nat.mul_le_mul_right q h3
          _ = q ^ 4 := by ring
      omega
    rw [hq1] at hnq
    have := hp.two_le
    omega
  have key := coprime_residue_parseval q N
    (fun n => ((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
      ee ((n : ℝ) * β)) (smoothSum W N β) hc
  have hL : ∀ a : ℕ, primeSum W N ((a : ℝ) / (q : ℝ) + β) =
      Finset.sum (Finset.Icc 1 N) (fun n =>
        ((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
          ee ((n : ℝ) * β) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) := by
    intro a
    unfold primeSum
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [mul_assoc, ← ee_add]
    congr 2
    ring
  simp only [hL]
  exact key

/-! ### Group B: passage to the primitive character and to von Mangoldt weights -/

/-- A continuous function supported in a compact interval is bounded. -/
theorem B_weight_bounded (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |W x| ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 5 : ℝ)) (b := 4 / 5)).exists_bound_of_continuousOn
    hW.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : W x = 0
  · rw [hx, abs_zero]
    exact le_max_right _ _
  · have hmem := hsupp (Function.mem_support.mpr hx)
    have h := hC x hmem
    rw [Real.norm_eq_abs] at h
    exact le_trans h (le_max_left _ _)

theorem B_norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  exact Complex.norm_exp_ofReal_mul_I _

/-- A prime in the support of the dilated weight is coprime to the modulus. -/
theorem B_prime_coprime (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N q n : ℕ) (hq0 : 0 < q)
    (hq : q ^ 4 ≤ N) (hNpos : (0 : ℝ) < (N : ℝ)) (hp : Nat.Prime n)
    (hW0 : W ((n : ℝ) / (N : ℝ)) ≠ 0) : Nat.Coprime n q := by
  have hmem := hsupp (Function.mem_support.mpr hW0)
  have h5 : (N : ℝ) ≤ 5 * (n : ℝ) := by
    have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hNpos).mp hmem.1
    linarith
  have h5' : N ≤ 5 * n := by exact_mod_cast h5
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  have hnq : n ≤ q := Nat.le_of_dvd hq0 hdvd
  have hq1 : q = 1 := by
    by_contra hne1
    have hq2 : 2 ≤ q := by omega
    have h8 : 8 * q ≤ q ^ 4 := by
      have h3 : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq2 3
      calc 8 * q = 2 ^ 3 * q := by norm_num
        _ ≤ q ^ 3 * q := Nat.mul_le_mul_right q h3
        _ = q ^ 4 := by ring
    omega
  rw [hq1] at hnq
  have := hp.two_le
  omega

/-- Termwise comparison of the two twisted sums. -/
theorem B_term_bound (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (B : ℝ)
    (hB : ∀ x : ℝ, |W x| ≤ B) (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ)
    (hq : q ^ 4 ≤ N) (hNpos : (0 : ℝ) < (N : ℝ)) (n : ℕ) :
    ‖χ (n : ZMod q) *
        (((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
          ee ((n : ℝ) * β)) -
      χ.primitiveCharacter (n : ZMod χ.conductor) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((W ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          ee ((n : ℝ) * β)‖ ≤
      B * (if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases hp : Nat.Prime n
  · simp only [hp, ite_true, mul_zero]
    apply le_of_eq
    rw [norm_eq_zero]
    by_cases hW0 : W ((n : ℝ) / (N : ℝ)) = 0
    · rw [hW0]
      simp
    · have hcop : Nat.Coprime n q := B_prime_coprime W hsupp N q n hq0 hq hNpos hp hW0
      have hic : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hχ := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hic
      rw [Int.cast_natCast, Int.cast_natCast] at hχ
      rw [hχ, ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast
      ring
  · simp only [hp, ite_false, mul_zero]
    have h0 : χ (n : ZMod q) * (((0 : ℝ) : ℂ) * ee ((n : ℝ) * β)) = 0 := by simp
    rw [h0, zero_sub, norm_neg, norm_mul, norm_mul, norm_mul, B_norm_ee, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    have h2 := hB ((n : ℝ) / (N : ℝ))
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) h2
    calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * ArithmeticFunction.vonMangoldt n *
          |W ((n : ℝ) / (N : ℝ))|
        ≤ 1 * ArithmeticFunction.vonMangoldt n * B := by
          apply mul_le_mul _ h2 (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hΛ
      _ = B * ArithmeticFunction.vonMangoldt n := by ring

theorem charSum_sub_primitive_bound (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
      16 ≤ N → q ^ 4 ≤ N →
      ‖charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0))‖ ≤
        C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := B_weight_bounded W hW hsupp
  refine ⟨2 * B, by positivity, ?_⟩
  intro N q _ χ β hN hq
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdiff : charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
      (if χ.conductor = 1 then smoothSum W N β else 0)) =
      Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) *
        (((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
          ee ((n : ℝ) * β)) -
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((W ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            ee ((n : ℝ) * β)) := by
    unfold charSum mangoldtExpSum
    rw [Finset.sum_sub_distrib]
    ring
  have hsum : Finset.sum (Finset.Icc 1 N)
      (fun n => B * (if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n)) =
      B * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter,
      Finset.mul_sum]
    have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [hI]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hp : Nat.Prime n
    · simp [hp]
    · simp [hp]
  rw [hdiff]
  calc ‖Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) *
        (((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
          ee ((n : ℝ) * β)) -
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((W ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            ee ((n : ℝ) * β))‖
      ≤ Finset.sum (Finset.Icc 1 N)
          (fun n => B * (if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n)) :=
        norm_sum_le_of_le _ (fun n _ => B_term_bound W hsupp B hB N q χ β hq hNpos n)
    _ = B * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := hsum
    _ ≤ B * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hN1) hB0
    _ = 2 * B * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring

/-! ### Basic facts on the weights and on LC (proved), then Group C: the explicit formula -/

/-- Support of the logarithmic envelope v -> W (exp v / N). -/
theorem logEnvelope_support (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) {v : ℝ}
    (hv : W (Real.exp v / (N : ℝ)) ≠ 0) :
    v ∈ Set.Icc (Real.log ((N : ℝ) / 5)) (Real.log (4 * (N : ℝ) / 5)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hmem := hsupp (Function.mem_support.mpr hv)
  have h1 : (N : ℝ) / 5 ≤ Real.exp v := by
    have h := (le_div_iff₀ hNpos).mp hmem.1
    linarith
  have h2 : Real.exp v ≤ 4 * (N : ℝ) / 5 := by
    have h := (div_le_iff₀ hNpos).mp hmem.2
    linarith
  constructor
  · have h := Real.log_le_log (by positivity) h1
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log (Real.exp_pos v) h2
    rwa [Real.log_exp] at h

theorem tsupport_hcos_subset (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    tsupport (hcos W N β) ⊆ Set.Icc (Real.log ((N : ℝ) / 5)) (Real.log (4 * (N : ℝ) / 5)) := by
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  refine logEnvelope_support W hsupp N hN (fun h0 => hv ?_)
  simp [hcos, h0]

theorem tsupport_hsin_subset (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    tsupport (hsin W N β) ⊆ Set.Icc (Real.log ((N : ℝ) / 5)) (Real.log (4 * (N : ℝ) / 5)) := by
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  refine logEnvelope_support W hsupp N hN (fun h0 => hv ?_)
  simp [hsin, h0]

theorem continuous_hcos (W : ℝ → ℝ) (hW : Continuous W) (N : ℕ) (β : ℝ) :
    Continuous (hcos W N β) := by
  unfold hcos
  fun_prop

theorem continuous_hsin (W : ℝ → ℝ) (hW : Continuous W) (N : ℕ) (β : ℝ) :
    Continuous (hsin W N β) := by
  unfold hsin
  fun_prop

theorem hasCompactSupport_hcos (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    HasCompactSupport (hcos W N β) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_hcos_subset W hsupp N hN β)

theorem hasCompactSupport_hsin (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    HasCompactSupport (hsin W N β) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_hsin_subset W hsupp N hN β)

/-- LC as a single Laplace integral of the complex weight. -/
theorem LC_eq_laplace_integral (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ)
    (z : ℂ) :
    LC W N β z = ∫ s : ℝ, ((W (Real.exp s / (N : ℝ)) : ℝ) : ℂ) * ee (β * Real.exp s) *
      Complex.exp (z * (s : ℂ)) := by
  have hci : Integrable (fun s : ℝ => ((hcos W N β s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := continuous_hcos W hW N β
      fun_prop
    · exact ((hasCompactSupport_hcos W hsupp N hN β).comp_left Complex.ofReal_zero).mul_right
  have hsi : Integrable (fun s : ℝ => ((hsin W N β s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := continuous_hsin W hW N β
      fun_prop
    · exact ((hasCompactSupport_hsin W hsupp N hN β).comp_left Complex.ofReal_zero).mul_right
  unfold LC GoldbachR581.laplaceTransform
  rw [← integral_const_mul, ← integral_add hci (hsi.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  simp only [hcos, hsin, ee]
  have hr : 2 * Real.pi * (β * Real.exp s) = 2 * Real.pi * β * Real.exp s := by ring
  rw [hr, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring


/-- Mellin form of LC (substitution x = exp v). -/
theorem LC_eq_integral (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ)
    (z : ℂ) :
    LC W N β z = ∫ x in Set.Ioi (0 : ℝ),
      ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x) * (x : ℂ) ^ (z - 1) := by
  rw [LC_eq_laplace_integral W hW hsupp N hN β z,
    ← integral_comp_exp (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x) *
      (x : ℂ) ^ (z - 1))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  have hpow : ((Real.exp s : ℝ) : ℂ) ^ (z - 1) = Complex.exp ((z - 1) * (s : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
    ring_nf
  simp only [Complex.real_smul]
  rw [hpow, Complex.ofReal_exp]
  have hexp : Complex.exp (z * (s : ℂ)) = Complex.exp (s : ℂ) * Complex.exp ((z - 1) * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Scaled form on the critical line (translation v -> v + log N in the Laplace integral). -/
theorem LC_critical_line_eq (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β γ : ℝ) :
    LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      ((N : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        ∫ v : ℝ, ((W (Real.exp v) * Real.exp (v / 2) : ℝ) : ℂ) *
          Complex.exp (((γ * v + 2 * Real.pi * ((N : ℝ) * β) * Real.exp v : ℝ) : ℂ) *
            Complex.I) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hNne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  rw [LC_eq_laplace_integral W hW hsupp N hN β _,
    ← integral_add_right_eq_self (fun s : ℝ => ((W (Real.exp s / (N : ℝ)) : ℝ) : ℂ) *
      ee (β * Real.exp s) * Complex.exp (((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) * (s : ℂ)))
      (Real.log (N : ℝ)),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
  have hexp : Real.exp (v + Real.log (N : ℝ)) = Real.exp v * (N : ℝ) := by
    rw [Real.exp_add, Real.exp_log hNpos]
  have hdiv : Real.exp v * (N : ℝ) / (N : ℝ) = Real.exp v := by
    field_simp
  have hcpow : ((N : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      Complex.exp (((Real.log (N : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) := by
    rw [Complex.cpow_def_of_ne_zero hNne, Complex.ofReal_log hNpos.le]
  simp only [hexp, hdiv, hcpow, ee]
  have key : Complex.exp (((2 * Real.pi * (β * (Real.exp v * (N : ℝ))) : ℝ) : ℂ) *
        Complex.I) *
      Complex.exp (((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) * ((v + Real.log (N : ℝ) : ℝ) : ℂ)) =
      Complex.exp (((Real.log (N : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) *
        (Complex.exp ((v / 2 : ℝ) : ℂ) *
          Complex.exp (((γ * v + 2 * Real.pi * ((N : ℝ) * β) * Real.exp v : ℝ) : ℂ) *
            Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Complex.ofReal_mul (W (Real.exp v)) (Real.exp (v / 2)), Complex.ofReal_exp (v / 2)]
  rw [mul_assoc ((W (Real.exp v) : ℝ) : ℂ), key]
  ring

/-! Group C helpers. -/

theorem C_contDiff_hcos (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W) (N : ℕ) (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hcos W N β) := by
  have hW' : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  unfold hcos
  exact (hW'.comp (Real.contDiff_exp.div_const _)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul Real.contDiff_exp))

theorem C_contDiff_hsin (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W) (N : ℕ) (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hsin W N β) := by
  have hW' : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  unfold hsin
  exact (hW'.comp (Real.contDiff_exp.div_const _)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul Real.contDiff_exp))

/-- Cubic vertical decay of the Laplace transform of a smooth compactly supported weight. -/
theorem C_cubicDecay {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {a b : ℝ}
    (hab : tsupport h ⊆ Set.Icc a b) : GoldbachR581.HasLaplaceCubicDecay h a b := by
  have h0 : 0 ≤ ∫ x : ℝ, ‖h x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have h3 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv 3 h x‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨(∫ x : ℝ, ‖h x‖) + (∫ x : ℝ, ‖iteratedDeriv 3 h x‖), by linarith, fun z => ?_⟩
  have h1 := GoldbachR581.laplaceTransform_contour_bound hs hab 3 z
  have hpos : (0 : ℝ) < 1 + |z.im| ^ 3 := by positivity
  rw [le_div_iff₀ hpos]
  linarith [h1]

/-- The Mangoldt sum of a logarithmic weight with envelope W(exp v / N) is a finite sum. -/
theorem C_mangoldtSum_eq_finite (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) {Q : ℕ}
    (ψ : DirichletCharacter ℂ Q) (N : ℕ) (hN : 1 ≤ N) (g : ℝ → ℝ) :
    GoldbachR581.mangoldtSum ψ (fun v => W (Real.exp v / (N : ℝ)) * g (Real.exp v)) =
      Finset.sum (Finset.Icc 1 N) (fun n => ψ (n : ZMod Q) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((W ((n : ℝ) / (N : ℝ)) * g (n : ℝ) : ℝ) : ℂ)) := by
  unfold GoldbachR581.mangoldtSum
  rw [tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    simp only [Real.exp_log hnpos]
  · intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · have hnN : N < n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
      have hW0 : W ((n : ℝ) / (N : ℝ)) = 0 := by
        by_contra hne
        have hmem := hsupp (Function.mem_support.mpr hne)
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have h1 := (div_le_iff₀ hNpos).mp hmem.2
        have h2 : (N : ℝ) < (n : ℝ) := by exact_mod_cast hnN
        nlinarith
      simp only [Real.exp_log hnpos, hW0]
      simp

theorem C_ee_eq (t : ℝ) :
    ee t = ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
      Complex.I * ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
  unfold ee
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- The finite twisted sum as a combination of two Mangoldt sums with real weights. -/
theorem C_mangoldtExpSum_eq (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) {Q : ℕ}
    (ψ : DirichletCharacter ℂ Q) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    mangoldtExpSum ψ W N β = GoldbachR581.mangoldtSum ψ (hcos W N β) +
      Complex.I * GoldbachR581.mangoldtSum ψ (hsin W N β) := by
  have hc : hcos W N β = fun v => W (Real.exp v / (N : ℝ)) *
      (fun x : ℝ => Real.cos (2 * Real.pi * β * x)) (Real.exp v) := rfl
  have hs : hsin W N β = fun v => W (Real.exp v / (N : ℝ)) *
      (fun x : ℝ => Real.sin (2 * Real.pi * β * x)) (Real.exp v) := rfl
  rw [hc, hs,
    C_mangoldtSum_eq_finite W hsupp ψ N hN (fun x : ℝ => Real.cos (2 * Real.pi * β * x)),
    C_mangoldtSum_eq_finite W hsupp ψ N hN (fun x : ℝ => Real.sin (2 * Real.pi * β * x)),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold mangoldtExpSum
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [C_ee_eq]
  have hr : 2 * Real.pi * ((n : ℝ) * β) = 2 * Real.pi * β * (n : ℝ) := by ring
  rw [hr]
  push_cast
  ring

/-- The exact explicit formula for the smooth twisted exponential sum, with the critical zeros
split at height T. -/
theorem mangoldtExpSum_eq_explicit (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) {Q : ℕ} [NeZero Q]
    (ψ : DirichletCharacter ℂ Q) (hψ : ψ.IsPrimitive) (N : ℕ) (hN : 16 ≤ N) (β T : ℝ) :
    mangoldtExpSum ψ W N β =
      (if Q = 1 then LC W N β 1 else 0) - trivSum ψ W N β - zeroLow ψ W N T β -
        zeroHigh ψ W N T β := by
  have hN1 : 1 ≤ N := by omega
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < Real.log ((N : ℝ) / 5) := Real.log_pos (by linarith)
  have hab0 : Real.log ((N : ℝ) / 5) ≤ Real.log (4 * (N : ℝ) / 5) :=
    Real.log_le_log (by linarith) (by linarith)
  have hWc : Continuous W := (hW 0).continuous
  have hcc := continuous_hcos W hWc N β
  have hsc := continuous_hsin W hWc N β
  have hct := tsupport_hcos_subset W hsupp N hN1 β
  have hst := tsupport_hsin_subset W hsupp N hN1 β
  have hcd := C_cubicDecay (C_contDiff_hcos W hW N β) hct
  have hsd := C_cubicDecay (C_contDiff_hsin W hW N β) hst
  have ecos := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic hψ hcc hct hab0 hcd ha
  have esin := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic hψ hsc hst hab0 hsd ha
  -- trivial zeros
  have hTc := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero ψ
    (hcc.integrable_of_hasCompactSupport (hasCompactSupport_hcos W hsupp N hN1 β))
    (subset_closure.trans (hct.trans Set.Icc_subset_Ici_self)) ha).of_norm
  have hTs := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero ψ
    (hsc.integrable_of_hasCompactSupport (hasCompactSupport_hsin W hsupp N hN1 β))
    (subset_closure.trans (hst.trans Set.Icc_subset_Ici_self)) ha).of_norm
  have hT : trivSum ψ W N β =
      (∑' n, GoldbachR581.laplaceTransform (hcos W N β) (GoldbachR581.dirichletTrivialZero ψ n)) +
        Complex.I *
          ∑' n, GoldbachR581.laplaceTransform (hsin W N β)
            (GoldbachR581.dirichletTrivialZero ψ n) := by
    unfold trivSum LC
    rw [Summable.tsum_add hTc (hTs.mul_left _), tsum_mul_left]
  -- critical zeros
  have hZc := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic ψ hcd).of_norm
  have hZs := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic ψ hsd).of_norm
  have hterm : ∀ z : ℂ, GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z =
      GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (hcos W N β)) z +
      Complex.I * GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (hsin W N β)) z := by
    intro z
    unfold GoldbachR581.dirichletCriticalZeroTerm LC
    split_ifs
    · ring
    · simp
  have hZ : Summable (fun z : ℂ => GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z) :=
    (hZc.add (hZs.mul_left Complex.I)).congr (fun z => (hterm z).symm)
  have hlow : Summable (fun z : ℂ =>
      if |z.im| ≤ T then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0) := by
    refine Summable.of_norm_bounded hZ.norm (fun z => ?_)
    split_ifs
    · exact le_rfl
    · simp
  have hhigh : Summable (fun z : ℂ =>
      if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0) := by
    refine Summable.of_norm_bounded hZ.norm (fun z => ?_)
    split_ifs
    · exact le_rfl
    · simp
  have hsplit : zeroLow ψ W N T β + zeroHigh ψ W N T β =
      (∑' z, GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (hcos W N β)) z) +
      Complex.I * ∑' z, GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (hsin W N β)) z := by
    unfold zeroLow zeroHigh
    rw [← Summable.tsum_add hlow hhigh, ← tsum_mul_left,
      ← Summable.tsum_add hZc (hZs.mul_left _)]
    refine tsum_congr (fun z => ?_)
    rw [← hterm z]
    by_cases h : |z.im| ≤ T
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  have hmain : (if Q = 1 then LC W N β 1 else 0) =
      (if Q = 1 then GoldbachR581.laplaceTransform (hcos W N β) 1 else 0) +
        Complex.I * (if Q = 1 then GoldbachR581.laplaceTransform (hsin W N β) 1 else 0) := by
    split_ifs
    · rfl
    · simp
  rw [C_mangoldtExpSum_eq W hsupp ψ N hN1 β, ecos, esin, hT, hmain]
  linear_combination hsplit

/-! ### Group D: the main term (conductor one) -/

/-- Group D helper: the weight x -> W(x/N) e(beta x) as a complex function. -/
noncomputable def D_f (W : ℝ → ℝ) (N : ℕ) (β : ℝ) (x : ℝ) : ℂ :=
  ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x)

theorem D_f_support (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ)
    {x : ℝ} (hx : D_f W N β x ≠ 0) :
    (N : ℝ) / 5 ≤ x ∧ x ≤ 4 * (N : ℝ) / 5 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hW0 : W (x / (N : ℝ)) ≠ 0 := by
    intro h0
    apply hx
    simp [D_f, h0]
  have hmem := hsupp (Function.mem_support.mpr hW0)
  constructor
  · have h := (le_div_iff₀ hNpos).mp hmem.1
    linarith
  · have h := (div_le_iff₀ hNpos).mp hmem.2
    linarith

open scoped ContDiff in
theorem D_f_contDiff (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W) (N : ℕ) (β : ℝ) :
    ContDiff ℝ ∞ (D_f W N β) := by
  have hW' : ContDiff ℝ ∞ W := contDiff_infty.mpr hW
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hW'.comp (contDiff_id.div_const _))
  have h2 : ContDiff ℝ ∞ (fun x : ℝ =>
      Complex.exp (((2 * Real.pi * (β * x) : ℝ) : ℂ) * Complex.I)) := by
    refine Complex.contDiff_exp.comp ?_
    refine ContDiff.mul ?_ contDiff_const
    have h3 : ContDiff ℝ ∞ (fun x : ℝ => 2 * Real.pi * (β * x)) :=
      contDiff_const.mul (contDiff_const.mul contDiff_id)
    exact Complex.ofRealCLM.contDiff.comp h3
  exact h1.mul h2

theorem D_f_hasCompactSupport (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    HasCompactSupport (D_f W N β) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (N : ℝ) / 5) (b := 4 * (N : ℝ) / 5)) ?_
  intro x hx
  exact D_f_support W hsupp N hN β (Function.mem_support.mp hx)

/-- Group D helper: the main term is the full integral of the weight. -/
theorem D_LC_one (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    LC W N β 1 = ∫ x : ℝ, D_f W N β x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [LC_eq_integral W hW hsupp N hN β 1]
  have h : ∀ x : ℝ, ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x) * (x : ℂ) ^ ((1 : ℂ) - 1) =
      D_f W N β x := by
    intro x
    simp [D_f]
  simp only [h]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
  by_contra hne
  have h1 := (D_f_support W hsupp N hN β hne).1
  exact hx (Set.mem_Ioi.mpr (by linarith))

/-- Group D helper: the sum over all integers is the finite smooth sum. -/
theorem D_tsum_int (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    ∑' n : ℤ, D_f W N β (n : ℝ) = smoothSum W N β := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [tsum_eq_sum (s := (Finset.Icc 1 N).map Nat.castEmbedding)]
  · rw [Finset.sum_map]
    unfold smoothSum
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp [D_f, mul_comm]
  · intro b hb
    by_contra hne
    obtain ⟨h1, h2⟩ := D_f_support W hsupp N hN β hne
    have hb0 : 0 < b := by
      have : (0 : ℝ) < (b : ℝ) := by linarith
      exact_mod_cast this
    have hbN : b ≤ (N : ℤ) := by
      have : (b : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    apply hb
    rw [Finset.mem_map]
    refine ⟨b.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [Int.toNat_of_nonneg hb0.le]

open scoped FourierTransform in
/-- Group D helper: Fourier transform of the weight by rescaling to the window. -/
theorem D_fourier_eq (W : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (β w : ℝ) :
    𝓕 (D_f W N β) w = ((N : ℝ) : ℂ) *
      ∫ u : ℝ, ((W u : ℝ) : ℂ) * ee (-(u * ((N : ℝ) * (w - β)))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [Real.fourier_real_eq]
  have h := MeasureTheory.Measure.integral_comp_div
    (fun u : ℝ => ((W u : ℝ) : ℂ) * ee (-(u * ((N : ℝ) * (w - β))))) (N : ℝ)
  rw [abs_of_pos hNpos, Complex.real_smul] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
  simp only [D_f, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ee]
  have hr : 2 * Real.pi * -(v / (N : ℝ) * ((N : ℝ) * (w - β))) =
      2 * Real.pi * -(v * w) + 2 * Real.pi * (β * v) := by
    field_simp
    ring
  rw [hr, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

open scoped FourierTransform SchwartzMap ContDiff in
/-- Group D helper: quadratic decay of the Fourier transform of the complexified window. -/
theorem D_fourier_decay (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ : ℝ,
      ξ ^ 2 * ‖∫ u : ℝ, ((W u : ℝ) : ℂ) * ee (-(u * ξ))‖ ≤ A := by
  have hsm : ContDiff ℝ ∞ (fun u : ℝ => ((W u : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hW)
  have hcs : HasCompactSupport (fun u : ℝ => ((W u : ℝ) : ℂ)) :=
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp).comp_left
      Complex.ofReal_zero
  obtain ⟨A, hA, h⟩ := (𝓕 (hcs.toSchwartzMap hsm)).decay 2 0
  refine ⟨A, hA.le, fun ξ => ?_⟩
  have h1 := h ξ
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at h1
  have h2 : (𝓕 (hcs.toSchwartzMap hsm)) ξ =
      ∫ u : ℝ, ((W u : ℝ) : ℂ) * ee (-(u * ξ)) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only [HasCompactSupport.toSchwartzMap_toFun, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul, ee]
    exact mul_comm _ _
  rw [h2] at h1
  exact h1

open scoped FourierTransform SchwartzMap ContDiff in
/-- Group D helper: Poisson summation; only the zero frequency survives up to O(1). -/
theorem D_main_term_poisson (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (β : ℝ), 1 ≤ N → |β| ≤ 1 / 2 →
      ‖LC W N β 1 - smoothSum W N β‖ ≤ C * Real.sqrt (N : ℝ) := by
  obtain ⟨A, hA, hdecay⟩ := D_fourier_decay W hW hsupp
  have hsumm : Summable (fun k : ℤ => 4 * A * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left _
  have hCnn : 0 ≤ ∑' k : ℤ, 4 * A * (1 / (k : ℝ) ^ 2) :=
    tsum_nonneg (fun k => by positivity)
  refine ⟨∑' k : ℤ, 4 * A * (1 / (k : ℝ) ^ 2), hCnn, ?_⟩
  intro N β hN hβ
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- Poisson summation for the Schwartz function D_f
  have hP : ∑' n : ℤ, D_f W N β (0 + (n : ℝ)) =
      ∑' n : ℤ, 𝓕 (D_f W N β) (n : ℝ) * fourier n ((0 : ℝ) : UnitAddCircle) :=
    SchwartzMap.tsum_eq_tsum_fourier
      ((D_f_hasCompactSupport W hsupp N hN β).toSchwartzMap (D_f_contDiff W hW N β)) 0
  have hzero : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
  simp only [zero_add, hzero, fourier_eval_zero, mul_one] at hP
  rw [D_tsum_int W hsupp N hN β] at hP
  -- bound of the nonzero frequencies
  have hbound : ∀ k : ℤ, k ≠ 0 →
      ‖𝓕 (D_f W N β) (k : ℝ)‖ ≤ 4 * A * (1 / (k : ℝ) ^ 2) := by
    intro k hk
    rw [D_fourier_eq W N hN β k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hNpos]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hkb : |(k : ℝ)| / 2 ≤ |(k : ℝ) - β| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) β
      linarith
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    have hsq : (k : ℝ) ^ 2 / 4 ≤ ((k : ℝ) - β) ^ 2 := by
      have h3 := pow_le_pow_left₀ (by positivity) hkb 2
      rw [sq_abs, div_pow, sq_abs] at h3
      linarith
    have hξ : (N : ℝ) ^ 2 * (k : ℝ) ^ 2 / 4 ≤ ((N : ℝ) * ((k : ℝ) - β)) ^ 2 := by
      calc (N : ℝ) ^ 2 * (k : ℝ) ^ 2 / 4 = (N : ℝ) ^ 2 * ((k : ℝ) ^ 2 / 4) := by ring
        _ ≤ (N : ℝ) ^ 2 * ((k : ℝ) - β) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ((N : ℝ) * ((k : ℝ) - β)) ^ 2 := by ring
    have hd := hdecay ((N : ℝ) * ((k : ℝ) - β))
    have hI := le_trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg _)) hd
    rw [mul_one_div, le_div_iff₀ hk2]
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hN1) hNpos.le)
      (norm_nonneg (∫ u : ℝ, ((W u : ℝ) : ℂ) * ee (-(u * ((N : ℝ) * ((k : ℝ) - β))))))) hk2.le
    nlinarith [hnn, hI]
  -- remove the zero frequency
  have hh : ∀ k : ℤ, ‖(if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ))‖ ≤
      4 * A * (1 / (k : ℝ) ^ 2) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact hbound k hk
  have hhs : Summable (fun k : ℤ => if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ)) :=
    Summable.of_norm_bounded hsumm hh
  have hsplit : ∀ k : ℤ, 𝓕 (D_f W N β) (k : ℝ) =
      (if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ)) +
        (if k = 0 then 𝓕 (D_f W N β) ((0 : ℤ) : ℝ) else 0) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  have hG0 : 𝓕 (D_f W N β) ((0 : ℤ) : ℝ) = LC W N β 1 := by
    rw [D_LC_one W (hW 0).continuous hsupp N hN β, Real.fourier_real_eq]
    simp
  have hGsum : ∑' k : ℤ, 𝓕 (D_f W N β) (k : ℝ) =
      ∑' k : ℤ, (if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ)) + LC W N β 1 := by
    rw [tsum_congr hsplit,
      Summable.tsum_add hhs (hasSum_ite_eq (0 : ℤ) (𝓕 (D_f W N β) ((0 : ℤ) : ℝ))).summable,
      tsum_ite_eq, hG0]
  have hdiff : LC W N β 1 - smoothSum W N β =
      -∑' k : ℤ, (if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ)) := by
    rw [hP, hGsum]
    ring
  rw [hdiff, norm_neg]
  calc ‖∑' k : ℤ, (if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ))‖
      ≤ ∑' k : ℤ, 4 * A * (1 / (k : ℝ) ^ 2) := tsum_of_norm_bounded hsumm.hasSum hh
    _ ≤ (∑' k : ℤ, 4 * A * (1 / (k : ℝ) ^ 2)) * Real.sqrt (N : ℝ) :=
        le_mul_of_one_le_right hCnn (Real.one_le_sqrt.mpr hN1)

theorem main_term_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (β : ℝ), 1 ≤ N → |β| ≤ 1 / 2 →
      ‖LC W N β 1 - smoothSum W N β‖ ≤ C * Real.sqrt (N : ℝ) := by
  exact D_main_term_poisson W hW hsupp

/-! ### Group E: trivial zeros -/

/-- Every trivial zero number n has real part at most -2n, in all three cases. -/
theorem E_trivialZero_re_le {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (n : ℕ) :
    (GoldbachR581.dirichletTrivialZero ψ n).re ≤ -(2 * (n : ℝ)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]

/-- The logarithmic envelope at level N is a translate of the envelope at level one. -/
theorem E_envelope_translate (W : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (s : ℝ) :
    hcos W 1 0 (s - Real.log (N : ℝ)) = W (Real.exp s / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hexp : Real.exp (s - Real.log (N : ℝ)) = Real.exp s / (N : ℝ) := by
    rw [Real.exp_sub, Real.exp_log hNpos]
  simp [hcos, hexp]

theorem E_norm_hcos_le (W : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (β s : ℝ) :
    ‖hcos W N β s‖ ≤ ‖hcos W 1 0 (s - Real.log (N : ℝ))‖ := by
  rw [E_envelope_translate W N hN s]
  unfold hcos
  rw [norm_mul]
  calc ‖W (Real.exp s / (N : ℝ))‖ * ‖Real.cos (2 * Real.pi * β * Real.exp s)‖
      ≤ ‖W (Real.exp s / (N : ℝ))‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
    _ = ‖W (Real.exp s / (N : ℝ))‖ := mul_one _

theorem E_norm_hsin_le (W : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (β s : ℝ) :
    ‖hsin W N β s‖ ≤ ‖hcos W 1 0 (s - Real.log (N : ℝ))‖ := by
  rw [E_envelope_translate W N hN s]
  unfold hsin
  rw [norm_mul]
  calc ‖W (Real.exp s / (N : ℝ))‖ * ‖Real.sin (2 * Real.pi * β * Real.exp s)‖
      ≤ ‖W (Real.exp s / (N : ℝ))‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
    _ = ‖W (Real.exp s / (N : ℝ))‖ := mul_one _

/-- The mass of a weight dominated by the translated envelope is at most the mass of the
envelope at level one, uniformly in N. -/
theorem E_integral_norm_le (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (h : ℝ → ℝ)
    (hh : ∀ s, ‖h s‖ ≤ ‖hcos W 1 0 (s - Real.log (N : ℝ))‖) :
    (∫ s : ℝ, ‖h s‖) ≤ ∫ v : ℝ, ‖hcos W 1 0 v‖ := by
  have hint : Integrable (hcos W 1 0) :=
    (continuous_hcos W hW 1 0).integrable_of_hasCompactSupport
      (hasCompactSupport_hcos W hsupp 1 le_rfl 0)
  have hint' : Integrable (fun s : ℝ => ‖hcos W 1 0 (s - Real.log (N : ℝ))‖) :=
    (hint.comp_sub_right (Real.log (N : ℝ))).norm
  calc (∫ s : ℝ, ‖h s‖) ≤ ∫ s : ℝ, ‖hcos W 1 0 (s - Real.log (N : ℝ))‖ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hint'
          (Filter.Eventually.of_forall hh)
    _ = ∫ v : ℝ, ‖hcos W 1 0 v‖ :=
        integral_sub_right_eq_self (fun v : ℝ => ‖hcos W 1 0 v‖) (Real.log (N : ℝ))

theorem trivSum_bound (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N Q : ℕ) (ψ : DirichletCharacter ℂ Q) (β : ℝ), 16 ≤ N →
      ‖trivSum ψ W N β‖ ≤ C := by
  have hM0 : 0 ≤ ∫ v : ℝ, ‖hcos W 1 0 v‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨4 * ∫ v : ℝ, ‖hcos W 1 0 v‖, by positivity, ?_⟩
  intro N Q ψ β hN
  set M := ∫ v : ℝ, ‖hcos W 1 0 v‖
  have hN1 : 1 ≤ N := by omega
  have hNr : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 1 ≤ Real.log ((N : ℝ) / 5) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hci : Integrable (hcos W N β) :=
    (continuous_hcos W hW N β).integrable_of_hasCompactSupport
      (hasCompactSupport_hcos W hsupp N hN1 β)
  have hsi : Integrable (hsin W N β) :=
    (continuous_hsin W hW N β).integrable_of_hasCompactSupport
      (hasCompactSupport_hsin W hsupp N hN1 β)
  have hcs : Function.support (hcos W N β) ⊆ Set.Ici (Real.log ((N : ℝ) / 5)) :=
    fun v hv => (tsupport_hcos_subset W hsupp N hN1 β (subset_tsupport _ hv)).1
  have hss : Function.support (hsin W N β) ⊆ Set.Ici (Real.log ((N : ℝ) / 5)) :=
    fun v hv => (tsupport_hsin_subset W hsupp N hN1 β (subset_tsupport _ hv)).1
  have hcM : (∫ s : ℝ, ‖hcos W N β s‖) ≤ M :=
    E_integral_norm_le W hW hsupp N _ (E_norm_hcos_le W N hN1 β)
  have hsM : (∫ s : ℝ, ‖hsin W N β s‖) ≤ M :=
    E_integral_norm_le W hW hsupp N _ (E_norm_hsin_le W N hN1 β)
  have hr : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hpt : ∀ n : ℕ, ‖LC W N β (GoldbachR581.dirichletTrivialZero ψ n)‖ ≤
      2 * M * (1 / 2 : ℝ) ^ n := by
    intro n
    have hz : (GoldbachR581.dirichletTrivialZero ψ n).re ≤ -(2 * (n : ℝ)) :=
      E_trivialZero_re_le ψ n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hz0 : (GoldbachR581.dirichletTrivialZero ψ n).re ≤ 0 := by linarith
    have hexp : Real.exp ((GoldbachR581.dirichletTrivialZero ψ n).re *
        Real.log ((N : ℝ) / 5)) ≤ (1 / 2 : ℝ) ^ n := by
      calc Real.exp ((GoldbachR581.dirichletTrivialZero ψ n).re * Real.log ((N : ℝ) / 5))
          ≤ Real.exp ((n : ℝ) * (-2)) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_nonneg (sub_nonneg.mpr ha) (neg_nonneg.mpr hz0)]
        _ = Real.exp (-2) ^ n := Real.exp_nat_mul _ _
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) hr n
    have h1 := GoldbachR581.norm_laplaceTransform_le_of_re_nonpos hci hcs hz0
    have h2 := GoldbachR581.norm_laplaceTransform_le_of_re_nonpos hsi hss hz0
    have hE0 := Real.exp_nonneg ((GoldbachR581.dirichletTrivialZero ψ n).re *
      Real.log ((N : ℝ) / 5))
    calc ‖LC W N β (GoldbachR581.dirichletTrivialZero ψ n)‖
        ≤ ‖GoldbachR581.laplaceTransform (hcos W N β) (GoldbachR581.dirichletTrivialZero ψ n)‖ +
          ‖Complex.I * GoldbachR581.laplaceTransform (hsin W N β)
            (GoldbachR581.dirichletTrivialZero ψ n)‖ := norm_add_le _ _
      _ = ‖GoldbachR581.laplaceTransform (hcos W N β) (GoldbachR581.dirichletTrivialZero ψ n)‖ +
          ‖GoldbachR581.laplaceTransform (hsin W N β)
            (GoldbachR581.dirichletTrivialZero ψ n)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ M * (1 / 2 : ℝ) ^ n + M * (1 / 2 : ℝ) ^ n := by
          have h1b := h1.trans (mul_le_mul hcM hexp hE0 hM0)
          have h2b := h2.trans (mul_le_mul hsM hexp hE0 hM0)
          linarith
      _ = 2 * M * (1 / 2 : ℝ) ^ n := by ring
  have hsum : HasSum (fun n : ℕ => 2 * M * (1 / 2 : ℝ) ^ n) (2 * M * 2) :=
    hasSum_geometric_two.mul_left (2 * M)
  have hfin := tsum_of_norm_bounded hsum hpt
  unfold trivSum
  linarith

/-! ### Group F: non-stationary phase -/

/-- Region of pairs (kappa, v) where the normalised phase derivative 1 + kappa exp v is
positive. -/
def F_U : Set (ℝ × ℝ) := {p | 0 < 1 + p.1 * Real.exp p.2}

theorem F_isOpen_U : IsOpen F_U := by
  unfold F_U
  exact isOpen_lt continuous_const (by fun_prop)

/-- Region where the amplitude vanishes identically. -/
def F_O : Set (ℝ × ℝ) := {p | Real.exp p.2 < 1 / 5} ∪ {p | 4 / 5 < Real.exp p.2}

theorem F_isOpen_O : IsOpen F_O := by
  unfold F_O
  exact (isOpen_lt (by fun_prop) continuous_const).union (isOpen_lt continuous_const (by fun_prop))

/-- Inverse of the normalised phase derivative. -/
noncomputable def F_G (p : ℝ × ℝ) : ℝ := (1 + p.1 * Real.exp p.2)⁻¹

theorem F_contDiffOn_G : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F_G F_U := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => 1 + p.1 * Real.exp p.2) := by
    fun_prop
  exact h.contDiffOn.inv (fun p hp => ne_of_gt hp)

/-- The iterated amplitudes: start with W (exp v) exp (v / 2), then repeatedly divide by the
normalised phase derivative and differentiate in v. -/
noncomputable def F_iter (W : ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun p => W (Real.exp p.2) * Real.exp (p.2 / 2)
  | (k + 1) => fun p => fderiv ℝ (fun x => F_iter W k x * F_G x) p ((0 : ℝ), (1 : ℝ))

theorem F_contDiffOn_iter (W : ℝ → ℝ) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) (k : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F_iter W k) F_U := by
  induction k with
  | zero =>
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.exp p.2) := by
      fun_prop
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.exp (p.2 / 2)) := by
      fun_prop
    exact ((hW.comp h1).mul h2).contDiffOn
  | succ k ih =>
    have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F_iter W k x * F_G x) F_U :=
      ih.mul F_contDiffOn_G
    have h2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fderiv ℝ (fun x => F_iter W k x * F_G x)) F_U :=
      h1.fderiv_of_isOpen F_isOpen_U (by simp)
    exact h2.clm_apply contDiffOn_const

theorem F_hasDerivAt_iter (W : ℝ → ℝ) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) (k : ℕ)
    (κ v : ℝ) (hp : (κ, v) ∈ F_U) :
    HasDerivAt (fun t : ℝ => F_iter W k (κ, t) * F_G (κ, t)) (F_iter W (k + 1) (κ, v)) v := by
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F_iter W k x * F_G x) F_U :=
    (F_contDiffOn_iter W hW k).mul F_contDiffOn_G
  have h2 : DifferentiableAt ℝ (fun x => F_iter W k x * F_G x) (κ, v) :=
    (h1.contDiffAt (F_isOpen_U.mem_nhds hp)).differentiableAt (by simp)
  have h3 : HasDerivAt (fun t : ℝ => ((κ, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v κ).prodMk (hasDerivAt_id v)
  exact h2.hasFDerivAt.comp_hasDerivAt v h3

theorem F_iter_eq_zero (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (k : ℕ) :
    ∀ p ∈ F_O, F_iter W k p = 0 := by
  induction k with
  | zero =>
    intro p hp
    have hW0 : W (Real.exp p.2) = 0 := by
      by_contra h
      have hmem := hsupp (Function.mem_support.mpr h)
      rcases hp with hp | hp
      · exact absurd hmem.1 (not_le.mpr hp)
      · exact absurd hmem.2 (not_le.mpr hp)
    simp [F_iter, hW0]
  | succ k ih =>
    intro p hp
    have hev : (fun x => F_iter W k x * F_G x) =ᶠ[nhds p] (fun _ => (0 : ℝ)) := by
      filter_upwards [F_isOpen_O.mem_nhds hp] with x hx
      rw [ih x hx, zero_mul]
    show fderiv ℝ (fun x => F_iter W k x * F_G x) p ((0 : ℝ), (1 : ℝ)) = 0
    rw [hev.fderiv_eq]
    simp

theorem F_mem_U (κ v : ℝ) (hκ : |κ| ≤ 1 / 2) (hv : v ≤ 0) : (κ, v) ∈ F_U := by
  have he : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
  have hpos : 0 < Real.exp v := Real.exp_pos v
  have h1 := abs_le.mp hκ
  show 0 < 1 + κ * Real.exp v
  nlinarith [h1.1, h1.2]

theorem F_mem_O_left (κ v : ℝ) (hv : v ≤ -5) : (κ, v) ∈ F_O := by
  left
  show Real.exp v < 1 / 5
  have h1 : Real.exp v ≤ Real.exp (-5) := Real.exp_le_exp.mpr hv
  have h2 : (5 : ℝ) + 1 ≤ Real.exp 5 := Real.add_one_le_exp 5
  have h3 : Real.exp (-5) = (Real.exp 5)⁻¹ := Real.exp_neg 5
  have h4 : (Real.exp 5)⁻¹ < 1 / 5 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith

theorem F_mem_O_right (κ v : ℝ) (hv : 0 ≤ v) : (κ, v) ∈ F_O := by
  right
  show 4 / 5 < Real.exp v
  have h1 : (1 : ℝ) ≤ Real.exp v := Real.one_le_exp hv
  linarith

/-- One integration by parts against the oscillating factor on the interval from -5 to 0. -/
theorem F_ibp (B B' : ℝ → ℝ) (γ lam : ℝ)
    (hB : ∀ v ∈ Set.Icc (-5 : ℝ) 0, HasDerivAt B (B' v) v)
    (hB' : ContinuousOn B' (Set.Icc (-5 : ℝ) 0))
    (ha : B (-5) = 0) (hb : B 0 = 0) :
    ∫ v in (-5 : ℝ)..0, ((B v * (γ + 2 * Real.pi * lam * Real.exp v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      Complex.I * ∫ v in (-5 : ℝ)..0, ((B' v : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) := by
  have hE : ∀ x : ℝ, HasDerivAt
      (fun v : ℝ => Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((γ * x + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I) *
        (((γ + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I)) x := by
    intro x
    have h1 : HasDerivAt (fun v : ℝ => γ * v + 2 * Real.pi * lam * Real.exp v)
        (γ + 2 * Real.pi * lam * Real.exp x) x := by
      have h0 := ((hasDerivAt_id' x).const_mul γ).add
        ((Real.hasDerivAt_exp x).const_mul (2 * Real.pi * lam))
      rw [mul_one] at h0
      exact h0
    exact ((h1.ofReal_comp).mul_const Complex.I).cexp
  have hEc : Continuous
      (fun v : ℝ => Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) *
        Complex.I)) := by
    fun_prop
  have hu : ∀ x ∈ Set.uIcc (-5 : ℝ) 0,
      HasDerivAt (fun v : ℝ => ((B v : ℝ) : ℂ)) ((B' x : ℝ) : ℂ) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact (hB x hx).ofReal_comp
  have hu' : IntervalIntegrable (fun x : ℝ => ((B' x : ℝ) : ℂ)) volume (-5) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    exact Complex.continuous_ofReal.comp_continuousOn hB'
  have hv' : IntervalIntegrable
      (fun x : ℝ => Complex.exp (((γ * x + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) *
        Complex.I) * (((γ + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I))
      volume (-5) 0 := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ => hE x) hu' hv'
  have hL : ∫ v in (-5 : ℝ)..0, ((B v * (γ + 2 * Real.pi * lam * Real.exp v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      -Complex.I * ∫ x in (-5 : ℝ)..0, ((B x : ℝ) : ℂ) *
        (Complex.exp (((γ * x + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I) *
          (((γ + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [Complex.ofReal_mul (B x)]
    linear_combination ((B x : ℂ) * ((γ + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) *
      Complex.exp (((γ * x + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I)) *
        Complex.I_sq
  rw [hL, key, ha, hb]
  simp

/-- One step of the iteration: the amplitude of index k is traded for the amplitude of index
k + 1 at the cost of a factor I / gamma. -/
theorem F_step (W : ℝ → ℝ) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (k : ℕ) (κ γ lam : ℝ)
    (hκ : |κ| ≤ 1 / 2) (hγ : γ ≠ 0) (hlam : 2 * Real.pi * lam = κ * γ) :
    ∫ v in (-5 : ℝ)..0, ((F_iter W k (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      Complex.I / (γ : ℂ) * ∫ v in (-5 : ℝ)..0, ((F_iter W (k + 1) (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) := by
  have hmemU : ∀ v ∈ Set.Icc (-5 : ℝ) 0, (κ, v) ∈ F_U := fun v hv => F_mem_U κ v hκ hv.2
  have hB : ∀ v ∈ Set.Icc (-5 : ℝ) 0,
      HasDerivAt (fun t : ℝ => F_iter W k (κ, t) * F_G (κ, t)) (F_iter W (k + 1) (κ, v)) v :=
    fun v hv => F_hasDerivAt_iter W hW k κ v (hmemU v hv)
  have hB' : ContinuousOn (fun v : ℝ => F_iter W (k + 1) (κ, v)) (Set.Icc (-5 : ℝ) 0) := by
    have hc : ContinuousOn (F_iter W (k + 1)) F_U :=
      (F_contDiffOn_iter W hW (k + 1)).continuousOn
    have hpair : ContinuousOn (fun v : ℝ => ((κ, v) : ℝ × ℝ)) (Set.Icc (-5 : ℝ) 0) := by
      fun_prop
    exact hc.comp hpair hmemU
  have ha : F_iter W k (κ, -5) * F_G (κ, -5) = 0 := by
    rw [F_iter_eq_zero W hsupp k _ (F_mem_O_left κ (-5) le_rfl), zero_mul]
  have hb : F_iter W k (κ, 0) * F_G (κ, 0) = 0 := by
    rw [F_iter_eq_zero W hsupp k _ (F_mem_O_right κ 0 le_rfl), zero_mul]
  have key := F_ibp (fun t : ℝ => F_iter W k (κ, t) * F_G (κ, t))
    (fun v : ℝ => F_iter W (k + 1) (κ, v)) γ lam hB hB' ha hb
  have hL : ∫ v in (-5 : ℝ)..0,
        ((F_iter W k (κ, v) * F_G (κ, v) * (γ + 2 * Real.pi * lam * Real.exp v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      (γ : ℂ) * ∫ v in (-5 : ℝ)..0, ((F_iter W k (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hv
    have hpos : 0 < 1 + κ * Real.exp v := hmemU v hv
    have hne : 1 + κ * Real.exp v ≠ 0 := hpos.ne'
    have hreal : F_iter W k (κ, v) * F_G (κ, v) * (γ + 2 * Real.pi * lam * Real.exp v) =
        γ * F_iter W k (κ, v) := by
      rw [hlam]
      simp only [F_G]
      field_simp
    show ((F_iter W k (κ, v) * F_G (κ, v) * (γ + 2 * Real.pi * lam * Real.exp v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      (γ : ℂ) * (((F_iter W k (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I))
    rw [hreal, Complex.ofReal_mul]
    ring
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have key2 := hL.symm.trans key
  rw [div_mul_eq_mul_div, ← key2, mul_div_cancel_left₀ _ hγc]

/-- Three integrations by parts in the logarithmic variable: the phase
gamma * v + 2 pi lam exp v has derivative of size at least 3 |gamma| / 5 on the support of
v -> W (exp v) as soon as 4 pi |lam| <= |gamma|. -/
theorem nonstationary_phase_cubic (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam γ : ℝ), 1 ≤ |γ| → 4 * Real.pi * |lam| ≤ |γ| →
      ‖∫ v : ℝ, ((W (Real.exp v) * Real.exp (v / 2) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I)‖ ≤
        C / |γ| ^ 3 := by
  have hWs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W := contDiff_infty.mpr hW
  have hK : IsCompact (Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Icc (-5 : ℝ) 0) :=
    isCompact_Icc.prod isCompact_Icc
  have hKU : Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Icc (-5 : ℝ) 0 ⊆ F_U := by
    rintro ⟨κ, v⟩ ⟨h1, h2⟩
    exact F_mem_U κ v (abs_le.mpr h1) h2.2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((F_contDiffOn_iter W hWs 3).continuousOn.mono hKU)
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM ((0 : ℝ), (0 : ℝ)) ⟨by norm_num, by norm_num⟩)
  refine ⟨5 * M, by positivity, ?_⟩
  intro lam γ hγ hlam
  have hγpos : 0 < |γ| := by linarith
  have hγne : γ ≠ 0 := abs_pos.mp hγpos
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 2 * Real.pi * lam / γ := ⟨_, rfl⟩
  have hκ : |κ| ≤ 1 / 2 := by
    rw [hκdef, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hγpos]
    linarith
  have hlam' : 2 * Real.pi * lam = κ * γ := by
    rw [hκdef]
    field_simp
  have hF0 : ∀ v : ℝ, F_iter W 0 (κ, v) = W (Real.exp v) * Real.exp (v / 2) := fun v => rfl
  have h0 : ∫ v : ℝ, ((W (Real.exp v) * Real.exp (v / 2) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      ∫ v in (-5 : ℝ)..0, ((F_iter W 0 (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    simp only [hF0]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => ?_)
    have hO : (κ, v) ∈ F_O := by
      by_cases h : v ≤ -5
      · exact F_mem_O_left κ v h
      · refine F_mem_O_right κ v ?_
        by_contra h2
        exact hv ⟨not_le.mp h, (not_le.mp h2).le⟩
    have hz := F_iter_eq_zero W hsupp 0 _ hO
    rw [hF0] at hz
    rw [hz]
    simp
  have hJ : ‖∫ v in (-5 : ℝ)..0, ((F_iter W 3 (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I)‖ ≤
      M * |(0 : ℝ) - (-5)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv => ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hv
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hb := hM (κ, v) ⟨abs_le.mp hκ, ⟨hv.1.le, hv.2⟩⟩
    rw [Complex.norm_real]
    exact hb
  have h5 : |(0 : ℝ) - (-5)| = 5 := by norm_num
  rw [h5] at hJ
  rw [h0, F_step W hWs hsupp 0 κ γ lam hκ hγne hlam',
    F_step W hWs hsupp 1 κ γ lam hκ hγne hlam', F_step W hWs hsupp 2 κ γ lam hκ hγne hlam']
  simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have hγ3 : 0 < |γ| ^ 3 := by positivity
  rw [le_div_iff₀ hγ3]
  have hid : ∀ x : ℝ, 1 / |γ| * (1 / |γ| * (1 / |γ| * x)) * |γ| ^ 3 = x := by
    intro x
    field_simp
  rw [hid]
  linarith

/-! ### Group G: high zeros -/

theorem LC_critical_line_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (β γ : ℝ), 1 ≤ N → 1 ≤ |γ| →
      4 * Real.pi * (N : ℝ) * |β| ≤ |γ| →
      ‖LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ≤ C * Real.sqrt (N : ℝ) / |γ| ^ 3 := by
  obtain ⟨C, hC, h⟩ := nonstationary_phase_cubic W hW hsupp
  refine ⟨C, hC, ?_⟩
  intro N β γ hN hγ hph
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hlam : 4 * Real.pi * |(N : ℝ) * β| ≤ |γ| := by
    rw [abs_mul, abs_of_pos hNpos]
    linarith
  have hb := h ((N : ℝ) * β) γ hγ hlam
  have hnorm : ‖((N : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ = Real.sqrt (N : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Real.sqrt_eq_rpow]
    congr 1
    simp
  rw [LC_critical_line_eq W (hW 0).continuous hsupp N hN β γ, norm_mul, hnorm]
  calc Real.sqrt (N : ℝ) * ‖∫ v : ℝ, ((W (Real.exp v) * Real.exp (v / 2) : ℝ) : ℂ) *
          Complex.exp (((γ * v + 2 * Real.pi * ((N : ℝ) * β) * Real.exp v : ℝ) : ℂ) *
            Complex.I)‖
      ≤ Real.sqrt (N : ℝ) * (C / |γ| ^ 3) :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = C * Real.sqrt (N : ℝ) / |γ| ^ 3 := by ring

/-- In the half plane re z < 1 the signed order of a Dirichlet L-function is its analytic
order. -/
theorem G_dirichletOrder_eq_natOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) :
    GoldbachR581.dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z :=
    GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he
      norm_num [he] at hz))
  have hm := GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt hn]
  simp

theorem zeroHigh_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q) (T β : ℝ),
      ψ.IsPrimitive →
      (∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2) →
      1 ≤ N → 2 ≤ T → 4 * Real.pi * (N : ℝ) * |β| ≤ T →
      ‖zeroHigh ψ W N T β‖ ≤
        C * Real.sqrt (N : ℝ) * (Real.log ((Q : ℝ) * T) + 6) / T ^ 2 := by
  classical
  obtain ⟨C, hC, h⟩ := LC_critical_line_bound W hW hsupp
  refine ⟨8 * C, by positivity, ?_⟩
  intro N Q _ ψ T β hψ hRH hN hT hph
  have hA : 0 ≤ C * Real.sqrt (N : ℝ) := mul_nonneg hC (Real.sqrt_nonneg _)
  have hU : ∀ z : ℂ,
      ‖(if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0)‖ ≠ 0 →
      z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖(if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0)‖ ≤
        (C * Real.sqrt (N : ℝ)) *
          ((analyticOrderNatAt ψ.LFunction z : ℝ) / |z.im| ^ 3) := by
    intro z hz
    have hTz : T < |z.im| := by
      by_contra hcon
      exact hz (by rw [ite_eq_right hcon, norm_zero])
    have hstrip : z.re ∈ Set.Ioo (0 : ℝ) 1 := by
      by_contra hcon
      exact hz (by rw [ite_eq_left hTz, GoldbachR581.dirichletCriticalZeroTerm, ite_eq_right hcon, norm_zero])
    have hord : GoldbachR581.dirichletOrder ψ z ≠ 0 := by
      intro h0
      exact hz (by
        rw [ite_eq_left hTz, GoldbachR581.dirichletCriticalZeroTerm, ite_eq_left hstrip, h0, Int.cast_zero,
          zero_mul, norm_zero])
    have hnat := G_dirichletOrder_eq_natOrder ψ hstrip.2
    have hLzero : ψ.LFunction z = 0 := by
      by_contra hne
      have ha : AnalyticAt ℂ ψ.LFunction z :=
        GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
          intro he
          have h1 := hstrip.2
          norm_num [he] at h1))
      have horder := (ha.analyticOrderAt_eq_zero).2 hne
      apply hord
      rw [hnat]
      simp [analyticOrderNatAt, horder]
    have hRe := hRH z hstrip.1 hstrip.2 hLzero
    refine ⟨hRe, hTz.le, ?_⟩
    have hzeq : (1 / 2 : ℂ) + (z.im : ℂ) * Complex.I = z := by
      apply Complex.ext
      · simp [hRe]
      · simp
    have hγ1 : 1 ≤ |z.im| := by linarith
    have hb := h N β z.im hN hγ1 (by linarith)
    rw [hzeq] at hb
    rw [ite_eq_left hTz, GoldbachR581.dirichletCriticalZeroTerm, ite_eq_left hstrip, hnat, Int.cast_natCast,
      norm_mul, Complex.norm_natCast]
    calc (analyticOrderNatAt ψ.LFunction z : ℝ) * ‖LC W N β z‖
        ≤ (analyticOrderNatAt ψ.LFunction z : ℝ) * (C * Real.sqrt (N : ℝ) / |z.im| ^ 3) :=
          mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = (C * Real.sqrt (N : ℝ)) * ((analyticOrderNatAt ψ.LFunction z : ℝ) / |z.im| ^ 3) := by
          ring
  obtain ⟨hUsum, hUbound⟩ := GoldbachZeroCount.primitive_tsum_tail_norm_bound ψ hψ hT hA
    (fun z : ℂ =>
      ‖(if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0)‖)
    (fun _ => norm_nonneg _) hU
  have hnorm : ‖zeroHigh ψ W N T β‖ ≤ ∑' z : ℂ,
      ‖(if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0)‖ :=
    norm_tsum_le_tsum_norm hUsum
  calc ‖zeroHigh ψ W N T β‖
      ≤ (C * Real.sqrt (N : ℝ)) * (8 * (Real.log ((Q : ℝ) * T) + 6) / T ^ 2) :=
        hnorm.trans hUbound
    _ = 8 * C * Real.sqrt (N : ℝ) * (Real.log ((Q : ℝ) * T) + 6) / T ^ 2 := by ring

/-! ### Group H: low zeros, analytic part (Plancherel and the kernel bound) -/

/-- Bessel form of Plancherel on a window of frequencies. -/
theorem fourier_window_L2_le (G : ℝ → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    IntervalIntegrable (fun β : ℝ => ‖∫ x : ℝ, G x * ee (β * x)‖ ^ 2) MeasureTheory.volume
      (-Δ) Δ ∧
    intervalIntegral (fun β : ℝ => ‖∫ x : ℝ, G x * ee (β * x)‖ ^ 2) (-Δ) Δ
      MeasureTheory.volume ≤ ∫ x : ℝ, ‖G x‖ ^ 2 := by
  have key : ∀ β : ℝ, ∫ x : ℝ, G x * ee (β * x) =
      (FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β) := by
    intro β
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [ee, smul_eq_mul, HasCompactSupport.toSchwartzMap_toFun]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hcontF : Continuous (fun β : ℝ => (FourierTransform.fourier (hGc.toSchwartzMap hG)) β) :=
    (FourierTransform.fourier (hGc.toSchwartzMap hG)).continuous
  have hcont : Continuous
      (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2) := by
    fun_prop
  have hint : Integrable
      (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) β‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hcontF.aestronglyMeasurable).mp
      (SchwartzMap.memLp (FourierTransform.fourier (hGc.toSchwartzMap hG)) 2)
  have hint' : Integrable
      (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2) :=
    hint.comp_neg
  have hfun : (fun β : ℝ => ‖∫ x : ℝ, G x * ee (β * x)‖ ^ 2) =
      (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2) := by
    funext β
    rw [key β]
  rw [hfun]
  refine ⟨hcont.intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith)]
  calc ∫ β in Set.Ioc (-Δ) Δ, ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2
      ≤ ∫ β : ℝ, ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2 :=
        setIntegral_le_integral hint' (Filter.Eventually.of_forall (fun β => by positivity))
    _ = ∫ β : ℝ, ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) β‖ ^ 2 :=
        integral_neg_eq_self
          (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) β‖ ^ 2) volume
    _ = ∫ x : ℝ, ‖(hGc.toSchwartzMap hG) x‖ ^ 2 :=
        SchwartzMap.integral_norm_sq_fourier (hGc.toSchwartzMap hG)
    _ = ∫ x : ℝ, ‖G x‖ ^ 2 := rfl

/-- Physical-side function whose Fourier transform is the weighted sum of LC over ordinates. -/
noncomputable def lowKernelFun (W : ℝ → ℝ) (N : ℕ) (S : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((W (x / (N : ℝ)) : ℝ) : ℂ) * Finset.sum S (fun γ => (m γ : ℂ) *
    (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I))

/-- The scaled weight x -> W (x / N) vanishes off the interval from N/5 to 4N/5. -/
theorem H_scaled_weight_mem (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) {x : ℝ}
    (hx : W (x / (N : ℝ)) ≠ 0) : x ∈ Set.Icc ((N : ℝ) / 5) (4 * (N : ℝ) / 5) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hmem := hsupp (Function.mem_support.mpr hx)
  constructor
  · have h := (le_div_iff₀ hNpos).mp hmem.1
    linarith
  · have h := (div_le_iff₀ hNpos).mp hmem.2
    linarith

theorem H_scaled_weight_eq_zero (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) {x : ℝ}
    (hx : x < (N : ℝ) / 5) : W (x / (N : ℝ)) = 0 := by
  by_contra h
  have := (H_scaled_weight_mem W hsupp N hN h).1
  linarith

/-- Any multiple of the scaled weight has compact support. -/
theorem H_hasCompactSupport_weight_mul (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (F : ℝ → ℂ) :
    HasCompactSupport (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * F x) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (N : ℝ) / 5) (b := 4 * (N : ℝ) / 5))
    (fun x hx => ?_)
  have h0 : W (x / (N : ℝ)) = 0 := by
    by_contra h
    exact hx (H_scaled_weight_mem W hsupp N hN h)
  simp [h0]

/-- One term of the physical-side function is smooth. -/
theorem H_term_contDiff (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ s) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hWs : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  rw [contDiff_iff_contDiffAt]
  intro x0
  rcases lt_or_ge x0 ((N : ℝ) / 5) with hx | hx
  · have hev : (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ s) =ᶠ[nhds x0]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds hx] with x hxlt
      rw [H_scaled_weight_eq_zero W hsupp N hN hxlt]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : 0 < x0 := lt_of_lt_of_le (by positivity) hx
    have hev : (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ s) =ᶠ[nhds x0]
        (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((Real.log x : ℝ) : ℂ) * s)) := by
      filter_upwards [Ioi_mem_nhds hx0] with x hxpos
      have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hxpos)
      rw [Complex.cpow_def_of_ne_zero hxne, Complex.ofReal_log (le_of_lt hxpos)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ)) x0 :=
      (Complex.ofRealCLM.contDiff.comp (hWs.comp (contDiff_id.div_const _))).contDiffAt
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞) Real.log x0 := Real.contDiffAt_log.mpr hx0.ne'
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => ((Real.log x : ℝ) : ℂ) * s) x0 :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x0 hlog).mul contDiffAt_const
    exact h1.mul h2.cexp

/-- The physical-side function is smooth. -/
theorem H_lowKernelFun_contDiff (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N)
    (S : Finset ℝ) (m : ℝ → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (lowKernelFun W N S m) := by
  have hfun : lowKernelFun W N S m = fun x : ℝ => Finset.sum S (fun γ => (m γ : ℂ) *
      (((W (x / (N : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I))) := by
    funext x
    unfold lowKernelFun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    ring
  rw [hfun]
  exact ContDiff.sum (fun γ _ => contDiff_const.mul (H_term_contDiff W hW hsupp N hN _))

theorem H_lowKernelFun_hasCompactSupport (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N)
    (S : Finset ℝ) (m : ℝ → ℝ) : HasCompactSupport (lowKernelFun W N S m) :=
  H_hasCompactSupport_weight_mul W hsupp N hN _

/-- The physical-side function on the exponential scale. -/
theorem H_kernel_exp (W : ℝ → ℝ) (N : ℕ) (S : Finset ℝ) (m : ℝ → ℝ) (y : ℝ) :
    Real.exp y * ‖lowKernelFun W N S m (Real.exp y)‖ ^ 2 =
      W (Real.exp y / (N : ℝ)) ^ 2 * ‖Finset.sum S (fun γ => (m γ : ℂ) *
        Complex.exp (((γ * y : ℝ) : ℂ) * Complex.I))‖ ^ 2 := by
  have hterm : ∀ γ : ℝ, ((Real.exp y : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      ((Real.exp (-y / 2) : ℝ) : ℂ) * Complex.exp (((γ * y : ℝ) : ℂ) * Complex.I) := by
    intro γ
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : Finset.sum S (fun γ => (m γ : ℂ) *
      ((Real.exp y : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) =
      ((Real.exp (-y / 2) : ℝ) : ℂ) * Finset.sum S (fun γ => (m γ : ℂ) *
        Complex.exp (((γ * y : ℝ) : ℂ) * Complex.I)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [hterm γ]
    ring
  have hE : Real.exp y * Real.exp (-y / 2) ^ 2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    have h0 : y + (-y / 2 + -y / 2) = 0 := by ring
    rw [h0, Real.exp_zero]
  unfold lowKernelFun
  rw [hsum, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, mul_pow, sq_abs]
  linear_combination (W (Real.exp y / (N : ℝ)) ^ 2 * ‖Finset.sum S (fun γ => (m γ : ℂ) *
        Complex.exp (((γ * y : ℝ) : ℂ) * Complex.I))‖ ^ 2) * hE

/-- Expansion of the weighted mean square of an exponential polynomial into Laplace
transforms of the weight on the imaginary axis. -/
theorem H_quad_expand (h : ℝ → ℝ) (hh : Continuous h) (hhc : HasCompactSupport h)
    (S : Finset ℝ) (c : ℝ → ℂ) :
    (((∫ u : ℝ, h u * ‖Finset.sum S (fun γ => c γ *
        Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2 : ℝ)) : ℂ) =
      Finset.sum S (fun γ => Finset.sum S (fun γ' =>
        c γ * (starRingEnd ℂ) (c γ') *
          GoldbachR581.laplaceTransform h (((γ - γ' : ℝ) : ℂ) * Complex.I))) := by
  rw [← integral_complex_ofReal]
  have hpt : ∀ u : ℝ, ((h u * ‖Finset.sum S (fun γ => c γ *
        Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) =
      Finset.sum S (fun γ => Finset.sum S (fun γ' =>
        c γ * (starRingEnd ℂ) (c γ') * ((h u : ℂ) *
          Complex.exp ((((γ - γ' : ℝ) : ℂ) * Complex.I) * (u : ℂ))))) := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ' _ => ?_)
    have hexp : Complex.exp ((((γ - γ' : ℝ) : ℂ) * Complex.I) * (u : ℂ)) =
        Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
          (starRingEnd ℂ) (Complex.exp (((γ' * u : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [hexp, map_mul]
    ring
  simp only [hpt]
  have hI : ∀ γ γ' : ℝ, Integrable (fun u : ℝ => c γ * (starRingEnd ℂ) (c γ') * ((h u : ℂ) *
      Complex.exp ((((γ - γ' : ℝ) : ℂ) * Complex.I) * (u : ℂ)))) := by
    intro γ γ'
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hhc.comp_left Complex.ofReal_zero).mul_right
  rw [integral_finsetSum S (fun γ _ => integrable_finsetSum S (fun γ' _ => hI γ γ'))]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [integral_finsetSum S (fun γ' _ => hI γ γ')]
  refine Finset.sum_congr rfl (fun γ' _ => ?_)
  rw [integral_const_mul]
  rfl

/-- Support of the squared weight on the logarithmic scale. -/
theorem H_sq_weight_tsupport (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    tsupport (fun v : ℝ => W (Real.exp v) ^ 2) ⊆
      Set.Icc (Real.log (1 / 5)) (Real.log (4 / 5)) := by
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  have hW0 : W (Real.exp v) ≠ 0 := by
    intro h0
    apply hv
    simp [h0]
  have hmem := hsupp (Function.mem_support.mpr hW0)
  constructor
  · have h := Real.log_le_log (by norm_num) hmem.1
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log (Real.exp_pos v) hmem.2
    rwa [Real.log_exp] at h

/-- Quadratic decay of the Mellin kernel of the squared weight on the imaginary axis. -/
theorem H_sq_weight_laplace_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      ‖GoldbachR581.laplaceTransform (fun v : ℝ => W (Real.exp v) ^ 2)
        ((t : ℂ) * Complex.I)‖ ≤ K * (4 / (4 + t ^ 2)) := by
  have hWs : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  have hh1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => W (Real.exp v) ^ 2) :=
    (hWs.comp Real.contDiff_exp).pow 2
  have hts := H_sq_weight_tsupport W hsupp
  have hK0 : 0 ≤ (∫ x : ℝ, ‖(fun v : ℝ => W (Real.exp v) ^ 2) x‖) +
      (∫ x : ℝ, ‖iteratedDeriv 2 (fun v : ℝ => W (Real.exp v) ^ 2) x‖) := by
    refine add_nonneg ?_ ?_
    · exact integral_nonneg (fun _ => norm_nonneg _)
    · exact integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨(∫ x : ℝ, ‖(fun v : ℝ => W (Real.exp v) ^ 2) x‖) +
    (∫ x : ℝ, ‖iteratedDeriv 2 (fun v : ℝ => W (Real.exp v) ^ 2) x‖), hK0, ?_⟩
  intro t
  have hb := GoldbachR581.laplaceTransform_contour_bound hh1 hts 2 ((t : ℂ) * Complex.I)
  have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
  have him : ((t : ℂ) * Complex.I).im = t := by simp
  rw [hre, him, zero_mul, zero_mul, max_self, Real.exp_zero, mul_one, sq_abs] at hb
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h1 : ‖GoldbachR581.laplaceTransform (fun v : ℝ => W (Real.exp v) ^ 2)
      ((t : ℂ) * Complex.I)‖ ≤
      ((∫ x : ℝ, ‖(fun v : ℝ => W (Real.exp v) ^ 2) x‖) +
        (∫ x : ℝ, ‖iteratedDeriv 2 (fun v : ℝ => W (Real.exp v) ^ 2) x‖)) / (1 + t ^ 2) := by
    rw [le_div_iff₀ hpos]
    linarith
  refine h1.trans ?_
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith [sq_nonneg t]

/-- Energy of the physical-side function: Mellin kernel of W squared with quadratic decay. -/
theorem lowKernelFun_energy_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : Finset ℝ) (m : ℝ → ℝ), 1 ≤ N → (∀ γ ∈ S, 0 ≤ m γ) →
      ∫ x : ℝ, ‖lowKernelFun W N S m x‖ ^ 2 ≤
        C * Finset.sum S (fun γ => Finset.sum S (fun γ' =>
          m γ * m γ' * (4 / (4 + (γ - γ') ^ 2)))) := by
  have hWs : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  have hh1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => W (Real.exp v) ^ 2) :=
    (hWs.comp Real.contDiff_exp).pow 2
  have hhc : HasCompactSupport (fun v : ℝ => W (Real.exp v) ^ 2) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (H_sq_weight_tsupport W hsupp)
  obtain ⟨K, hK0, hLbound⟩ := H_sq_weight_laplace_bound W hW hsupp
  refine ⟨K, hK0, ?_⟩
  intro N S m hN hm
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hzero : ∀ x : ℝ, x ∉ Set.Ioi (0 : ℝ) → ‖lowKernelFun W N S m x‖ ^ 2 = 0 := by
    intro x hx
    have hx0 : x ≤ 0 := not_lt.mp hx
    have h0 : W (x / (N : ℝ)) = 0 :=
      H_scaled_weight_eq_zero W hsupp N hN (lt_of_le_of_lt hx0 (by positivity))
    simp [lowKernelFun, h0]
  have hstep : ∫ x : ℝ, ‖lowKernelFun W N S m x‖ ^ 2 =
      ∫ u : ℝ, (fun v : ℝ => W (Real.exp v) ^ 2) u * ‖Finset.sum S (fun γ =>
        ((m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← integral_comp_exp (fun x : ℝ => ‖lowKernelFun W N S m x‖ ^ 2),
      ← integral_add_right_eq_self
        (fun v : ℝ => Real.exp v • ‖lowKernelFun W N S m (Real.exp v)‖ ^ 2) (Real.log (N : ℝ))]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only [smul_eq_mul]
    rw [H_kernel_exp]
    have hexp : Real.exp (u + Real.log (N : ℝ)) / (N : ℝ) = Real.exp u := by
      rw [Real.exp_add, Real.exp_log hNpos]
      field_simp
    rw [hexp]
    have hs : Finset.sum S (fun γ => (m γ : ℂ) *
        Complex.exp (((γ * (u + Real.log (N : ℝ)) : ℝ) : ℂ) * Complex.I)) =
        Finset.sum S (fun γ =>
          ((m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I)) := by
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hs]
  rw [hstep]
  have hreal := H_quad_expand (fun v : ℝ => W (Real.exp v) ^ 2) hh1.continuous hhc S
    (fun γ => (m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I))
  have hnormc : ∀ γ ∈ S,
      ‖(m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)‖ = m γ := by
    intro γ hγ
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hm γ hγ)]
  calc ∫ u : ℝ, (fun v : ℝ => W (Real.exp v) ^ 2) u * ‖Finset.sum S (fun γ =>
        ((m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2
      ≤ ‖(((∫ u : ℝ, (fun v : ℝ => W (Real.exp v) ^ 2) u * ‖Finset.sum S (fun γ =>
        ((m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2 : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
    _ ≤ Finset.sum S (fun γ => Finset.sum S (fun γ' =>
          m γ * m γ' * (K * (4 / (4 + (γ - γ') ^ 2))))) := by
        rw [hreal]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun γ hγ => ?_))
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun γ' hγ' => ?_))
        rw [norm_mul, norm_mul, RCLike.norm_conj, hnormc γ hγ, hnormc γ' hγ']
        exact mul_le_mul_of_nonneg_left (hLbound (γ - γ')) (mul_nonneg (hm γ hγ) (hm γ' hγ'))
    _ = K * Finset.sum S (fun γ => Finset.sum S (fun γ' =>
          m γ * m γ' * (4 / (4 + (γ - γ') ^ 2)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ' _ => ?_)
        ring

/-- One value of LC on the critical line as a Fourier integral over the whole line. -/
theorem H_term_integral (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β γ : ℝ) :
    LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      ∫ x : ℝ, (((W (x / (N : ℝ)) : ℝ) : ℂ) *
        (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) * ee (β * x) := by
  have hz : ∀ x : ℝ, x ∉ Set.Ioi (0 : ℝ) → ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x) *
      (x : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I - 1) = 0 := by
    intro x hx
    have hx0 : x ≤ 0 := not_lt.mp hx
    rw [H_scaled_weight_eq_zero W hsupp N hN (lt_of_le_of_lt hx0 (by positivity))]
    simp
  rw [LC_eq_integral W (hW 0).continuous hsupp N hN β _,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have he : (1 / 2 : ℂ) + (γ : ℂ) * Complex.I - 1 = (-1 / 2 : ℂ) + (γ : ℂ) * Complex.I := by
    ring
  simp only [he]
  ring

/-- The weighted sum of LC over ordinates is the Fourier integral of the physical-side
function. -/
theorem H_sum_LC_eq (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N)
    (S : Finset ℝ) (m : ℝ → ℝ) (β : ℝ) :
    Finset.sum S (fun γ => (m γ : ℂ) * LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) =
      ∫ x : ℝ, lowKernelFun W N S m x * ee (β * x) := by
  have hee : Continuous (fun x : ℝ => ee (β * x)) := by
    unfold ee
    fun_prop
  have hI : ∀ γ : ℝ, Integrable (fun x : ℝ => (m γ : ℂ) * ((((W (x / (N : ℝ)) : ℝ) : ℂ) *
      (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) * ee (β * x))) := by
    intro γ
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (H_term_contDiff W hW hsupp N hN _).continuous.mul hee
    · exact (H_hasCompactSupport_weight_mul W hsupp N hN _).mul_right
  have hfun : (fun x : ℝ => lowKernelFun W N S m x * ee (β * x)) =
      fun x : ℝ => Finset.sum S (fun γ => (m γ : ℂ) * ((((W (x / (N : ℝ)) : ℝ) : ℂ) *
        (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) * ee (β * x))) := by
    funext x
    unfold lowKernelFun
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    ring
  rw [hfun, integral_finsetSum S (fun γ _ => hI γ)]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [integral_const_mul, H_term_integral W hW hsupp N hN β γ]

theorem low_sum_L2_kernel_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : Finset ℝ) (m : ℝ → ℝ) (Δ : ℝ), 1 ≤ N → 0 ≤ Δ →
      (∀ γ ∈ S, 0 ≤ m γ) →
      IntervalIntegrable (fun β : ℝ => ‖Finset.sum S (fun γ => (m γ : ℂ) *
        LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ ^ 2) MeasureTheory.volume (-Δ) Δ ∧
      intervalIntegral (fun β : ℝ => ‖Finset.sum S (fun γ => (m γ : ℂ) *
        LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ ^ 2) (-Δ) Δ MeasureTheory.volume ≤
        C * Finset.sum S (fun γ => Finset.sum S (fun γ' =>
          m γ * m γ' * (4 / (4 + (γ - γ') ^ 2)))) := by
  obtain ⟨C, hC, h⟩ := lowKernelFun_energy_bound W hW hsupp
  refine ⟨C, hC, ?_⟩
  intro N S m Δ hN hΔ hm
  have hfun : (fun β : ℝ => ‖Finset.sum S (fun γ => (m γ : ℂ) *
      LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ ^ 2) =
      (fun β : ℝ => ‖∫ x : ℝ, lowKernelFun W N S m x * ee (β * x)‖ ^ 2) := by
    funext β
    rw [H_sum_LC_eq W hW hsupp N hN S m β]
  rw [hfun]
  obtain ⟨h1, h2⟩ := fourier_window_L2_le (lowKernelFun W N S m)
    (H_lowKernelFun_contDiff W hW hsupp N hN S m)
    (H_lowKernelFun_hasCompactSupport W hsupp N hN S m) Δ hΔ
  exact ⟨h1, h2.trans (h N S m hN hm)⟩

/-! ### Group I: low zeros, arithmetic part (zero packing) -/

/-- A unit-window multiplicity bound controls the Poisson row at every scale up to one. -/
theorem I_poisson_packing {ι : Type*} (S : Finset ι) (γ w : ι → ℝ)
    (hw : ∀ j ∈ S, 0 ≤ w j) {M : ℝ} (hM : 0 ≤ M)
    (localMass : ∀ c : ℝ, Finset.sum (S.filter (fun j => |γ j - c| ≤ 1)) (fun j => w j) ≤ M)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (t : ℝ) :
    Finset.sum S (fun j => w j * (4 / (4 + (a * (t - γ j)) ^ 2))) ≤ 32 * M / a := by
  classical
  let b (j : ι) := ⌊|γ j - t|⌋₊
  let K := S.sup b + 1
  let f (k : ℕ) : ℝ := 1 / (1 + a * k)
  have dec (k : ℕ) : 0 ≤ f k - f (k + 1) := by
    apply sub_nonneg.mpr
    dsimp [f]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have telesc (n : ℕ) : Finset.sum (Finset.range n) (fun k => f k - f (k + 1)) = f 0 - f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have inside {j : ι} {k : ℕ} (hj : b j = k) :
      (k : ℝ) ≤ |γ j - t| ∧ |γ j - t| < k + 1 := by
    subst k
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have layer (k : ℕ) :
      Finset.sum (S.filter (fun j => b j = k)) (fun j => w j) ≤ 2 * M := by
    let L := S.filter (fun j => |γ j - (t - k)| ≤ 1)
    let R := S.filter (fun j => |γ j - (t + k)| ≤ 1)
    have sub : S.filter (fun j => b j = k) ⊆ L ∪ R := by
      intro j hj
      obtain ⟨hj, hb⟩ := Finset.mem_filter.mp hj
      obtain ⟨lo, hi⟩ := inside hb
      by_cases dir : 0 ≤ γ j - t
      · rw [abs_of_nonneg dir] at lo hi
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hj, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      · rw [abs_of_neg (lt_of_not_ge dir)] at lo hi
        exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hj, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    have un (j) (hj : j ∈ L ∪ R) : j ∈ S := by
      rcases Finset.mem_union.mp hj with h | h <;> exact (Finset.mem_filter.mp h).1
    calc
      _ ≤ Finset.sum (L ∪ R) (fun j => w j) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => hw _ (un j hj))
      _ ≤ Finset.sum L (fun j => w j) + Finset.sum R (fun j => w j) := by
        have h0 : 0 ≤ Finset.sum (L ∩ R) (fun j => w j) :=
          Finset.sum_nonneg (fun j hj => hw _ (Finset.mem_filter.mp ((Finset.mem_inter.mp hj).1)).1)
        have he : Finset.sum (L ∪ R) (fun j => w j) + Finset.sum (L ∩ R) (fun j => w j) =
            Finset.sum L (fun j => w j) + Finset.sum R (fun j => w j) := Finset.sum_union_inter
        linarith only [he, h0]
      _ ≤ 2 * M := by linarith only [localMass (t - k), localMass (t + k)]
  have point {j : ι} {k : ℕ} (hb : b j = k) :
      4 / (4 + (a * (t - γ j)) ^ 2) ≤ 16 / a * (f k - f (k + 1)) := by
    obtain ⟨lo, _⟩ := inside hb
    let v := a * |γ j - t|
    have hv : 0 ≤ v := mul_nonneg ha.le (abs_nonneg _)
    have hsq : (a * (t - γ j)) ^ 2 = v ^ 2 := by
      dsimp [v]; rw [mul_pow, mul_pow, sq_abs]; ring
    have u : a * k ≤ v := mul_le_mul_of_nonneg_left lo ha.le
    have ku : 0 ≤ a * k := by positivity
    have h₁ : 0 < 1 + a * k := by positivity
    have h₂ : 0 < 1 + a * ((k : ℝ) + 1) := by positivity
    have hprod : (1 + a * k) * (1 + a * ((k : ℝ) + 1)) ≤ (1 + v) * (2 + v) := by
      apply mul_le_mul (by linarith) (by nlinarith only [u, ha1]) h₂.le (by linarith)
    rw [hsq]
    have eq : 16 / a * (f k - f (k + 1)) = 16 / ((1 + a * k) * (1 + a * ((k : ℝ) + 1))) := by
      dsimp [f]
      push_cast
      field_simp [ha.ne', h₁.ne', h₂.ne']
      ring
    rw [eq, div_le_div_iff₀ (by positivity) (mul_pos h₁ h₂)]
    nlinarith only [hprod, sq_nonneg (v - 1)]
  have hm : ∀ j ∈ S, b j ∈ Finset.range K :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ Finset.sum (Finset.range K) (fun k => (2 * M) * (16 / a * (f k - f (k + 1)))) := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ Finset.sum (S.filter (fun j => b j = k))
              (fun j => w j * (16 / a * (f k - f (k + 1)))) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (point (Finset.mem_filter.mp hj).2)
            (hw _ (Finset.mem_filter.mp hj).1)
        _ = (Finset.sum (S.filter (fun j => b j = k)) (fun j => w j)) *
              (16 / a * (f k - f (k + 1))) := (Finset.sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (layer k) (mul_nonneg (by positivity) (dec k))
    _ = (2 * M * (16 / a)) * (f 0 - f K) := by
      simp_rw [← mul_assoc]; rw [← Finset.mul_sum, telesc]
    _ ≤ 32 * M / a := by
      have hp : 0 ≤ f K := by dsimp [f]; positivity
      have hle : f 0 - f K ≤ 1 := by simpa [f] using hp
      calc _ ≤ (2 * M * (16 / a)) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
           _ = _ := by ring

/-- In the half plane re < 1 the signed order is the analytic order. -/
theorem I_dirichletOrder_eq_natOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) :
    GoldbachR581.dirichletOrder χ z =
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℤ) := by
  have ha : AnalyticAt ℂ (DirichletCharacter.LFunction χ) z :=
    GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he
      norm_num [he] at hz))
  have hm := GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt (DirichletCharacter.LFunction χ) z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

/-- Away from the zeros (and from the possible pole) the analytic order vanishes. -/
theorem I_order_eq_zero_of_ne_zero {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) {z : ℂ}
    (hz : z ≠ 1) (h : DirichletCharacter.LFunction ψ z ≠ 0) :
    analyticOrderNatAt (DirichletCharacter.LFunction ψ) z = 0 := by
  have ha : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) z :=
    GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl hz)
  have horder := (ha.analyticOrderAt_eq_zero).2 h
  simp [analyticOrderNatAt, horder]

/-- Total multiplicity of critical-line points up to height T. -/
theorem I_total_order_le {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (hψ : ψ.IsPrimitive)
    (T : ℝ) (hT : 2 ≤ T) (Z : Finset ℂ) (hZ : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im| ≤ T) :
    Finset.sum Z (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) ≤
      (T / Real.pi) * Real.log ((Q : ℝ) * T) + 0.35 * Real.log ((Q : ℝ) * T) + 6.5 := by
  classical
  obtain ⟨Z0, hZ0, hcount⟩ := Conjectures.Goldbach.GmDirichletZeroCount Q ψ hψ T hT
  have hQ : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQT : 0 < (Q : ℝ) * T := by nlinarith
  have hsub : Z.filter (fun z => analyticOrderNatAt (DirichletCharacter.LFunction ψ) z ≠ 0) ⊆
      Z0 := by
    intro z hz
    obtain ⟨hzZ, hne⟩ := Finset.mem_filter.mp hz
    obtain ⟨hre, him⟩ := hZ z hzZ
    rw [hZ0]
    refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, him, ?_⟩
    by_contra hL
    refine hne (I_order_eq_zero_of_ne_zero ψ ?_ hL)
    intro h
    rw [h] at hre
    norm_num at hre
  have h1 : Finset.sum Z (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) ≤
      Finset.sum Z0 (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) := by
    rw [← Finset.sum_filter_of_ne (s := Z)
      (p := fun z => analyticOrderNatAt (DirichletCharacter.LFunction ψ) z ≠ 0)
      (fun z _ hz h => hz (by rw [h]; simp))]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  have h2 := (abs_le.mp hcount).2
  rw [Nat.cast_sum] at h2
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3 : Real.log ((Q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤ Real.log ((Q : ℝ) * T) := by
    apply Real.log_le_log (by positivity)
    apply div_le_self hQT.le
    have := Real.pi_gt_three
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have h4 : (T / Real.pi) * Real.log ((Q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
      (T / Real.pi) * Real.log ((Q : ℝ) * T) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-- Every unit window of critical-line points carries logarithmic multiplicity. -/
theorem I_window_order_le {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (hψ : ψ.IsPrimitive)
    (T : ℝ) (hT : 2 ≤ T) (Z : Finset ℂ) (hZ : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im| ≤ T) (c : ℝ) :
    Finset.sum (Z.filter (fun z => |z.im - c| ≤ 1))
      (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) ≤
      (82 / 10) * (Real.log ((Q : ℝ) * T) + 6) := by
  classical
  have hQ : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQT : 0 < (Q : ℝ) * T := by nlinarith
  have hQT1 : 1 ≤ (Q : ℝ) * T := by nlinarith
  have hL : 0 ≤ Real.log ((Q : ℝ) * T) := Real.log_nonneg hQT1
  by_cases hc : |c| < 3
  · -- low window: compare with the count up to height four
    have hZ4 : ∀ z ∈ Z.filter (fun z => |z.im - c| ≤ 1), z.re = 1 / 2 ∧ |z.im| ≤ 4 := by
      intro z hz
      obtain ⟨hzZ, hzc⟩ := Finset.mem_filter.mp hz
      refine ⟨(hZ z hzZ).1, ?_⟩
      have h := abs_add_le (z.im - c) c
      rw [sub_add_cancel] at h
      linarith
    have h1 := I_total_order_le ψ hψ 4 (by norm_num) _ hZ4
    have hlog4 : Real.log ((Q : ℝ) * 4) ≤ Real.log ((Q : ℝ) * T) + 1 := by
      have h2 : Real.log ((Q : ℝ) * 4) ≤ Real.log ((Q : ℝ) * T * 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_mul hQT.ne' (by norm_num)] at h2
      have := Real.log_two_lt_d9
      linarith
    have hlog4' : 0 ≤ Real.log ((Q : ℝ) * 4) := Real.log_nonneg (by linarith)
    have hpi : (4 : ℝ) / Real.pi ≤ 4 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
    have h5 : (4 / Real.pi) * Real.log ((Q : ℝ) * 4) ≤ (4 / 3) * Real.log ((Q : ℝ) * 4) :=
      mul_le_mul_of_nonneg_right hpi hlog4'
    linarith
  · have hc3 : 3 ≤ |c| := not_lt.mp hc
    by_cases hcT : |c| ≤ T + 1
    · -- two half-width windows centred at c - 1/2 and c + 1/2
      have hwin : ∀ t : ℝ, 5 / 2 ≤ |t| → |t| ≤ T + 3 / 2 →
          Finset.sum (Z.filter (fun z => |z.im - t| ≤ 1 / 2))
            (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) ≤
            (41 / 10) * (Real.log ((Q : ℝ) * T) + 6) := by
        intro t ht1 ht2
        have h1 := GoldbachZeroCount.primitive_window_order_le ψ hψ t ht1
          (Z.filter (fun z => |z.im - t| ≤ 1 / 2))
          (fun z hz => ⟨(hZ z (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩)
        refine h1.trans ?_
        have h2 : 96 * (Q : ℝ) * (|t| + 3) ≤ 312 * ((Q : ℝ) * T) := by
          have h3 : |t| + 3 ≤ (13 / 4) * T := by linarith
          have h4 : (Q : ℝ) * (|t| + 3) ≤ (Q : ℝ) * ((13 / 4) * T) :=
            mul_le_mul_of_nonneg_left h3 (by linarith)
          linarith
        have h5 : Real.log (96 * (Q : ℝ) * (|t| + 3)) ≤ Real.log (312 * ((Q : ℝ) * T)) :=
          Real.log_le_log (by positivity) h2
        rw [Real.log_mul (by norm_num) hQT.ne'] at h5
        have h6 : Real.log 312 ≤ 6 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have h7 : Real.exp 6 = Real.exp 1 ^ 6 := by
            rw [← Real.exp_nat_mul]
            norm_num
          rw [h7]
          have h8 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
            have := Real.exp_one_gt_d9
            linarith
          have h9 : (27 / 10 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h8 6
          have h10 : (312 : ℝ) ≤ (27 / 10 : ℝ) ^ 6 := by norm_num
          linarith
        linarith
      have hsub : Z.filter (fun z => |z.im - c| ≤ 1) ⊆
          Z.filter (fun z => |z.im - (c - 1 / 2)| ≤ 1 / 2) ∪
            Z.filter (fun z => |z.im - (c + 1 / 2)| ≤ 1 / 2) := by
        intro z hz
        obtain ⟨hzZ, hzc⟩ := Finset.mem_filter.mp hz
        obtain ⟨hlo, hhi⟩ := abs_le.mp hzc
        by_cases hs : z.im ≤ c
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      have htri1 : |c| ≤ |c - 1 / 2| + 1 / 2 := by
        have h := abs_add_le (c - 1 / 2) (1 / 2)
        rw [sub_add_cancel, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
        exact h
      have htri2 : |c - 1 / 2| ≤ |c| + 1 / 2 := by
        have h := abs_sub c (1 / 2)
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
        exact h
      have htri3 : |c| ≤ |c + 1 / 2| + 1 / 2 := by
        have h := abs_sub (c + 1 / 2) (1 / 2)
        rw [add_sub_cancel_right, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
        exact h
      have htri4 : |c + 1 / 2| ≤ |c| + 1 / 2 := by
        have h := abs_add_le c (1 / 2)
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
        exact h
      have hA := hwin (c - 1 / 2) (by linarith) (by linarith)
      have hB := hwin (c + 1 / 2) (by linarith) (by linarith)
      calc Finset.sum (Z.filter (fun z => |z.im - c| ≤ 1))
            (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ))
          ≤ Finset.sum (Z.filter (fun z => |z.im - (c - 1 / 2)| ≤ 1 / 2) ∪
              Z.filter (fun z => |z.im - (c + 1 / 2)| ≤ 1 / 2))
              (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ Finset.sum (Z.filter (fun z => |z.im - (c - 1 / 2)| ≤ 1 / 2))
              (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) +
            Finset.sum (Z.filter (fun z => |z.im - (c + 1 / 2)| ≤ 1 / 2))
              (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) := by
            have he := Finset.sum_union_inter
              (s₁ := Z.filter (fun z => |z.im - (c - 1 / 2)| ≤ 1 / 2))
              (s₂ := Z.filter (fun z => |z.im - (c + 1 / 2)| ≤ 1 / 2))
              (f := fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ))
            have h0 : 0 ≤ Finset.sum (Z.filter (fun z => |z.im - (c - 1 / 2)| ≤ 1 / 2) ∩
                Z.filter (fun z => |z.im - (c + 1 / 2)| ≤ 1 / 2))
                (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) :=
              Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
            linarith
        _ ≤ (82 / 10) * (Real.log ((Q : ℝ) * T) + 6) := by linarith
    · -- the window does not meet the ordinates at all
      have hempty : Z.filter (fun z => |z.im - c| ≤ 1) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro z hzZ hzc
        apply hcT
        have h := abs_sub_abs_le_abs_sub c z.im
        rw [abs_sub_comm c z.im] at h
        linarith [(hZ z hzZ).2]
      rw [hempty, Finset.sum_empty]
      linarith

/-- Unit-window packing of the zeros of a primitive L-function on the critical line. -/
theorem zero_pair_sum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q) (T : ℝ) (Z : Finset ℂ),
      ψ.IsPrimitive → 2 ≤ T → (∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im| ≤ T) →
      Finset.sum Z (fun z => Finset.sum Z (fun z' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z' : ℝ) *
            (4 / (4 + (z.im - z'.im) ^ 2)))) ≤
        C * T * (Real.log ((Q : ℝ) * T) + 1) ^ 2 := by
  refine ⟨6400, by norm_num, ?_⟩
  intro Q _ ψ T Z hψ hT hZ
  have hQ : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQT1 : 1 ≤ (Q : ℝ) * T := by nlinarith
  have hL : 0 ≤ Real.log ((Q : ℝ) * T) := Real.log_nonneg hQT1
  have hM : ∀ c : ℝ, Finset.sum (Z.filter (fun z => |z.im - c| ≤ 1))
      (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) ≤
      (82 / 10) * (Real.log ((Q : ℝ) * T) + 6) :=
    fun c => I_window_order_le ψ hψ T hT Z hZ c
  have hinner : ∀ z ∈ Z, Finset.sum Z (fun z' =>
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z' : ℝ) *
        (4 / (4 + (z.im - z'.im) ^ 2))) ≤ 32 * ((82 / 10) * (Real.log ((Q : ℝ) * T) + 6)) := by
    intro z _
    have h := I_poisson_packing Z (fun z : ℂ => z.im)
      (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
      (by positivity : (0 : ℝ) ≤ (82 / 10) * (Real.log ((Q : ℝ) * T) + 6)) hM
      one_pos le_rfl z.im
    simpa only [one_mul, div_one] using h
  have htot := I_total_order_le ψ hψ T hT Z hZ
  have hsum0 : 0 ≤ Finset.sum Z
      (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hstep : Finset.sum Z (fun z => Finset.sum Z (fun z' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z' : ℝ) *
            (4 / (4 + (z.im - z'.im) ^ 2)))) ≤
      Finset.sum Z (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) *
        (32 * ((82 / 10) * (Real.log ((Q : ℝ) * T) + 6))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z hz
    have h := mul_le_mul_of_nonneg_left (hinner z hz)
      (Nat.cast_nonneg (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z) :
        (0 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ))
    rw [Finset.mul_sum] at h
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro z' _
    ring
  have hpi : T / Real.pi ≤ T / 3 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) Real.pi_gt_three.le
  have hA : Finset.sum Z (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) ≤
      (13 / 4) * T * (Real.log ((Q : ℝ) * T) + 1) := by
    have h1 : (T / Real.pi) * Real.log ((Q : ℝ) * T) ≤ (T / 3) * Real.log ((Q : ℝ) * T) :=
      mul_le_mul_of_nonneg_right hpi hL
    have h2 : 0 ≤ (T - 2) * Real.log ((Q : ℝ) * T) := mul_nonneg (by linarith) hL
    nlinarith
  have hB : 32 * ((82 / 10) * (Real.log ((Q : ℝ) * T) + 6)) ≤
      1575 * (Real.log ((Q : ℝ) * T) + 1) := by linarith
  have hB0 : 0 ≤ 32 * ((82 / 10) * (Real.log ((Q : ℝ) * T) + 6)) := by positivity
  have hA0 : 0 ≤ (13 / 4) * T * (Real.log ((Q : ℝ) * T) + 1) := by positivity
  calc Finset.sum Z (fun z => Finset.sum Z (fun z' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z' : ℝ) *
            (4 / (4 + (z.im - z'.im) ^ 2))))
      ≤ Finset.sum Z (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) *
        (32 * ((82 / 10) * (Real.log ((Q : ℝ) * T) + 6))) := hstep
    _ ≤ ((13 / 4) * T * (Real.log ((Q : ℝ) * T) + 1)) *
          (1575 * (Real.log ((Q : ℝ) * T) + 1)) := mul_le_mul hA hB hB0 hA0
    _ ≤ 6400 * T * (Real.log ((Q : ℝ) * T) + 1) ^ 2 := by
        have h3 : 0 ≤ T * (Real.log ((Q : ℝ) * T) + 1) ^ 2 := by positivity
        nlinarith

theorem zeroLow_L2_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q) (T Δ : ℝ),
      ψ.IsPrimitive →
      (∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2) →
      1 ≤ N → 2 ≤ T → 0 ≤ Δ →
      IntervalIntegrable (fun β : ℝ => ‖zeroLow ψ W N T β‖ ^ 2) MeasureTheory.volume (-Δ) Δ ∧
      intervalIntegral (fun β : ℝ => ‖zeroLow ψ W N T β‖ ^ 2) (-Δ) Δ MeasureTheory.volume ≤
        C * T * (Real.log ((Q : ℝ) * T) + 1) ^ 2 := by
  classical
  obtain ⟨CH, hCH, hH⟩ := low_sum_L2_kernel_bound W hW hsupp
  obtain ⟨CP, hCP, hP⟩ := zero_pair_sum_bound
  refine ⟨CH * CP, mul_nonneg hCH hCP, ?_⟩
  intro N Q _ ψ T Δ hψ hRH hN hT hΔ
  obtain ⟨Z, hZ⟩ := GoldbachZeroCount.exists_nontrivial_character_zero_finset ψ T
  have hZline : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im| ≤ T := by
    intro z hz
    obtain ⟨h0, h1, him, hLz⟩ := (hZ z).mp hz
    exact ⟨hRH z h0 h1 hLz, him⟩
  have hzeq : ∀ z ∈ Z, (1 / 2 : ℂ) + (z.im : ℂ) * Complex.I = z := by
    intro z hz
    apply Complex.ext
    · simp [(hZline z hz).1]
    · simp
  have hinj : ∀ x ∈ Z, ∀ y ∈ Z, x.im = y.im → x = y := by
    intro x hx y hy hxy
    rw [← hzeq x hx, ← hzeq y hy, hxy]
  have hm : ∀ z ∈ Z,
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ)
        ((1 / 2 : ℂ) + (z.im : ℂ) * Complex.I) : ℝ) =
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) := by
    intro z hz
    rw [hzeq z hz]
  have hsum : ∀ β : ℝ, zeroLow ψ W N T β =
      Finset.sum (Z.image Complex.im) (fun γ =>
        (((analyticOrderNatAt (DirichletCharacter.LFunction ψ)
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℝ)) : ℂ) *
          LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) := by
    intro β
    unfold zeroLow
    rw [tsum_eq_sum (s := Z), Finset.sum_image hinj]
    · apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨h0, h1, him, hLz⟩ := (hZ z).mp hz
      have h2 : z.re ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
      rw [ite_eq_left him, hm z hz, hzeq z hz]
      unfold GoldbachR581.dirichletCriticalZeroTerm
      rw [ite_eq_left h2, I_dirichletOrder_eq_natOrder ψ h1]
      push_cast
      rfl
    · intro z hz
      by_cases h1 : |z.im| ≤ T
      · rw [ite_eq_left h1]
        unfold GoldbachR581.dirichletCriticalZeroTerm
        by_cases h2 : z.re ∈ Set.Ioo (0 : ℝ) 1
        · have hLz : DirichletCharacter.LFunction ψ z ≠ 0 :=
            fun h => hz ((hZ z).mpr ⟨h2.1, h2.2, h1, h⟩)
          have hz1 : z ≠ 1 := by
            intro h
            have := h2.2
            rw [h] at this
            norm_num at this
          rw [ite_eq_left h2, I_dirichletOrder_eq_natOrder ψ h2.2,
            I_order_eq_zero_of_ne_zero ψ hz1 hLz]
          simp
        · rw [ite_eq_right h2]
      · rw [ite_eq_right h1]
  have hfun : (fun β : ℝ => ‖zeroLow ψ W N T β‖ ^ 2) =
      (fun β : ℝ => ‖Finset.sum (Z.image Complex.im) (fun γ =>
        (((analyticOrderNatAt (DirichletCharacter.LFunction ψ)
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℝ)) : ℂ) *
          LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ ^ 2) := by
    funext β
    rw [hsum β]
  obtain ⟨hint, hbound⟩ := hH N (Z.image Complex.im)
    (fun γ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ)
      ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℝ)) Δ hN hΔ (fun _ _ => Nat.cast_nonneg _)
  rw [hfun]
  refine ⟨hint, hbound.trans ?_⟩
  have hpair : Finset.sum (Z.image Complex.im) (fun γ =>
      Finset.sum (Z.image Complex.im) (fun γ' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ)
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℝ) *
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ)
          ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) : ℝ) * (4 / (4 + (γ - γ') ^ 2)))) =
      Finset.sum Z (fun z => Finset.sum Z (fun z' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z' : ℝ) *
            (4 / (4 + (z.im - z'.im) ^ 2)))) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z' hz'
    rw [hm z hz, hm z' hz']
  rw [hpair]
  calc CH * Finset.sum Z (fun z => Finset.sum Z (fun z' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z' : ℝ) *
            (4 / (4 + (z.im - z'.im) ^ 2))))
      ≤ CH * (CP * T * (Real.log ((Q : ℝ) * T) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (hP Q ψ T Z hψ hT hZline) hCH
    _ = CH * CP * T * (Real.log ((Q : ℝ) * T) + 1) ^ 2 := by ring

/-! ### Continuity (used for integrability in the final step) -/

theorem continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

theorem continuous_primeSum_shift (W : ℝ → ℝ) (N : ℕ) (c : ℝ) :
    Continuous (fun β : ℝ => primeSum W N (c + β)) := by
  unfold primeSum
  refine continuous_finsetSum _ (fun n _ => ?_)
  exact continuous_const.mul (continuous_ee.comp (by fun_prop))

theorem continuous_smoothSum (W : ℝ → ℝ) (N : ℕ) : Continuous (smoothSum W N) := by
  unfold smoothSum
  refine continuous_finsetSum _ (fun n _ => ?_)
  exact continuous_const.mul (continuous_ee.comp (by fun_prop))

theorem continuous_charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℝ → ℝ) (N : ℕ) :
    Continuous (charSum χ W N) := by
  unfold charSum
  refine Continuous.sub (continuous_finsetSum _ (fun n _ => ?_)) ?_
  · exact continuous_const.mul (continuous_const.mul (continuous_ee.comp (by fun_prop)))
  · split_ifs
    · exact continuous_smoothSum W N
    · exact continuous_const

/-! ### Group J: assembly for one character -/

/-- The low-zero sum of the primitive character inducing chi. -/
noncomputable def zeroLowPrim {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (W : ℝ → ℝ)
    (N : ℕ) (T β : ℝ) : ℂ :=
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  zeroLow χ.primitiveCharacter W N T β

/-- Elementary size bookkeeping on the arc: T0 = 8 pi N Delta is at least 2, and the analytic
conductor cond * T0 is between 1 and N ^ 2. -/
theorem arc_scale_bounds {N q c : ℕ} {Δ : ℝ} (hN : 16 ≤ N) (hc1 : 1 ≤ c) (hcq : c ≤ q)
    (hΔlo : 1 / (N : ℝ) ≤ Δ) (hΔhi : Δ ≤ 1 / (2 * (q : ℝ))) :
    24 ≤ 8 * Real.pi * (N : ℝ) * Δ ∧ 1 ≤ Real.log (N : ℝ) ∧
      0 ≤ Real.log ((c : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) ∧
      Real.log ((c : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) ≤ 2 * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := le_trans hc1 hcq
    exact_mod_cast this
  have hc1' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hcq' : (c : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcq
  have hNΔ : 1 ≤ (N : ℝ) * Δ := by
    have h := (div_le_iff₀ hNpos).mp hΔlo
    linarith
  have hqΔ : (q : ℝ) * Δ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hΔhi
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hT : 24 ≤ 8 * Real.pi * (N : ℝ) * Δ := by
    have h1 : 8 * Real.pi * 1 ≤ 8 * Real.pi * ((N : ℝ) * Δ) :=
      mul_le_mul_of_nonneg_left hNΔ (by positivity)
    nlinarith
  have hlogN : 1 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hcT1 : 1 ≤ (c : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) := by nlinarith
  have hcT2 : (c : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) ≤ (N : ℝ) * (N : ℝ) := by
    have h1 : (c : ℝ) * Δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hcq' hΔpos.le).trans hqΔ
    have h2 : 8 * Real.pi * (N : ℝ) * ((c : ℝ) * Δ) ≤ 8 * Real.pi * (N : ℝ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 4 * Real.pi * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    nlinarith
  refine ⟨hT, hlogN, Real.log_nonneg hcT1, ?_⟩
  have h := Real.log_le_log (by linarith) hcT2
  rw [Real.log_mul hNpos.ne' hNpos.ne'] at h
  linarith

/-- Pointwise: everything except the low zeros is of size sqrt N * log N on the arc. -/
theorem charSum_add_zeroLow_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ β : ℝ),
      16 ≤ N → q ^ 4 ≤ N → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) → |β| ≤ Δ →
      ‖charSum χ W N β + zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ ≤
        K * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hWc : Continuous W := (hW 0).continuous
  obtain ⟨C₁, hC₁, h₁⟩ := charSum_sub_primitive_bound W hWc hsupp
  obtain ⟨C₃, hC₃, h₃⟩ := main_term_bound W hW hsupp
  obtain ⟨C₄, hC₄, h₄⟩ := trivSum_bound W hWc hsupp
  obtain ⟨C₆, hC₆, h₆⟩ := zeroHigh_bound W hW hsupp
  refine ⟨C₁ + C₃ + C₄ + C₆, by positivity, ?_⟩
  intro N q _ χ Δ β hN hqN hΔlo hΔhi hβ
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcq : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level
  obtain ⟨hT, hlogN, hlog0, hlog2⟩ := arc_scale_bounds hN hc1 hcq hΔlo hΔhi
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.one_le_sqrt]
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hβhalf : |β| ≤ 1 / 2 := by
    refine hβ.trans (hΔhi.trans ?_)
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hphase : 4 * Real.pi * (N : ℝ) * |β| ≤ 8 * Real.pi * (N : ℝ) * Δ := by
    have h := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 4 * Real.pi * (N : ℝ))
    have h' : 0 ≤ 4 * Real.pi * (N : ℝ) * Δ := by positivity
    linarith
  have e1 := h₁ N q χ β hN hqN
  have ef := mangoldtExpSum_eq_explicit W hW hsupp χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive N hN β (8 * Real.pi * (N : ℝ) * Δ)
  have e3 : ‖(if χ.conductor = 1 then LC W N β 1 else 0) -
      (if χ.conductor = 1 then smoothSum W N β else 0)‖ ≤ C₃ * Real.sqrt (N : ℝ) := by
    split_ifs
    · exact h₃ N β (by omega) hβhalf
    · simp only [sub_self, norm_zero]
      positivity
  have e4 := h₄ N χ.conductor χ.primitiveCharacter β hN
  have e6 := h₆ N χ.conductor χ.primitiveCharacter (8 * Real.pi * (N : ℝ) * Δ) β
    χ.primitiveCharacter_isPrimitive (hGRH χ.conductor χ.primitiveCharacter) (by omega)
    (by linarith) hphase
  have hid : charSum χ W N β + zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β =
      (charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0))) +
      ((if χ.conductor = 1 then LC W N β 1 else 0) -
        (if χ.conductor = 1 then smoothSum W N β else 0)) -
      trivSum χ.primitiveCharacter W N β -
      zeroHigh χ.primitiveCharacter W N (8 * Real.pi * (N : ℝ) * Δ) β := by
    rw [ef]
    unfold zeroLowPrim
    ring
  rw [hid]
  have hnorm := (norm_sub_le
    ((charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0))) +
      ((if χ.conductor = 1 then LC W N β 1 else 0) -
        (if χ.conductor = 1 then smoothSum W N β else 0)) -
      trivSum χ.primitiveCharacter W N β)
    (zeroHigh χ.primitiveCharacter W N (8 * Real.pi * (N : ℝ) * Δ) β))
  have hnorm2 := (norm_sub_le
    ((charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0))) +
      ((if χ.conductor = 1 then LC W N β 1 else 0) -
        (if χ.conductor = 1 then smoothSum W N β else 0)))
    (trivSum χ.primitiveCharacter W N β))
  have hnorm3 := (norm_add_le
    (charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0)))
    ((if χ.conductor = 1 then LC W N β 1 else 0) -
        (if χ.conductor = 1 then smoothSum W N β else 0)))
  -- the high zeros are at most C6 * sqrt N * log N
  have hTpos : 0 < 8 * Real.pi * (N : ℝ) * Δ := by linarith
  have hT2 : 8 ≤ (8 * Real.pi * (N : ℝ) * Δ) ^ 2 := by nlinarith
  have e6' : C₆ * Real.sqrt (N : ℝ) *
      (Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 6) /
        (8 * Real.pi * (N : ℝ) * Δ) ^ 2 ≤ C₆ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hA : 0 ≤ C₆ * Real.sqrt (N : ℝ) := by positivity
    have h1 : Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 6 ≤
        Real.log (N : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) ^ 2 := by nlinarith
    calc C₆ * Real.sqrt (N : ℝ) *
          (Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 6)
        ≤ C₆ * Real.sqrt (N : ℝ) *
          (Real.log (N : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hA
      _ = C₆ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) ^ 2 := by
          ring
  have b3 : C₃ * Real.sqrt (N : ℝ) ≤ C₃ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
    le_mul_of_one_le_right (by positivity) hlogN
  have b4 : C₄ ≤ C₄ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have h1 : C₄ ≤ C₄ * Real.sqrt (N : ℝ) := le_mul_of_one_le_right hC₄ hsqrt1
    exact h1.trans (le_mul_of_one_le_right (by positivity) hlogN)
  have hfinal : (C₁ + C₃ + C₄ + C₆) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) =
      C₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + C₃ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
        C₄ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
          C₆ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
  rw [hfinal]
  linarith

/-- Mean square of the low-zero sum of the inducing primitive character over the arc. -/
theorem zeroLowPrim_L2_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ : ℝ),
      16 ≤ N → q ^ 4 ≤ N → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      IntervalIntegrable (fun β : ℝ => ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ ^ 2)
        MeasureTheory.volume (-Δ) Δ ∧
      intervalIntegral (fun β : ℝ => ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ ^ 2)
        (-Δ) Δ MeasureTheory.volume ≤ K * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := zeroLow_L2_bound W hW hsupp
  refine ⟨72 * Real.pi * C, by positivity, ?_⟩
  intro N q _ χ Δ hN _hqN hΔlo hΔhi
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcq : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level
  obtain ⟨hT, hlogN, hlog0, hlog2⟩ := arc_scale_bounds hN hc1 hcq hΔlo hΔhi
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  obtain ⟨hint, hI⟩ := h N χ.conductor χ.primitiveCharacter (8 * Real.pi * (N : ℝ) * Δ) Δ
    χ.primitiveCharacter_isPrimitive (hGRH χ.conductor χ.primitiveCharacter) (by omega)
    (by linarith) hΔpos.le
  refine ⟨hint, ?_⟩
  refine le_trans hI ?_
  have hsq : (Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 1) ^ 2 ≤
      9 * (Real.log (N : ℝ)) ^ 2 := by
    have h1 : Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 1 ≤
        3 * Real.log (N : ℝ) := by linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  have hCT : 0 ≤ C * (8 * Real.pi * (N : ℝ) * Δ) := by positivity
  calc C * (8 * Real.pi * (N : ℝ) * Δ) *
        (Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 1) ^ 2
      ≤ C * (8 * Real.pi * (N : ℝ) * Δ) * (9 * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hCT
    _ = 72 * Real.pi * C * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring

theorem charSum_L2_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Δ : ℝ), N₀ ≤ N → q ^ 4 ≤ N → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      intervalIntegral (fun β : ℝ => ‖charSum χ W N β‖ ^ 2) (-Δ) Δ MeasureTheory.volume ≤
        C * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := charSum_add_zeroLow_bound hGRH W hW hsupp
  obtain ⟨K₂, hK₂, h₂⟩ := zeroLowPrim_L2_bound hGRH W hW hsupp
  refine ⟨4 * K₁ ^ 2 + 2 * K₂ + 1, by positivity, 16, le_rfl, ?_⟩
  intro N q _ χ Δ hN hqN hΔlo hΔhi
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have hle : -Δ ≤ Δ := by linarith
  obtain ⟨hint, hI⟩ := h₂ N q χ Δ hN hqN hΔlo hΔhi
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hpt : ∀ β ∈ Set.Icc (-Δ) Δ, ‖charSum χ W N β‖ ^ 2 ≤
      2 * ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ ^ 2 +
        2 * (K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ^ 2 := by
    intro β hβ
    have hb := h₁ N q χ Δ β hN hqN hΔlo hΔhi (abs_le.mpr ⟨hβ.1, hβ.2⟩)
    have htri : ‖charSum χ W N β‖ ≤
        ‖charSum χ W N β + zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ +
          ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ := by
      have h := norm_sub_le (charSum χ W N β + zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β)
        (zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β)
      simpa using h
    have hle' : ‖charSum χ W N β‖ ≤ K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
        ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ := by linarith
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hle' 2
    nlinarith [sq_nonneg (K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) -
      ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖)]
  have hcont : Continuous (fun β : ℝ => ‖charSum χ W N β‖ ^ 2) :=
    ((continuous_charSum χ W N).norm).pow 2
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
    (hcont.intervalIntegrable _ _)
    ((hint.const_mul 2).add (intervalIntegrable_const (μ := MeasureTheory.volume)
      (c := 2 * (K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ^ 2))) hpt
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add (hint.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  have hR : (K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ^ 2 =
      K₁ ^ 2 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, hsq]
  rw [hR]
  have hpos : 0 ≤ Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
  simp only [smul_eq_mul]
  nlinarith [hI, hpos]

end GoldbachGallagherArc

theorem Conjectures.Goldbach.SingleNGallagherMajorArcGrh : ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ W : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) → Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (N q : ℕ) (Δ : ℝ), N₀ ≤ N → 1 ≤ q → q ^ 4 ≤ N → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) → let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I); let P : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 N) (fun n => ((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) * e ((n : ℝ) * α)); let M_arc : ℝ → ℂ := fun β => ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * Finset.sum (Finset.Icc 1 N) (fun n => (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)); intervalIntegral (fun β : ℝ => Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a => ‖P ((a : ℝ) / (q : ℝ) + β) - M_arc β‖ ^ 2)) (-Δ) Δ MeasureTheory.volume ≤ C * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  intro hGRH W hW _hW0 hsupp
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ :=
    GoldbachGallagherArc.charSum_L2_bound hGRH W hW hsupp
  refine ⟨C, hC, N₀, hN₀, ?_⟩
  intro N q Δ hN hq hqN hΔlo hΔhi e P M_arc
  have : NeZero q := ⟨by omega⟩
  have hN16 : 16 ≤ N := le_trans hN₀ hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have hle : -Δ ≤ Δ := by linarith
  have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  -- rewrite the integrand through the named sums
  have hint : ∀ β : ℝ,
      Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
        (fun a => ‖P ((a : ℝ) / (q : ℝ) + β) - M_arc β‖ ^ 2) =
      Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
        (fun a => ‖GoldbachGallagherArc.primeSum W N ((a : ℝ) / (q : ℝ) + β) -
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            GoldbachGallagherArc.smoothSum W N β‖ ^ 2) := fun β => rfl
  simp only [hint]
  -- integrability
  have hcontL : Continuous (fun β : ℝ =>
      Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
        (fun a => ‖GoldbachGallagherArc.primeSum W N ((a : ℝ) / (q : ℝ) + β) -
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            GoldbachGallagherArc.smoothSum W N β‖ ^ 2)) := by
    refine continuous_finsetSum _ (fun a _ => ?_)
    exact (((GoldbachGallagherArc.continuous_primeSum_shift W N _).sub
      (continuous_const.mul (GoldbachGallagherArc.continuous_smoothSum W N))).norm).pow 2
  have hcontχ : ∀ χ : DirichletCharacter ℂ q,
      Continuous (fun β : ℝ => ‖GoldbachGallagherArc.charSum χ W N β‖ ^ 2) := fun χ =>
    ((GoldbachGallagherArc.continuous_charSum χ W N).norm).pow 2
  have hcontR : Continuous (fun β : ℝ => (q : ℝ) / (Nat.totient q : ℝ) *
      ∑ χ : DirichletCharacter ℂ q, ‖GoldbachGallagherArc.charSum χ W N β‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ (fun χ _ => hcontχ χ))
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
    (hcontL.intervalIntegrable _ _) (hcontR.intervalIntegrable _ _)
    (fun β _ => GoldbachGallagherArc.coprime_sum_le_character_sum W hsupp N q hqN β)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun χ _ => (hcontχ χ).intervalIntegrable _ _)]
  have hsum : (∑ χ : DirichletCharacter ℂ q,
      intervalIntegral (fun β : ℝ => ‖GoldbachGallagherArc.charSum χ W N β‖ ^ 2) (-Δ) Δ
        MeasureTheory.volume) ≤
      ∑ _χ : DirichletCharacter ℂ q, C * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
    Finset.sum_le_sum (fun χ _ => hbound N q χ Δ hN hqN hΔlo hΔhi)
  have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = (Nat.totient q : ℝ) := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  calc (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ χ : DirichletCharacter ℂ q,
          intervalIntegral (fun β : ℝ => ‖GoldbachGallagherArc.charSum χ W N β‖ ^ 2) (-Δ) Δ
            MeasureTheory.volume
      ≤ (q : ℝ) / (Nat.totient q : ℝ) *
          ((Nat.totient q : ℝ) * (C * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        field_simp
