import Mathlib
import Conjectures.JoshiAbc.RedBRamifiedRowMinors

open scoped BigOperators

noncomputable section

namespace Conjectures.JoshiAbc.RedBUnramifiedFourierLoss_aux

open Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux
  Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors_aux

/-! ## Section 1: Sparse polynomials over characteristic ℓ -/

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (g : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Polynomial.coeff_add, ih, Finset.sum_insert has]

private lemma dvd_derivative_of_pow_succ_dvd {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    {a : 𝕜} {h : Polynomial 𝕜} (hdvd : (Polynomial.X - Polynomial.C a) ^ (n + 1) ∣ h) :
    (Polynomial.X - Polynomial.C a) ^ n ∣ Polynomial.derivative h := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, pow_succ]
  refine ⟨((n + 1 : ℕ) : Polynomial 𝕜) * q + (Polynomial.X - Polynomial.C a) * Polynomial.derivative q, ?_⟩
  simp only [Nat.add_sub_cancel, map_natCast]
  ring

private lemma not_dvd_pow_sub_one_of_card_support {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ}
    (_hℓ : ℓ.Prime) [CharP 𝕜 ℓ] :
    ∀ n : ℕ, ∀ f : Polynomial 𝕜, f ≠ 0 → f.support.card ≤ n →
      (∀ d ∈ f.support, d < ℓ) → ¬ ((Polynomial.X - 1 : Polynomial 𝕜) ^ n ∣ f) := by
  intro n
  induction n with
  | zero =>
    intro f hf hcard _ _
    have hpos : 0 < f.support.card := Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hf)
    omega
  | succ n ih =>
    intro f hf hcard hlt hdvd
    have hne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
    set d₀ : ℕ := f.support.min' hne
    have hd₀_mem : d₀ ∈ f.support := Finset.min'_mem f.support hne
    have hd₀_le : ∀ d ∈ f.support, d₀ ≤ d := fun d hd => Finset.min'_le f.support d hd
    let h : Polynomial 𝕜 := ∑ d ∈ f.support, Polynomial.monomial (d - d₀) (f.coeff d)
    have hXmul : Polynomial.X ^ d₀ * h = f := by
      rw [Finset.mul_sum]
      conv_rhs => rw [f.as_sum_support]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.monomial_mul_monomial, one_mul,
        Nat.add_sub_of_le (hd₀_le d hd)]
    have hcop : IsCoprime ((Polynomial.X - 1 : Polynomial 𝕜) ^ (n + 1)) (Polynomial.X ^ d₀) := by
      have h1 : IsCoprime (Polynomial.X - 1 : Polynomial 𝕜) Polynomial.X :=
        ⟨-1, 1, by ring⟩
      exact h1.pow_left.pow_right
    have hdvd_h : (Polynomial.X - 1 : Polynomial 𝕜) ^ (n + 1) ∣ h := by
      rw [← hXmul] at hdvd
      exact hcop.dvd_of_dvd_mul_left hdvd
    have hcoeff : ∀ e : ℕ, h.coeff e = f.coeff (d₀ + e) := by
      intro e
      dsimp only [h]
      rw [coeff_finset_sum]
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hmem : d₀ + e ∈ f.support
      · rw [Finset.sum_eq_single (d₀ + e)]
        · simp
        · intro d hd hne'
          have hle := hd₀_le d hd
          split_ifs with heq
          · exact absurd (by omega : d = d₀ + e) hne'
          · rfl
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.notMem_support_iff.mp hmem).symm
        · intro d hd
          have hle := hd₀_le d hd
          split_ifs with heq
          · exfalso
            have : d = d₀ + e := by omega
            subst this
            exact hmem hd
          · rfl
    have hderiv_dvd : (Polynomial.X - 1 : Polynomial 𝕜) ^ n ∣ Polynomial.derivative h := by
      have hdvd' : (Polynomial.X - Polynomial.C (1 : 𝕜)) ^ (n + 1) ∣ h := by
        simpa using hdvd_h
      simpa using dvd_derivative_of_pow_succ_dvd hdvd'
    by_cases hsing : ∀ d ∈ f.support, d = d₀
    · have hh_eq : h = Polynomial.C (f.coeff d₀) := by
        ext e
        rw [hcoeff, Polynomial.coeff_C]
        split_ifs with he0
        · subst he0; simp
        · by_contra hne0
          have hmem' : d₀ + e ∈ f.support := Polynomial.mem_support_iff.mpr hne0
          have := hsing (d₀ + e) hmem'
          omega
      have heval : h.eval 1 = 0 := by
        obtain ⟨q, hq⟩ := hdvd_h
        rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul]
      rw [hh_eq, Polynomial.eval_C] at heval
      exact (Polynomial.mem_support_iff.mp hd₀_mem) heval
    · push Not at hsing
      obtain ⟨d₁, hd₁_mem, hd₁_ne⟩ := hsing
      have hd₀_lt_d₁ : d₀ < d₁ := lt_of_le_of_ne (hd₀_le d₁ hd₁_mem) hd₁_ne.symm
      have hd₁_lt : d₁ < ℓ := hlt d₁ hd₁_mem
      have hdiff_pos : 0 < d₁ - d₀ := by omega
      have hdiff_lt : d₁ - d₀ < ℓ := by omega
      have hderiv_ne : Polynomial.derivative h ≠ 0 := by
        intro hzero
        have hce : (Polynomial.derivative h).coeff (d₁ - d₀ - 1) = 0 := by
          rw [hzero, Polynomial.coeff_zero]
        rw [Polynomial.coeff_derivative, show d₁ - d₀ - 1 + 1 = d₁ - d₀ by omega,
          hcoeff, Nat.add_sub_of_le hd₀_lt_d₁.le] at hce
        have hcast_eq : ((d₁ - d₀ - 1 : ℕ) : 𝕜) + 1 = ((d₁ - d₀ : ℕ) : 𝕜) := by
          have := congrArg (Nat.cast : ℕ → 𝕜) (Nat.sub_add_cancel hdiff_pos)
          simpa using this
        rw [hcast_eq] at hce
        have hcast_ne : ((d₁ - d₀ : ℕ) : 𝕜) ≠ 0 := by
          intro hc0
          exact (Nat.not_dvd_of_pos_of_lt hdiff_pos hdiff_lt)
            ((CharP.cast_eq_zero_iff 𝕜 ℓ (d₁ - d₀)).mp hc0)
        have hf1_ne : f.coeff d₁ ≠ 0 := Polynomial.mem_support_iff.mp hd₁_mem
        exact (mul_ne_zero hf1_ne hcast_ne) hce
      have hderiv_sub : (Polynomial.derivative h).support.image (fun e => d₀ + (e + 1)) ⊆
          f.support.erase d₀ := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have hce : (Polynomial.derivative h).coeff e ≠ 0 := Polynomial.mem_support_iff.mp he
        rw [Polynomial.coeff_derivative, hcoeff] at hce
        have hfne : f.coeff (d₀ + (e + 1)) ≠ 0 := left_ne_zero_of_mul hce
        exact Finset.mem_erase.mpr ⟨by omega, Polynomial.mem_support_iff.mpr hfne⟩
      have hderiv_card : (Polynomial.derivative h).support.card ≤ n := by
        have hinj : Function.Injective (fun e : ℕ => d₀ + (e + 1)) := fun a b hab => by
          dsimp only at hab; omega
        have h1 : (Polynomial.derivative h).support.card =
            ((Polynomial.derivative h).support.image (fun e => d₀ + (e + 1))).card :=
          (Finset.card_image_of_injective _ hinj).symm
        have h2 : ((Polynomial.derivative h).support.image (fun e => d₀ + (e + 1))).card ≤
            (f.support.erase d₀).card := Finset.card_le_card hderiv_sub
        have h3 : (f.support.erase d₀).card = f.support.card - 1 :=
          Finset.card_erase_of_mem hd₀_mem
        omega
      have hderiv_lt : ∀ e ∈ (Polynomial.derivative h).support, e < ℓ := by
        intro e he
        have hmem' : d₀ + (e + 1) ∈ f.support :=
          Finset.mem_of_mem_erase (hderiv_sub (Finset.mem_image_of_mem _ he))
        have := hlt (d₀ + (e + 1)) hmem'
        omega
      exact ih (Polynomial.derivative h) hderiv_ne hderiv_card hderiv_lt hderiv_dvd

/-! ## Section 2: Chebotarev nonvanishing via the residue field of PadicComplex ℓ -/

private def unitBall (ℓ : ℕ) [Fact ℓ.Prime] : Subring (PadicComplex ℓ) :=
  ⟨⟨⟨⟨{x : PadicComplex ℓ | ‖x‖ ≤ 1}, fun {a b} ha hb => by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg b) zero_le_one
      _ = 1 := one_mul 1⟩,
    by change ‖(1 : PadicComplex ℓ)‖ ≤ 1; simp⟩,
    fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb),
    by change ‖(0 : PadicComplex ℓ)‖ ≤ 1; simp⟩,
    fun {a} ha => by change ‖-a‖ ≤ 1; simpa using ha⟩

private def maxIdeal (ℓ : ℕ) [Fact ℓ.Prime] : Ideal (unitBall ℓ) :=
  ⟨⟨⟨{x : unitBall ℓ | ‖x.1‖ < 1},
    fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a.1 b.1).trans_lt (max_lt ha hb)⟩,
    by change ‖(0 : PadicComplex ℓ)‖ < 1; simp⟩,
    fun c {x} hx => by
      change ‖c.1 * x.1‖ < 1
      rw [norm_mul]
      calc ‖c.1‖ * ‖x.1‖ ≤ 1 * ‖x.1‖ := mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
        _ = ‖x.1‖ := one_mul _
        _ < 1 := hx⟩

private lemma mem_maxIdeal_iff (ℓ : ℕ) [Fact ℓ.Prime] (x : unitBall ℓ) :
    x ∈ maxIdeal ℓ ↔ ‖x.1‖ < 1 := Iff.rfl

private lemma maxIdeal_isMaximal (ℓ : ℕ) [Fact ℓ.Prime] : (maxIdeal ℓ).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have hlt : ‖(1 : PadicComplex ℓ)‖ < 1 := (mem_maxIdeal_iff ℓ 1).mp h1
    simp at hlt
  · intro J x _hMJ hxM hxJ
    have hx_not_lt : ¬ ‖x.1‖ < 1 := by rwa [← mem_maxIdeal_iff ℓ x]
    have hx_eq : ‖x.1‖ = 1 := le_antisymm x.2 (le_of_not_gt hx_not_lt)
    have hx0 : x.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hx_eq; norm_num at hx_eq
    have hinv_le : ‖x.1⁻¹‖ ≤ 1 := by rw [norm_inv, hx_eq, inv_one]
    let y : unitBall ℓ := ⟨x.1⁻¹, hinv_le⟩
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← hyx]
    exact J.mul_mem_left y hxJ

private lemma charP_residueField (ℓ : ℕ) (hℓ : ℓ.Prime) [Fact ℓ.Prime] :
    @CharP (unitBall ℓ ⧸ maxIdeal ℓ) _ ℓ := by
  let _ : (maxIdeal ℓ).IsMaximal := maxIdeal_isMaximal ℓ
  let _ : Field (unitBall ℓ ⧸ maxIdeal ℓ) := Ideal.Quotient.field (maxIdeal ℓ)
  have hℓ_mem : ((ℓ : ℕ) : unitBall ℓ) ∈ maxIdeal ℓ := by
    rw [mem_maxIdeal_iff]
    have hval : (((ℓ : ℕ) : unitBall ℓ) : PadicComplex ℓ) = ((ℓ : ℕ) : PadicComplex ℓ) := by
      simp
    rw [hval, norm_natCast_padicComplex ℓ ℓ hℓ]
    simp only [ite_true]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓ.one_lt)
  have hℓ_zero : ((ℓ : ℕ) : unitBall ℓ ⧸ maxIdeal ℓ) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (maxIdeal ℓ)) ℓ]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hℓ_mem
  have hrc : ringChar (unitBall ℓ ⧸ maxIdeal ℓ) = ℓ := by
    have hdvd : ringChar (unitBall ℓ ⧸ maxIdeal ℓ) ∣ ℓ :=
      (ringChar.spec (unitBall ℓ ⧸ maxIdeal ℓ) ℓ).mp hℓ_zero
    rcases CharP.char_is_prime_or_zero (unitBall ℓ ⧸ maxIdeal ℓ)
        (ringChar (unitBall ℓ ⧸ maxIdeal ℓ)) with hp | h0
    · exact (hℓ.eq_one_or_self_of_dvd _ hdvd).resolve_left hp.ne_one
    · rw [h0, zero_dvd_iff] at hdvd
      exact absurd hdvd hℓ.ne_zero
  have hchar : ∀ n : ℕ, ringChar (unitBall ℓ ⧸ maxIdeal ℓ) = n →
      @CharP (unitBall ℓ ⧸ maxIdeal ℓ) _ n := by
    rintro n rfl
    exact ringChar.charP (unitBall ℓ ⧸ maxIdeal ℓ)
  exact hchar ℓ hrc

private lemma prod_X_sub_C_dvd_of_roots {A : Type*} [CommRing A] [IsDomain A]
    {k : ℕ} (r : Fin k → A) (hr : Function.Injective r) :
    ∀ s : Finset (Fin k), ∀ f : Polynomial A,
      (∀ i ∈ s, f.eval (r i) = 0) →
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ∣ f := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f _; simp
  | @insert a s has ih =>
    intro f hsr
    have hfa : f.eval (r a) = 0 := hsr a (Finset.mem_insert_self a s)
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hfa
    have hgs : ∀ i ∈ s, g.eval (r i) = 0 := by
      intro i hi
      have hfi : f.eval (r i) = 0 := hsr i (Finset.mem_insert_of_mem hi)
      rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hfi
      have hne : r i - r a ≠ 0 := sub_ne_zero.mpr (fun h => has (hr h ▸ hi))
      exact (mul_eq_zero.mp hfi).resolve_left hne
    have hdvd_g : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ∣ g := ih g hgs
    rw [Finset.prod_insert has, hg]
    exact mul_dvd_mul_left _ hdvd_g

private lemma chebotarev_det_ne_zero {ℓ : ℕ} (hℓ : ℓ.Prime) [Fact ℓ.Prime]
    {ζ : PadicComplex ℓ} (hζ : IsPrimitiveRoot ζ ℓ)
    {k : ℕ} (d b : Fin k → ℕ) (hd : Function.Injective d) (hb : Function.Injective b)
    (hd_lt : ∀ j, d j < ℓ) (hb_lt : ∀ i, b i < ℓ) :
    (Matrix.of fun (j i : Fin k) => (ζ ^ b i) ^ d j).det ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  intro hdet
  let M : Matrix (Fin k) (Fin k) (PadicComplex ℓ) := Matrix.of fun j i => (ζ ^ b i) ^ d j
  have hdetT : M.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j => ‖c j‖) hne_univ
  have hc0 : c j₀ ≠ 0 := by
    intro h0
    apply hc_ne
    funext j
    have hle : ‖c j‖ ≤ ‖c j₀‖ := hj₀_max j (Finset.mem_univ j)
    rw [h0, norm_zero] at hle
    exact norm_le_zero_iff.mp hle
  have hc0_pos : 0 < ‖c j₀‖ := norm_pos_iff.mpr hc0
  let c' : Fin k → unitBall ℓ := fun j =>
    ⟨c j / c j₀, by
      change ‖c j / c j₀‖ ≤ 1
      rw [norm_div]
      exact (div_le_one hc0_pos).mpr (hj₀_max j (Finset.mem_univ j))⟩
  have hc'_j₀ : c' j₀ = 1 := Subtype.ext (div_self hc0)
  obtain ⟨hζ1, _, _, hρL⟩ := prim_root_norms hℓ hζ
  have hρ_lt1 : ‖1 - ζ‖ < 1 := by
    have hpow : ‖1 - ζ‖ ^ (ℓ - 1) = (ℓ : ℝ)⁻¹ := by
      rw [hρL, norm_natCast_padicComplex ℓ ℓ hℓ]
      simp only [ite_true]
    by_contra! hge
    have h1 : 1 ≤ ‖1 - ζ‖ ^ (ℓ - 1) := one_le_pow₀ hge
    have hinv : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓ.one_lt)
    linarith
  let r : Fin k → unitBall ℓ := fun i =>
    ⟨ζ ^ b i, by change ‖ζ ^ b i‖ ≤ 1; rw [norm_pow, hζ1, one_pow]⟩
  have hr_inj : Function.Injective r := by
    intro i₁ i₂ h
    have hval : ζ ^ b i₁ = ζ ^ b i₂ := congrArg Subtype.val h
    exact hb (hζ.pow_inj (hb_lt i₁) (hb_lt i₂) hval)
  let f : Polynomial (unitBall ℓ) := ∑ j : Fin k, Polynomial.monomial (d j) (c' j)
  have hf_roots : ∀ i : Fin k, f.eval (r i) = 0 := by
    intro i
    apply Subtype.ext
    have hsum_val : (f.eval (r i)).1 = ∑ j : Fin k, (c j / c j₀) * (ζ ^ b i) ^ d j := by
      have hev : f.eval (r i) = ∑ j : Fin k, (Polynomial.monomial (d j) (c' j)).eval (r i) :=
        map_sum (Polynomial.evalRingHom (r i)) _ _
      rw [hev]
      have hcoe : ((∑ j : Fin k, (Polynomial.monomial (d j) (c' j)).eval (r i) : unitBall ℓ) :
          PadicComplex ℓ) =
          ∑ j : Fin k, (((Polynomial.monomial (d j) (c' j)).eval (r i) : unitBall ℓ) :
            PadicComplex ℓ) :=
        map_sum (unitBall ℓ).subtype _ _
      rw [hcoe]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_monomial]
      simp [c', r]
    rw [hsum_val]
    have hi : ∑ j : Fin k, (ζ ^ b i) ^ d j * c j = 0 := by
      have := congrFun hMc i
      simpa [M, Matrix.mulVec, dotProduct] using this
    calc ∑ j : Fin k, (c j / c j₀) * (ζ ^ b i) ^ d j
        = (c j₀)⁻¹ * ∑ j : Fin k, (ζ ^ b i) ^ d j * c j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = (c j₀)⁻¹ * 0 := by rw [hi]
      _ = 0 := mul_zero _
  have hdvd_O : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))) ∣ f :=
    prod_X_sub_C_dvd_of_roots r hr_inj Finset.univ f (fun i _ => hf_roots i)
  let _ : (maxIdeal ℓ).IsMaximal := maxIdeal_isMaximal ℓ
  let _ : Field (unitBall ℓ ⧸ maxIdeal ℓ) := Ideal.Quotient.field (maxIdeal ℓ)
  let _ : CharP (unitBall ℓ ⧸ maxIdeal ℓ) ℓ := charP_residueField ℓ hℓ
  let π := Ideal.Quotient.mk (maxIdeal ℓ)
  have hr_mod : ∀ i : Fin k, π (r i) = 1 := by
    intro i
    have hmem : r i - 1 ∈ maxIdeal ℓ := by
      rw [mem_maxIdeal_iff]
      have hval : ((r i - 1 : unitBall ℓ) : PadicComplex ℓ) = ζ ^ b i - 1 := rfl
      rw [hval]
      exact (root_pow_sub_one_norm_le hℓ hζ (b i)).trans_lt hρ_lt1
    have h0 : π (r i - 1) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  let fbar : Polynomial (unitBall ℓ ⧸ maxIdeal ℓ) := f.map π
  have hdvd_k : (Polynomial.X - 1 : Polynomial (unitBall ℓ ⧸ maxIdeal ℓ)) ^ k ∣ fbar := by
    have hmap := map_dvd (Polynomial.mapRingHom π) hdvd_O
    have hprod_map : Polynomial.mapRingHom π (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))) =
        (Polynomial.X - 1) ^ k := by
      rw [map_prod]
      calc ∏ i : Fin k, Polynomial.mapRingHom π (Polynomial.X - Polynomial.C (r i))
          = ∏ _i : Fin k, (Polynomial.X - 1) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            change Polynomial.map π (Polynomial.X - Polynomial.C (r i)) = Polynomial.X - 1
            rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hr_mod i, map_one]
        _ = (Polynomial.X - 1) ^ k := by simp
    rw [hprod_map] at hmap
    exact hmap
  have hf_coeff : ∀ e : ℕ, f.coeff e = ∑ j : Fin k, if d j = e then c' j else 0 := by
    intro e
    dsimp only [f]
    rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  have hfbar_coeff_j₀ : fbar.coeff (d j₀) = 1 := by
    rw [show fbar.coeff (d j₀) = π (f.coeff (d j₀)) from Polynomial.coeff_map π (d j₀), hf_coeff]
    rw [Finset.sum_eq_single j₀]
    · simp [hc'_j₀]
    · intro j _ hjne
      have hne : d j ≠ d j₀ := fun h => hjne (hd h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hfbar_ne : fbar ≠ 0 := by
    intro h0
    have : fbar.coeff (d j₀) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hfbar_coeff_j₀] at this
    exact one_ne_zero this
  have hfbar_sub : fbar.support ⊆ Finset.univ.image d := by
    intro e he
    have hce : fbar.coeff e ≠ 0 := Polynomial.mem_support_iff.mp he
    rw [show fbar.coeff e = π (f.coeff e) from Polynomial.coeff_map π e, hf_coeff] at hce
    by_contra hnot
    apply hce
    have hzero : (∑ j : Fin k, if d j = e then c' j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : d j ≠ e := fun h => hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
      simp [hne]
    rw [hzero, map_zero]
  have hfbar_card : fbar.support.card ≤ k := by
    calc fbar.support.card ≤ (Finset.univ.image d).card := Finset.card_le_card hfbar_sub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
  have hfbar_lt : ∀ e ∈ fbar.support, e < ℓ := by
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfbar_sub he)
    exact hd_lt j
  exact not_dvd_pow_sub_one_of_card_support hℓ k fbar hfbar_ne hfbar_card hfbar_lt hdvd_k

/-! ## Section 3: Algebraic norm via multiplication matrix modulo Φ_ℓ -/

private lemma geom_poly_monic_deg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let Φ : Polynomial ℤ := ∑ r ∈ Finset.range ℓ, Polynomial.X ^ r
    Φ.Monic ∧ Φ.natDegree = ℓ - 1 := by
  intro Φ
  have hsplit : Φ = (∑ r ∈ Finset.range (ℓ - 1), (Polynomial.X : Polynomial ℤ) ^ r) +
      Polynomial.X ^ (ℓ - 1) := by
    dsimp only [Φ]
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, Finset.sum_range_succ]
  have hdeg_lt : (∑ r ∈ Finset.range (ℓ - 1), (Polynomial.X : Polynomial ℤ) ^ r).degree <
      ((Polynomial.X : Polynomial ℤ) ^ (ℓ - 1)).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (ℓ - 1))).mpr ?_
    intro r hr
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hr)
  have hmon : Φ.Monic := by
    rw [hsplit]
    exact (Polynomial.monic_X_pow (ℓ - 1)).add_of_right hdeg_lt
  have hnatdeg : Φ.natDegree = ℓ - 1 := by
    rw [hsplit, Polynomial.natDegree_add_eq_right_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  exact ⟨hmon, hnatdeg⟩

private lemma exists_int_norm_prod_roots {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (P : Polynomial ℤ) :
    ∃ N : ℤ, ∀ {L : Type*} [Field L] (w : L), IsPrimitiveRoot w ℓ →
      (N : L) = ∏ c : Fin (ℓ - 1), Polynomial.eval₂ (Int.castRingHom L) (w ^ (c.val + 1)) P := by
  let Φ : Polynomial ℤ := ∑ r ∈ Finset.range ℓ, Polynomial.X ^ r
  obtain ⟨hΦ_mon, hΦ_deg⟩ := geom_poly_monic_deg hℓ
  let R : Fin (ℓ - 1) → Polynomial ℤ := fun j =>
    Polynomial.modByMonic (P * Polynomial.X ^ j.val) Φ
  let A : Matrix (Fin (ℓ - 1)) (Fin (ℓ - 1)) ℤ := Matrix.of fun i j => (R j).coeff i.val
  refine ⟨A.det, ?_⟩
  intro L _ w hw
  let v : Fin (ℓ - 1) → L := fun c => w ^ (c.val + 1)
  have hv_inj : Function.Injective v := by
    intro c₁ c₂ h
    have hval := hw.pow_inj (by omega : c₁.val + 1 < ℓ) (by omega : c₂.val + 1 < ℓ) h
    exact Fin.ext (by omega)
  have hΦ_eval : ∀ c : Fin (ℓ - 1), Polynomial.eval₂ (Int.castRingHom L) (v c) Φ = 0 := by
    intro c
    have hpow : (v c) ^ ℓ = 1 := by
      dsimp only [v]
      rw [← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow]
    have hne1 : v c ≠ 1 := by
      intro h1
      have h0 : w ^ (c.val + 1) = w ^ 0 := by simpa [v] using h1
      have := hw.pow_inj (by omega : c.val + 1 < ℓ) (by omega : 0 < ℓ) h0
      omega
    have hmul : (v c - 1) * Polynomial.eval₂ (Int.castRingHom L) (v c) Φ = 0 := by
      have hsum : Polynomial.eval₂ (Int.castRingHom L) (v c) Φ =
          ∑ r ∈ Finset.range ℓ, (v c) ^ r := by
        change Polynomial.eval₂RingHom (Int.castRingHom L) (v c) Φ = _
        dsimp only [Φ]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow]
      rw [hsum, mul_comm, geom_sum_mul, hpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  have hR_eq : ∀ j : Fin (ℓ - 1),
      R j = ∑ i : Fin (ℓ - 1), Polynomial.C ((R j).coeff i.val) * Polynomial.X ^ i.val := by
    intro j
    have hdeg_lt : (R j).degree < ((ℓ - 1 : ℕ) : WithBot ℕ) := by
      have h1 := Polynomial.degree_modByMonic_lt (P * Polynomial.X ^ j.val) hΦ_mon
      rwa [Polynomial.degree_eq_natDegree hΦ_mon.ne_zero, hΦ_deg] at h1
    ext n
    rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hn : n < ℓ - 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro i _ hi
        have hne : n ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg_lt (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn)))
      · intro i _
        have hne : n ≠ i.val := by omega
        simp [hne]
  have hmat_eq : Matrix.vandermonde v * (Int.castRingHom L).mapMatrix A =
      Matrix.diagonal (fun c => Polynomial.eval₂ (Int.castRingHom L) (v c) P) *
        Matrix.vandermonde v := by
    ext c j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, A, Matrix.of_apply, eq_intCast]
    have hdiv := Polynomial.modByMonic_add_div (P * Polynomial.X ^ j.val) Φ
    have hev := congrArg (Polynomial.eval₂ (Int.castRingHom L) (v c)) hdiv
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      hΦ_eval c, zero_mul, add_zero] at hev
    have hRev : Polynomial.eval₂ (Int.castRingHom L) (v c) (R j) =
        ∑ i : Fin (ℓ - 1), (v c) ^ i.val * (((R j).coeff i.val : ℤ) : L) := by
      conv_lhs => rw [hR_eq j]
      change Polynomial.eval₂RingHom (Int.castRingHom L) (v c) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, eq_intCast, mul_comm]
    rw [← hRev, hev]
  have hdet_eq := congrArg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    ← RingHom.map_det (Int.castRingHom L) A] at hdet_eq
  have hV_ne : (Matrix.vandermonde v).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hne : j ≠ i := ne_of_gt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun h => hne (hv_inj h))
  rw [mul_comm (Matrix.vandermonde v).det] at hdet_eq
  exact mul_right_cancel₀ hV_ne hdet_eq

/-! ## Section 4: Norm bounds for the unramified Fourier minor -/

private lemma norm_natCast_padic_ge_inv (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    1 / (m : ℝ) ≤ ‖(m : Padic p)‖ := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  set e : ℕ := m.factorization p
  set u : ℕ := m / p ^ e
  have hfac : p ^ e * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : Nat.Coprime p u := Nat.coprime_ordCompl hp hm
  have hnorm_u : ‖(u : Padic p)‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
  have hnorm_m : ‖(m : Padic p)‖ = 1 / ((p ^ e : ℕ) : ℝ) := by
    rw [← hfac, Nat.cast_mul, norm_mul, hnorm_u, mul_one, Nat.cast_pow, norm_pow,
      Padic.norm_p, inv_pow, one_div, Nat.cast_pow]
  rw [hnorm_m]
  have hpe_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by positivity
  have hpe_le : ((p ^ e : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m p)
  exact one_div_le_one_div_of_le hpe_pos hpe_le

private lemma norm_det_complex_le_pow {k : ℕ} {w : ℂ} (hw : ‖w‖ = 1)
    (d b : Fin k → ℕ) :
    ‖(Matrix.of fun (j i : Fin k) => (w ^ b i) ^ d j).det‖ ≤ (k : ℝ) ^ k := by
  rw [Matrix.det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ i : Fin k, (w ^ b i) ^ d (σ i)‖
      ≤ ∑ σ : Equiv.Perm (Fin k),
        ‖Equiv.Perm.sign σ • ∏ i : Fin k, (w ^ b i) ^ d (σ i)‖ := norm_sum_le _ _
    _ = ∑ _σ : Equiv.Perm (Fin k), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h, one_smul, norm_prod]
          exact Finset.prod_eq_one fun i _ => by rw [norm_pow, norm_pow, hw, one_pow, one_pow]
        · rw [h, Units.neg_smul, one_smul, norm_neg, norm_prod]
          exact Finset.prod_eq_one fun i _ => by rw [norm_pow, norm_pow, hw, one_pow, one_pow]
    _ = (k.factorial : ℝ) := by simp [Fintype.card_perm]
    _ ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k

private lemma norm_det_ultra_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {k : ℕ} (A : Matrix (Fin k) (Fin k) K) (hA : ∀ j i, ‖A j i‖ ≤ 1) :
    ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have hprod : ‖∏ i : Fin k, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hA (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hprod
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact hprod

private lemma eval₂_det_X_pow {L : Type*} [CommRing L] {k : ℕ} (d b : Fin k → ℕ) (u : L) :
    Polynomial.eval₂ (Int.castRingHom L) u
      (Matrix.of fun (j i : Fin k) => (Polynomial.X : Polynomial ℤ) ^ (d j * b i)).det =
      (Matrix.of fun (j i : Fin k) => (u ^ b i) ^ d j).det := by
  let φ : Polynomial ℤ →+* L := Polynomial.eval₂RingHom (Int.castRingHom L) u
  change φ (Matrix.of fun (j i : Fin k) => (Polynomial.X : Polynomial ℤ) ^ (d j * b i)).det = _
  rw [RingHom.map_det φ]
  congr 1
  ext j i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, φ,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow]
  rw [mul_comm (d j) (b i), pow_mul]

private lemma fourier_det_norm_bounds {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    [Fact p.Prime] (h7 : 7 ≤ ℓ)
    {z : PadicComplex p} (hz : IsPrimitiveRoot z ℓ)
    {k : ℕ} (d b : Fin k → ℕ)
    (hd : Function.Injective d) (hb : Function.Injective b)
    (hd_lt : ∀ j, d j < ℓ) (hb_lt : ∀ i, b i < ℓ) :
    let F : Matrix (Fin k) (Fin k) (PadicComplex p) := Matrix.of fun j i => (z ^ b i) ^ d j
    1 / (k : ℝ) ^ (k * (ℓ - 1)) ≤ ‖F.det‖ ∧
      (k ^ (k * (ℓ - 1)) < p → ‖F.det‖ = 1) := by
  intro F
  let P : Polynomial ℤ :=
    (Matrix.of fun (j i : Fin k) => (Polynomial.X : Polynomial ℤ) ^ (d j * b i)).det
  obtain ⟨N, hN⟩ := exists_int_norm_prod_roots (by omega : 2 ≤ ℓ) P
  -- 1. N ≠ 0 via PadicComplex ℓ and Chebotarev nonvanishing
  have hN_ne : N ≠ 0 := by
    let _ : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicComplex ℓ) ℓ
    intro h0
    have heq := hN ζ hζ
    rw [h0, Int.cast_zero] at heq
    have hprod_ne :
        (∏ c : Fin (ℓ - 1), Polynomial.eval₂ (Int.castRingHom (PadicComplex ℓ))
          (ζ ^ (c.val + 1)) P) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun c _ => ?_
      dsimp only [P]
      rw [eval₂_det_X_pow]
      have hcop : Nat.Coprime (c.val + 1) ℓ :=
        (hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      exact chebotarev_det_ne_zero hℓ (hζ.pow_of_coprime (c.val + 1) hcop) d b hd hb hd_lt hb_lt
    exact hprod_ne heq.symm
  -- 2. N.natAbs ≤ k ^ (k * (ℓ - 1)) via ℂ
  have hN_abs_le : N.natAbs ≤ k ^ (k * (ℓ - 1)) := by
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / ℓ)
    have hw : IsPrimitiveRoot w ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [show (2 * Real.pi * Complex.I / (ℓ : ℂ)) =
        (((2 * Real.pi / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hN_C : ‖(N : ℂ)‖ ≤ ((k : ℝ) ^ k) ^ (ℓ - 1) := by
      rw [hN w hw, norm_prod]
      calc ∏ c : Fin (ℓ - 1), ‖Polynomial.eval₂ (Int.castRingHom ℂ) (w ^ (c.val + 1)) P‖
          ≤ ∏ _c : Fin (ℓ - 1), (k : ℝ) ^ k := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c _ => ?_
            dsimp only [P]
            rw [eval₂_det_X_pow]
            exact norm_det_complex_le_pow (by rw [norm_pow, hw_norm, one_pow]) d b
        _ = ((k : ℝ) ^ k) ^ (ℓ - 1) := by simp
    have hcast : (N.natAbs : ℝ) ≤ ((k ^ (k * (ℓ - 1)) : ℕ) : ℝ) := by
      calc (N.natAbs : ℝ) = ‖(N : ℂ)‖ := by
            rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
        _ ≤ ((k : ℝ) ^ k) ^ (ℓ - 1) := hN_C
        _ = ((k ^ (k * (ℓ - 1)) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; rfl
    exact_mod_cast hcast
  -- 3. ‖(N : PadicComplex p)‖ ≤ ‖F.det‖ ≤ 1
  obtain ⟨hz1, _, _, _⟩ := prim_root_norms hℓ hz
  have hpow_norm : ∀ c : Fin (ℓ - 1),
      ‖Polynomial.eval₂ (Int.castRingHom (PadicComplex p)) (z ^ (c.val + 1)) P‖ ≤ 1 := by
    intro c
    dsimp only [P]
    rw [eval₂_det_X_pow]
    refine norm_det_ultra_le_one _ fun j i => ?_
    simp only [Matrix.of_apply, norm_pow, hz1, one_pow, le_refl]
  have hF_le1 : ‖F.det‖ ≤ 1 := by
    refine norm_det_ultra_le_one F fun j i => ?_
    simp only [F, Matrix.of_apply, norm_pow, hz1, one_pow, le_refl]
  have hN_le_F : ‖(N : PadicComplex p)‖ ≤ ‖F.det‖ := by
    rw [hN z hz, norm_prod]
    let c₀ : Fin (ℓ - 1) := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)]
    have hc₀_eq : Polynomial.eval₂ (Int.castRingHom (PadicComplex p)) (z ^ (c₀.val + 1)) P =
        F.det := by
      dsimp only [P]
      rw [eval₂_det_X_pow]
      simp [c₀, F]
    rw [hc₀_eq]
    have hrest :
        ∏ c ∈ Finset.univ.erase c₀,
          ‖Polynomial.eval₂ (Int.castRingHom (PadicComplex p)) (z ^ (c.val + 1)) P‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun c _ => hpow_norm c)
    calc ‖F.det‖ *
          ∏ c ∈ Finset.univ.erase c₀,
            ‖Polynomial.eval₂ (Int.castRingHom (PadicComplex p)) (z ^ (c.val + 1)) P‖
        ≤ ‖F.det‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ = ‖F.det‖ := mul_one _
  have hN_padic : ‖(N : PadicComplex p)‖ = ‖((N.natAbs : ℕ) : Padic p)‖ := by
    have h1 : ‖(N : PadicComplex p)‖ = ‖((N.natAbs : ℕ) : PadicComplex p)‖ := by
      rcases Int.natAbs_eq N with h | h
      · conv_lhs => rw [h]
        rw [Int.cast_natCast]
      · conv_lhs => rw [h]
        rw [Int.cast_neg, norm_neg, Int.cast_natCast]
    rw [h1, ← map_natCast (algebraMap (Padic p) (PadicComplex p)) N.natAbs]
    exact PadicComplex.norm_extends' p (N.natAbs : Padic p)
  have hN_nat_ne : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN_ne
  refine ⟨?_, ?_⟩
  · have h1 : 1 / ((N.natAbs : ℕ) : ℝ) ≤ ‖(N : PadicComplex p)‖ := by
      rw [hN_padic]
      exact norm_natCast_padic_ge_inv p hN_nat_ne
    have h2 : 1 / (k : ℝ) ^ (k * (ℓ - 1)) ≤ 1 / ((N.natAbs : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((N.natAbs : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN_nat_ne
      have hle : ((N.natAbs : ℕ) : ℝ) ≤ (k : ℝ) ^ (k * (ℓ - 1)) := by exact_mod_cast hN_abs_le
      exact one_div_le_one_div_of_le hpos hle
    exact h2.trans (h1.trans hN_le_F)
  · intro hlt_p
    have hcop : Nat.Coprime p N.natAbs :=
      hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hN_nat_ne) (lt_of_le_of_lt hN_abs_le hlt_p))
    have hN1 : ‖(N : PadicComplex p)‖ = 1 := by
      rw [hN_padic]
      exact Padic.norm_natCast_eq_one_iff.mpr hcop
    linarith

/-! ## Section 5: Ultrametric determinant perturbation -/

private lemma norm_prod_add_sub_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (u v : ι → K) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ ε) :
    ‖(∏ i ∈ s, (u i + v i)) - (∏ i ∈ s, u i)‖ ≤ ε := by
  induction s using Finset.induction_on with
  | empty => simp [hε0]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hEq : (u a + v a) * (∏ i ∈ s, (u i + v i)) - u a * (∏ i ∈ s, u i) =
        u a * ((∏ i ∈ s, (u i + v i)) - (∏ i ∈ s, u i)) +
        v a * (∏ i ∈ s, (u i + v i)) := by ring
    rw [hEq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have h1 := hu a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
        (fun i hi => hv i (Finset.mem_insert_of_mem hi))
      calc ‖u a‖ * ‖(∏ i ∈ s, (u i + v i)) - (∏ i ∈ s, u i)‖
          ≤ 1 * ε := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    · rw [norm_mul]
      have h1 := hv a (Finset.mem_insert_self a s)
      have hprod : ‖∏ i ∈ s, (u i + v i)‖ ≤ 1 := by
        rw [norm_prod]
        refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hu i (Finset.mem_insert_of_mem hi))
            ((hv i (Finset.mem_insert_of_mem hi)).trans hε1))
      calc ‖v a‖ * ‖∏ i ∈ s, (u i + v i)‖ ≤ ε * 1 := mul_le_mul h1 hprod (norm_nonneg _) hε0
        _ = ε := mul_one ε

private lemma norm_det_add_sub_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {k : ℕ} (F E : Matrix (Fin k) (Fin k) K) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hF : ∀ j i, ‖F j i‖ ≤ 1) (hE : ∀ j i, ‖E j i‖ ≤ ε) :
    ‖(F + E).det - F.det‖ ≤ ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0 fun σ _ => ?_
  have hsub :
      Equiv.Perm.sign σ • (∏ i : Fin k, (F + E) (σ i) i) -
        Equiv.Perm.sign σ • (∏ i : Fin k, F (σ i) i) =
      Equiv.Perm.sign σ • ((∏ i : Fin k, (F (σ i) i + E (σ i) i)) -
        (∏ i : Fin k, F (σ i) i)) := by
    rw [← smul_sub]
    rfl
  rw [hsub]
  have hdiff : ‖(∏ i : Fin k, (F (σ i) i + E (σ i) i)) - (∏ i : Fin k, F (σ i) i)‖ ≤ ε :=
    norm_prod_add_sub_le Finset.univ (fun i => F (σ i) i) (fun i => E (σ i) i) hε0 hε1
      (fun i _ => hF (σ i) i) (fun i _ => hE (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hdiff
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact hdiff

end Conjectures.JoshiAbc.RedBUnramifiedFourierLoss_aux

open Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux
  Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors_aux
  Conjectures.JoshiAbc.RedBUnramifiedFourierLoss_aux in
theorem Conjectures.JoshiAbc.RedBUnramifiedFourierLoss : (by
  classical
  exact
    ∀ p ℓ : ℕ, ∀ hp : p.Prime, ℓ.Prime → 7 ≤ ℓ → by
      letI : Fact p.Prime := ⟨hp⟩
      exact
        ∀ q : Padic p, 0 < ‖q‖ → ‖q‖ < 1 →
          let K := PadicComplex p
          let Q := algebraMap (Padic p) K q
          let m := (ℓ-1)/2
          let term := fun (x : K) (n : ℤ) => Q^(n*(n+1)/2) * x^(2*n+1)
          let theta := fun (x : K) => ∑' n : ℤ, term x n
          (∃ r z : K, r^(2*ℓ) = Q ∧ IsPrimitiveRoot z ℓ) ∧
          ∀ r z : K, r^(2*ℓ) = Q → IsPrimitiveRoot z ℓ →
            Summable (term z) ∧ theta z ≠ 0 ∧
            (∀ (j : Fin m) (i : Fin ℓ),
              let x := (r*z^i.val)^(j.val+1)*z
              Summable (term x) ∧ theta x ≠ 0 ∧ ‖theta z / theta x‖ = ‖r‖^(j.val+1)) ∧
            ‖1-z‖^(ℓ-1) = (if p=ℓ then (ℓ : ℝ)⁻¹ else 1) ∧
            ∀ k : ℕ, 0<k → ∀ a : Fin k → Fin m, Function.Injective a →
              ∀ σ : Fin k → Fin ℓ, Function.Injective σ →
              let M : Matrix (Fin k) (Fin k) K := fun j i =>
                theta z / theta ((r*z^(σ i).val)^((a j).val+1)*z)
              let F : Matrix (Fin k) (Fin k) K := fun j i =>
                (z^(σ i).val)^((a j).val+1)
              let V := ‖r‖^(∑ j : Fin k, ((a j).val+1))
              ((p=ℓ ∨ ∀ j : Fin k, (a j).val=j.val) →
                ‖M.det‖ = V * ‖1-z‖^(k*(k-1)/2)) ∧
              (p ≠ ℓ →
                1 / (k : ℝ)^(k*(ℓ-1)) ≤ ‖F.det‖ ∧
                (k^(k*(ℓ-1)) < p → ‖F.det‖ = 1) ∧
                (‖r‖^2 < ‖F.det‖ → ‖M.det‖ = V * ‖F.det‖))) := by
  classical
  intro p ℓ hp hℓ h7
  let _ : Fact p.Prime := ⟨hp⟩
  have hℓ0 : NeZero ℓ := ⟨hℓ.ne_zero⟩
  intro q hq0 hq1
  obtain ⟨hexists, hmain⟩ := Conjectures.JoshiAbc.RedBRamifiedRowMinors p ℓ hp hℓ h7 q hq0 hq1
  refine ⟨hexists, ?_⟩
  intro r z hr hz
  obtain ⟨hsz, hthz0, hall, h1z, hdet_prev⟩ := hmain r z hr hz
  refine ⟨hsz, hthz0, hall, h1z, ?_⟩
  intro k hk a ha σ hσ
  refine ⟨hdet_prev k hk a ha σ hσ, ?_⟩
  intro _hpne
  set Q := algebraMap (Padic p) (PadicComplex p) q with hQ
  have hQn : ‖Q‖ = ‖q‖ := PadicComplex.norm_extends' p q
  have hr_norm : ‖r‖ ^ (2 * ℓ) = ‖q‖ := by rw [← norm_pow, hr, hQn]
  have hr0 : 0 < ‖r‖ := by
    by_contra! h
    have he := le_antisymm h (norm_nonneg r)
    rw [he, zero_pow (by omega : 2 * ℓ ≠ 0)] at hr_norm
    linarith
  have hr1 : ‖r‖ < 1 := by
    by_contra! h
    have hh : 1 ≤ ‖r‖ ^ (2 * ℓ) := one_le_pow₀ h
    linarith
  have hr2 : ‖r‖ ^ 2 < 1 := by nlinarith
  obtain ⟨hz1, _, _, _⟩ := prim_root_norms hℓ hz
  obtain ⟨_, hthz⟩ := theta_zeta_props hℓ (by omega) (by rw [hQn]; exact hq0)
    (by rw [hQn]; exact hq1) hz
  let d : Fin k → ℕ := fun j => (a j).val + 1
  let b : Fin k → ℕ := fun i => (σ i).val
  have hd_inj : Function.Injective d := fun j₁ j₂ h => ha (Fin.ext (by dsimp only [d] at h; omega))
  have hb_inj : Function.Injective b := fun i₁ i₂ h => hσ (Fin.ext h)
  have hd_lt : ∀ j, d j < ℓ := fun j => by dsimp only [d]; have := (a j).isLt; omega
  have hb_lt : ∀ i, b i < ℓ := fun i => (σ i).isLt
  obtain ⟨hF_lo, hF_unit⟩ := fourier_det_norm_bounds hp hℓ h7 hz d b hd_inj hb_inj hd_lt hb_lt
  refine ⟨hF_lo, hF_unit, ?_⟩
  intro hr2_lt_F
  have hcol : ∀ j : Fin ((ℓ - 1) / 2), ∃ C' : Fin ℓ → PadicComplex p,
      (∀ t, ‖C' t‖ ≤ ‖r‖ ^ 2) ∧
      ∀ w : PadicComplex p, w ^ ℓ = 1 →
        Summable (AbcTheta.term Q ((r * w) ^ (j.val + 1) * z)) ∧
        AbcTheta.theta Q ((r * w) ^ (j.val + 1) * z) ≠ 0 ∧
        AbcTheta.theta Q z / AbcTheta.theta Q ((r * w) ^ (j.val + 1) * z) =
          (AbcTheta.theta Q z * z) * r ^ (j.val + 1) * (w ^ (j.val + 1) + evalL C' w) :=
    fun j => col_poly_repr_gen hr hr0 hr1 hz1 (j.val + 1) (by omega)
      (by have := j.isLt; omega)
  choose C hC hrep using hcol
  have hzpow : ∀ t : ℕ, (z ^ t) ^ ℓ = 1 := fun t => by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hzpow1 : ∀ t : ℕ, ‖z ^ t‖ = 1 := fun t => by rw [norm_pow, hz1, one_pow]
  let F : Matrix (Fin k) (Fin k) (PadicComplex p) :=
    Matrix.of fun j i => (z ^ (σ i).val) ^ ((a j).val + 1)
  let E : Matrix (Fin k) (Fin k) (PadicComplex p) :=
    Matrix.of fun j i => evalL (C (a j)) (z ^ (σ i).val)
  have hM : (Matrix.of fun (j i : Fin k) => AbcTheta.theta Q z /
        AbcTheta.theta Q ((r * z ^ (σ i).val) ^ ((a j).val + 1) * z)) =
      Matrix.of fun j i => ((AbcTheta.theta Q z * z) * r ^ ((a j).val + 1)) * (F + E) j i := by
    ext j i
    simp only [Matrix.of_apply, F, E]
    exact (hrep (a j) (z ^ (σ i).val) (hzpow _)).2.2
  change ‖(Matrix.of fun (j i : Fin k) => AbcTheta.theta Q z /
      AbcTheta.theta Q ((r * z ^ (σ i).val) ^ ((a j).val + 1) * z)).det‖ = _
  rw [hM, Matrix.det_mul_column, norm_mul]
  have hprod : ‖∏ j : Fin k, (AbcTheta.theta Q z * z) * r ^ ((a j).val + 1)‖ =
      ‖r‖ ^ (∑ j : Fin k, ((a j).val + 1)) := by
    rw [norm_prod]
    simp only [norm_mul, hthz, hz1, one_mul, norm_pow]
    rw [Finset.prod_pow_eq_pow_sum]
  have hF_entry : ∀ j i, ‖F j i‖ ≤ 1 := fun j i => by
    simp only [F, Matrix.of_apply, norm_pow, hz1, one_pow, le_refl]
  have hE_entry : ∀ j i, ‖E j i‖ ≤ ‖r‖ ^ 2 := fun j i =>
    norm_evalL_le (by positivity) (hC (a j)) (hzpow1 (σ i).val)
  have hdiff : ‖(F + E).det - F.det‖ ≤ ‖r‖ ^ 2 :=
    norm_det_add_sub_le F E (by positivity) hr2.le hF_entry hE_entry
  have hdet_eq : ‖(F + E).det‖ = ‖F.det‖ := by
    have hsplit : (F + E).det = F.det + ((F + E).det - F.det) := by ring
    rw [hsplit]
    exact ultra_add_eq_left (hdiff.trans_lt hr2_lt_F)
  rw [hprod, hdet_eq]
  rfl
