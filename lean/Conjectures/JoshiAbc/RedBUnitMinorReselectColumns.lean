import Mathlib
import Conjectures.JoshiAbc.RedBRamifiedRowMinors

open scoped BigOperators

noncomputable section

namespace Conjectures.JoshiAbc.RedBUnitMinorReselectColumns_aux

open Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux
  Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors_aux

private def unitBall (p : ℕ) [Fact p.Prime] : Subring (PadicComplex p) :=
  ⟨⟨⟨⟨{x : PadicComplex p | ‖x‖ ≤ 1}, fun {a b} ha hb => by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg b) zero_le_one
      _ = 1 := one_mul 1⟩,
    by change ‖(1 : PadicComplex p)‖ ≤ 1; simp⟩,
    fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb),
    by change ‖(0 : PadicComplex p)‖ ≤ 1; simp⟩,
    fun {a} ha => by change ‖-a‖ ≤ 1; simpa using ha⟩

private def maxIdeal (p : ℕ) [Fact p.Prime] : Ideal (unitBall p) :=
  ⟨⟨⟨{x : unitBall p | ‖x.1‖ < 1},
    fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a.1 b.1).trans_lt (max_lt ha hb)⟩,
    by change ‖(0 : PadicComplex p)‖ < 1; simp⟩,
    fun c {x} hx => by
      change ‖c.1 * x.1‖ < 1
      rw [norm_mul]
      calc ‖c.1‖ * ‖x.1‖ ≤ 1 * ‖x.1‖ := mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
        _ = ‖x.1‖ := one_mul _
        _ < 1 := hx⟩

private lemma mem_maxIdeal_iff (p : ℕ) [Fact p.Prime] (x : unitBall p) :
    x ∈ maxIdeal p ↔ ‖x.1‖ < 1 := Iff.rfl

private lemma maxIdeal_isMaximal (p : ℕ) [Fact p.Prime] : (maxIdeal p).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have hlt : ‖(1 : PadicComplex p)‖ < 1 := (mem_maxIdeal_iff p 1).mp h1
    simp at hlt
  · intro J x _hMJ hxM hxJ
    have hx_not_lt : ¬ ‖x.1‖ < 1 := by rwa [← mem_maxIdeal_iff p x]
    have hx_eq : ‖x.1‖ = 1 := le_antisymm x.2 (le_of_not_gt hx_not_lt)
    have hx0 : x.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hx_eq; norm_num at hx_eq
    have hinv_le : ‖x.1⁻¹‖ ≤ 1 := by rw [norm_inv, hx_eq, inv_one]
    let y : unitBall p := ⟨x.1⁻¹, hinv_le⟩
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← hyx]
    exact J.mul_mem_left y hxJ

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

private lemma eval_finset_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (g : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Polynomial.eval_add, ih, Finset.sum_insert has]

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (g : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Polynomial.coeff_add, ih, Finset.sum_insert has]

private lemma exists_inj_det_ne_zero_of_dual_zero {𝕜 : Type*} [Field 𝕜]
    {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) 𝕜)
    (hzero : ∀ c : Fin k → 𝕜, (∀ i : Fin ℓ, ∑ j : Fin k, c j * A j i = 0) → c = 0) :
    ∃ σ : Fin k → Fin ℓ, Function.Injective σ ∧
      (Matrix.of fun (j i : Fin k) => A j (σ i)).det ≠ 0 := by
  classical
  let v : Fin ℓ → (Fin k → 𝕜) := fun i j => A j i
  have hspan : Submodule.span 𝕜 (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hlt : Submodule.span 𝕜 (Set.range v) < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop => hx (htop ▸ Submodule.mem_top)
    obtain ⟨f, hf_ne, hf_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let c : Fin k → 𝕜 := fun j => f (Pi.single j 1)
    have hc0 : c = 0 := by
      apply hzero
      intro i
      have hi : v i ∈ Submodule.span 𝕜 (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
      have hfi : f (v i) = 0 := hf_ker hi
      have hexp : v i = ∑ j : Fin k, A j i • Pi.single j (1 : 𝕜) := by
        ext j₀
        simp [v, Finset.sum_apply, Pi.single_apply]
      rw [hexp, map_sum] at hfi
      simpa [c, smul_eq_mul, mul_comm] using hfi
    have hfj : ∀ j : Fin k, f (Pi.single j 1) = 0 := fun j => congrFun hc0 j
    apply hf_ne
    apply LinearMap.ext
    intro y
    have hy : y = ∑ j : Fin k, y j • Pi.single j (1 : 𝕜) := by
      ext j₀
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum]
    simp [hfj]
  obtain ⟨κ, σ', hσ'_inj, hsp', hli'⟩ := exists_linearIndependent' 𝕜 v
  have htop' : ⊤ ≤ Submodule.span 𝕜 (Set.range (v ∘ σ')) := by
    rw [hsp', hspan]
  let _ : Finite κ := Finite.of_injective σ' hσ'_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ 𝕜 (Fin k → 𝕜) := Module.Basis.mk hli' htop'
  have hcard : Fintype.card κ = k := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨σ' ∘ e, hσ'_inj.comp e.injective, ?_⟩
  let B : Matrix (Fin k) (Fin k) 𝕜 := Matrix.of fun j i => A j (σ' (e i))
  have hBcol : B.col = fun i => v (σ' (e i)) := by
    ext i j
    simp [B, Matrix.col, v]
  have hliB : LinearIndependent 𝕜 B.col := by
    rw [hBcol]
    exact hli'.comp e e.injective
  have hunitB : IsUnit B := Matrix.linearIndependent_col_iff_isUnit.mp hliB
  have hdetU : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hunitB
  exact hdetU.ne_zero

private lemma exists_unit_minor_of_unramified {p ℓ : ℕ} (_hp : p.Prime) (hℓ : ℓ.Prime)
    [Fact p.Prime] (hpne : p ≠ ℓ) {z : PadicComplex p} (hz : IsPrimitiveRoot z ℓ)
    {k : ℕ} (a : Fin k → Fin ((ℓ - 1) / 2)) (ha : Function.Injective a) :
    ∃ σ : Fin k → Fin ℓ, Function.Injective σ ∧
      ‖(Matrix.of fun (j i : Fin k) => (z ^ (σ i).val) ^ ((a j).val + 1)).det‖ = 1 := by
  classical
  obtain ⟨hz1, _, _, hρL⟩ := prim_root_norms hℓ hz
  have h1z_pow : ‖1 - z‖ ^ (ℓ - 1) = 1 := by
    rw [hρL, norm_natCast_padicComplex p ℓ hℓ, ite_eq_right_iff.mpr (fun h => absurd h hpne)]
  have h1z : ‖1 - z‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : ‖1 - z‖ ^ (ℓ - 1) < 1 :=
        pow_lt_one₀ (norm_nonneg _) hlt (by have := hℓ.two_le; omega)
      linarith
    · have hpow : 1 < ‖1 - z‖ ^ (ℓ - 1) :=
        one_lt_pow₀ hgt (by have := hℓ.two_le; omega)
      linarith
  let _ : (maxIdeal p).IsMaximal := maxIdeal_isMaximal p
  let _ : Field (unitBall p ⧸ maxIdeal p) := Ideal.Quotient.field (maxIdeal p)
  let π := Ideal.Quotient.mk (maxIdeal p)
  let zpow : Fin ℓ → unitBall p := fun i =>
    ⟨z ^ i.val, by change ‖z ^ i.val‖ ≤ 1; rw [norm_pow, hz1, one_pow]⟩
  let ζbar : Fin ℓ → (unitBall p ⧸ maxIdeal p) := fun i => π (zpow i)
  have hζbar_inj : Function.Injective ζbar := by
    intro i₁ i₂ heq
    have hsub : zpow i₁ - zpow i₂ ∈ maxIdeal p :=
      (Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_sub, sub_eq_zero]; exact heq)
    rw [mem_maxIdeal_iff] at hsub
    have hval : ((zpow i₁ - zpow i₂ : unitBall p) : PadicComplex p) = z ^ i₁.val - z ^ i₂.val := rfl
    rw [hval] at hsub
    by_contra hne
    have hval_ne : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
    have hnorm : ‖z ^ i₁.val - z ^ i₂.val‖ = ‖1 - z‖ :=
      root_pow_sub_norm hℓ hz i₁.isLt i₂.isLt hval_ne
    rw [hnorm, h1z] at hsub
    exact (lt_irrefl (1 : ℝ)) hsub
  let A : Matrix (Fin k) (Fin ℓ) (unitBall p ⧸ maxIdeal p) :=
    Matrix.of fun j i => (ζbar i) ^ ((a j).val + 1)
  have hzero : ∀ c : Fin k → (unitBall p ⧸ maxIdeal p),
      (∀ i : Fin ℓ, ∑ j : Fin k, c j * A j i = 0) → c = 0 := by
    intro c hc
    let P : Polynomial (unitBall p ⧸ maxIdeal p) :=
      ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ ((a j).val + 1)
    have hP_eval : ∀ i : Fin ℓ, P.eval (ζbar i) = 0 := by
      intro i
      dsimp only [P]
      rw [eval_finset_sum]
      simpa [A, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hc i
    have hP_deg : P.natDegree < ℓ := by
      have hm_lt : (ℓ - 1) / 2 < ℓ := by have := hℓ.two_le; omega
      refine (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _
        (n := (ℓ - 1) / 2) fun j _ => ?_).trans_lt hm_lt
      refine (Polynomial.natDegree_C_mul_X_pow_le (c j) ((a j).val + 1)).trans ?_
      have := (a j).isLt
      omega
    have hP_zero : P = 0 := by
      by_contra hP_ne
      let Z : Finset (unitBall p ⧸ maxIdeal p) := Finset.univ.image ζbar
      have hZ_sub : Z.val ⊆ P.roots := by
        intro x hx
        change x ∈ Z at hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, _, rfl⟩ := hx
        exact (Polynomial.mem_roots hP_ne).mpr (hP_eval i)
      have hcard_le := Polynomial.card_le_degree_of_subset_roots hZ_sub
      have hZ_card : Z.card = ℓ := by
        rw [Finset.card_image_of_injective _ hζbar_inj, Finset.card_univ, Fintype.card_fin]
      rw [hZ_card] at hcard_le
      omega
    funext j₀
    have hcoeff0 : P.coeff ((a j₀).val + 1) = 0 := by rw [hP_zero, Polynomial.coeff_zero]
    dsimp only [P] at hcoeff0
    rw [coeff_finset_sum] at hcoeff0
    rw [Finset.sum_eq_single j₀] at hcoeff0
    · simpa using hcoeff0
    · intro j _ hjne
      have hne_exp : (a j).val + 1 ≠ (a j₀).val + 1 := fun h => hjne (ha (Fin.ext (by omega)))
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro heq
      exact absurd heq.symm hne_exp
    · intro h; exact absurd (Finset.mem_univ j₀) h
  obtain ⟨σ, hσ_inj, hdet_ne⟩ := exists_inj_det_ne_zero_of_dual_zero A hzero
  refine ⟨σ, hσ_inj, ?_⟩
  let F_ball : Matrix (Fin k) (Fin k) (unitBall p) :=
    Matrix.of fun j i => (zpow (σ i)) ^ ((a j).val + 1)
  let F : Matrix (Fin k) (Fin k) (PadicComplex p) :=
    Matrix.of fun j i => (z ^ (σ i).val) ^ ((a j).val + 1)
  have hF_val : (F_ball.det : PadicComplex p) = F.det := by
    change (unitBall p).subtype F_ball.det = F.det
    rw [RingHom.map_det (unitBall p).subtype]
    exact congrArg Matrix.det (by ext j i; rfl)
  have hmap : π F_ball.det = (Matrix.of fun j i => A j (σ i)).det := by
    rw [RingHom.map_det π]
    exact congrArg Matrix.det (by
      ext j i
      change π ((zpow (σ i)) ^ ((a j).val + 1)) = (π (zpow (σ i))) ^ ((a j).val + 1)
      exact map_pow π _ _)
  have hnot_mem : F_ball.det ∉ maxIdeal p := by
    intro hmem
    have h0 : π F_ball.det = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [hmap] at h0
    exact hdet_ne h0
  rw [mem_maxIdeal_iff, hF_val, not_lt] at hnot_mem
  have hF_le1 : ‖F.det‖ ≤ 1 := by
    refine norm_det_ultra_le_one F fun j i => ?_
    simp only [F, Matrix.of_apply, norm_pow, hz1, one_pow, le_refl]
  exact le_antisymm hF_le1 hnot_mem

end Conjectures.JoshiAbc.RedBUnitMinorReselectColumns_aux

open Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux
  Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors_aux
  Conjectures.JoshiAbc.RedBUnitMinorReselectColumns_aux in
theorem Conjectures.JoshiAbc.RedBUnitMinorReselectColumns : (by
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

            ∀ k : ℕ, 0 < k → ∀ a : Fin k → Fin m, Function.Injective a → p ≠ ℓ →
              ∃ σ : Fin k → Fin ℓ, Function.Injective σ ∧
                let M : Matrix (Fin k) (Fin k) K := fun j i =>
                  theta z / theta ((r*z^(σ i).val)^((a j).val+1)*z)
                let F : Matrix (Fin k) (Fin k) K := fun j i =>
                  (z^(σ i).val)^((a j).val+1)
                ‖F.det‖ = 1 ∧ ‖M.det‖ = ‖r‖^(∑ j : Fin k, ((a j).val+1))) := by
  classical
  intro p ℓ hp hℓ h7
  let _ : Fact p.Prime := ⟨hp⟩
  have hℓ0 : NeZero ℓ := ⟨hℓ.ne_zero⟩
  intro q hq0 hq1
  obtain ⟨hexists, hmain⟩ := Conjectures.JoshiAbc.RedBRamifiedRowMinors p ℓ hp hℓ h7 q hq0 hq1
  refine ⟨hexists, ?_⟩
  intro r z hr hz
  obtain ⟨hsz, hthz0, hall, h1z, _hdet_prev⟩ := hmain r z hr hz
  refine ⟨hsz, hthz0, hall, h1z, ?_⟩
  intro k _hk a ha hpne
  obtain ⟨σ, hσ_inj, hF_unit⟩ := exists_unit_minor_of_unramified hp hℓ hpne hz a ha
  refine ⟨σ, hσ_inj, hF_unit, ?_⟩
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
  have hcol : ∀ j : Fin ((ℓ - 1) / 2), ∃ C' : Fin ℓ → PadicComplex p,
      (∀ d, ‖C' d‖ ≤ ‖r‖ ^ 2) ∧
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
  have hF_unit' : ‖F.det‖ = 1 := hF_unit
  have hdet_eq : ‖(F + E).det‖ = 1 := by
    have hsplit : (F + E).det = F.det + ((F + E).det - F.det) := by ring
    rw [hsplit]
    have hlt : ‖(F + E).det - F.det‖ < ‖F.det‖ := by rw [hF_unit']; exact hdiff.trans_lt hr2
    rw [ultra_add_eq_left hlt, hF_unit']
  rw [hprod, hdet_eq, mul_one]
