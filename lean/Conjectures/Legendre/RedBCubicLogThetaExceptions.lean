import Mathlib
import Conjectures.Legendre.RedBThetaLargeModuli

/-!
Adapted from Conjectures.Legendre.RedBThetaLargeModuli and
Conjectures.Legendre.RedBHighPrimeExponentModuli in this repository.
Combines the high-prime-exponent bound with Baker-type uniqueness and
small-exponent counting to reduce the exceptional modulus bound to O((log n)^(1/3)).
-/


open Finset Matrix Polynomial

namespace LegendreHighPowers

def gridZ (c : Fin 4 → ℕ) {S : ℕ} (g : Fin 4 → Fin S) : ℕ :=
  ∑ i, c i * (g i).val

def gridY (p : Fin 4 → ℕ) {S : ℕ} (g : Fin 4 → Fin S) : ℕ :=
  ∏ i, p i ^ (g i).val

private def gridShift {R L : ℕ} (g : Fin 4 → Fin R) (j : Fin L) : Fin 4 → Fin (R + L) :=
  fun i => ⟨(g i).val + (if i = 0 then j.val else 0), by split_ifs <;> omega⟩

private theorem gridZ_shift (c : Fin 4 → ℕ) {R L : ℕ} (g : Fin 4 → Fin R) (j : Fin L) :
    gridZ c (gridShift g j) = gridZ c g + c 0 * j.val := by
  simp only [gridZ, gridShift, Nat.mul_add, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true]

private theorem gridY_shift (p : Fin 4 → ℕ) {R L : ℕ} (g : Fin 4 → Fin R) (j : Fin L) :
    gridY p (gridShift g j) = gridY p g * p 0 ^ j.val := by
  simp only [gridY, gridShift, pow_add, prod_mul_distrib, pow_ite, pow_zero,
    prod_ite_eq', mem_univ, ite_true]

/-- A polynomial of bidegree less than `(K,L)` cannot vanish on the shifted grid. -/
private theorem grid_polynomial_zero {R L K : ℕ} {p c : Fin 4 → ℕ} (hp : ∀ i, 1 < p i)
    (hinj : Function.Injective (gridZ c (S := R))) (hsize : (K - 1) * L < R ^ 4)
    (q : Fin L → ℚ[X]) (hq : ∀ l, (q l).natDegree ≤ K - 1)
    (hzero : ∀ g : Fin 4 → Fin (R + L),
      ∑ l, (q l).eval (gridZ c g : ℚ) * (gridY p g : ℚ) ^ l.val = 0) :
    ∀ l, q l = 0 := by
  classical
  by_contra! hne
  let support := univ.filter (fun l => q l ≠ 0)
  let m := support.card
  let l : Fin m → Fin L := support.orderEmbOfFin rfl
  have hl : ∀ i, q (l i) ≠ 0 := by
    intro i
    exact (mem_filter.mp (support.orderEmbOfFin_mem rfl i)).2
  have hli : Function.Injective l := (support.orderEmbOfFin rfl).injective
  have hm : m ≤ L := (card_filter_le _ _).trans_eq (by simp)
  have hmpos : 0 < m := by
    obtain ⟨l₀, hl₀⟩ := hne
    exact card_pos.mpr ⟨l₀, mem_filter.mpr ⟨mem_univ _, hl₀⟩⟩
  have hs (g : Fin 4 → Fin (R + L)) :
      ∑ i : Fin m, (q (l i)).eval (gridZ c g : ℚ) * (gridY p g : ℚ) ^ (l i).val = 0 := by
    have h := hzero g
    rw [← sum_filter_of_ne (p := fun l => q l ≠ 0) (fun l _ hn hz => hn (by simp [hz]))] at h
    change ∑ i ∈ support, (q i).eval (gridZ c g : ℚ) * (gridY p g : ℚ) ^ i.val = 0 at h
    rw [← support.map_orderEmbOfFin_univ rfl, sum_map] at h
    exact h
  let D : Matrix (Fin m) (Fin m) ℚ[X] := Matrix.of fun i j =>
    C (((p 0 : ℚ) ^ (l i).val) ^ j.val) * taylor (c 0 * j.val : ℚ) (q (l i))
  let d := fun i : Fin m => (q (l i)).natDegree
  have hDdeg (i j) : (D i j).natDegree ≤ d i :=
    (natDegree_C_mul_le _ _).trans (natDegree_taylor _ _).le
  obtain ⟨hdeg, hcoeff⟩ := Laurent.det_natDegree_coeff D d hDdeg
  have hinjp : Function.Injective (fun i : Fin m => (p 0 : ℚ) ^ (l i).val) := by
    intro i j hij
    apply hli
    apply Fin.ext
    exact (pow_right_strictMono₀ (by exact_mod_cast hp 0 : (1 : ℚ) < p 0)).injective hij
  have hV : (vandermonde (fun i : Fin m => (p 0 : ℚ) ^ (l i).val)).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr hinjp
  have hDlead : Matrix.of (fun i j => (D i j).coeff (d i)) =
      diagonal (fun i => (q (l i)).leadingCoeff) * vandermonde (fun i : Fin m => (p 0 : ℚ) ^ (l i).val) := by
    ext i j
    simp only [D, d, of_apply, coeff_C_mul, coeff_taylor_natDegree, leadingCoeff,
      diagonal_mul, vandermonde]
    exact mul_comm _ _
  have hDne : D.det ≠ 0 := by
    intro he
    rw [he, coeff_zero, hDlead, det_mul, det_diagonal] at hcoeff
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => leadingCoeff_ne_zero.mpr (hl i)) hV hcoeff.symm
  have hroot (g : Fin 4 → Fin R) : D.det.eval (gridZ c g : ℚ) = 0 := by
    rw [← coe_evalRingHom, RingHom.map_det, ← exists_vecMul_eq_zero_iff]
    refine ⟨fun i => (gridY p g : ℚ) ^ (l i).val, ?_, ?_⟩
    · intro h
      have hY : gridY p g ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by have := hp i; omega)
      exact pow_ne_zero _ (by exact_mod_cast hY) (congrFun h ⟨0, hmpos⟩)
    · funext j
      have hj := hs (gridShift g (j.castLE hm))
      rw [gridZ_shift, gridY_shift] at hj
      simp only [Fin.val_castLE, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_pow] at hj
      simp only [vecMul, dotProduct, RingHom.mapMatrix_apply, map_apply, D, of_apply,
        coe_evalRingHom, eval_mul, eval_C, taylor_eval, Pi.zero_apply]
      rw [← hj]
      refine sum_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_mul, mul_comm (l i).val j.val]
      ring
  let roots := univ.image (fun g : Fin 4 → Fin R => (gridZ c g : ℚ))
  have hroots : roots ⊆ D.det.roots.toFinset := by
    intro z hz
    obtain ⟨g, _, rfl⟩ := mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hDne).mpr (hroot g))
  have hcard : roots.card = R ^ 4 := by
    rw [card_image_of_injective _ (fun a b h => hinj (by exact_mod_cast h)), card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsum : ∑ i, d i ≤ (K - 1) * L := calc
    _ ≤ ∑ _i : Fin m, (K - 1) := sum_le_sum fun i _ => hq (l i)
    _ = (K - 1) * m := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hm
  have := ((card_le_card hroots).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))).trans (hdeg.trans hsum)
  omega

theorem grid_minor {R L K : ℕ} {p c : Fin 4 → ℕ} (hp : ∀ i, 1 < p i)
    (hinj : Function.Injective (gridZ c (S := R))) (hsize : (K - 1) * L < R ^ 4) :
    ∃ (row : Fin (K * L) ≃ Fin K × Fin L) (col : Fin (K * L) → (Fin 4 → Fin (R + L))),
    Matrix.det (Matrix.of fun i j => ((gridZ c (col j) : ℤ) ^ (row i).1.val *
      (gridY p (col j) : ℤ) ^ (row i).2.val)) ≠ 0 := by
  classical
  let A : Matrix (Fin K × Fin L) (Fin 4 → Fin (R + L)) ℚ := Matrix.of fun i g =>
    (gridZ c g : ℚ) ^ i.1.val * (gridY p g : ℚ) ^ i.2.val
  have hA : LinearIndependent ℚ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    let q : Fin L → ℚ[X] := fun l => ∑ k : Fin K, monomial k.val (b (k, l))
    have hq (l : Fin L) : (q l).natDegree ≤ K - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (natDegree_monomial_le (b (k, l))).trans (Nat.le_sub_one_of_lt k.isLt)
    have hz (g : Fin 4 → Fin (R + L)) :
        ∑ l, (q l).eval (gridZ c g : ℚ) * (gridY p g : ℚ) ^ l.val = 0 := by
      have h := congrFun hb g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, A, of_apply,
        Pi.zero_apply, Fintype.sum_prod_type, ← mul_assoc] at h
      simp only [q, eval_finsetSum, eval_monomial, sum_mul]
      rwa [sum_comm]
    have h := grid_polynomial_zero hp hinj hsize q hq hz
    rintro ⟨k, l⟩
    have hc := congrArg (fun f : ℚ[X] => f.coeff k.val) (h l)
    simp only [q, finsetSum_coeff, coeff_monomial_apply, Fin.val_inj, sum_ite_eq', mem_univ,
      ite_true, coeff_zero] at hc
    exact hc
  obtain ⟨f, -, hf⟩ := Matrix.exists_det_submatrix_ne_zero A hA
  let row : Fin (K * L) ≃ Fin K × Fin L := finProdFinEquiv.symm
  refine ⟨row, f ∘ row, ?_⟩
  intro hz
  apply hf
  rw [← det_reindex_self row.symm]
  have hm := congrArg (Int.castRingHom ℚ) hz
  rw [map_zero, RingHom.map_det] at hm
  convert hm using 2
  ext i j
  simp [A, row]

end LegendreHighPowers

namespace LegendreHighPowers

open Finset Matrix

private theorem small_determinant {K L v : ℕ} {X lambda delta : ℝ}
    (hv : 0 < v) (hX : 1 ≤ X) (hlambda : 0 ≤ lambda)
    (hdelta : 0 ≤ delta) (hpert : 2 * delta ≤ (1 / 2 : ℝ) ^ v)
    (hbudget : (K : ℝ) * Real.log (2 * X) + (L : ℝ) * lambda * (2 * X) +
      Real.log (2 * (v : ℝ)) < Real.log 2 * ((v - 1 : ℕ) : ℝ) / 2)
    (row : Fin v → Fin K × Fin L) (z : Fin v → ℂ) (hz : ∀ j, ‖z j‖ ≤ X)
    (E : Matrix (Fin v) (Fin v) ℂ) (hE : ∀ i j, ‖E i j‖ ≤ delta) :
    ‖det (of fun i j => (z j) ^ (row i).1.val *
      Complex.exp (((row i).2.val : ℂ) * (lambda : ℂ) * z j) * Complex.exp (E i j))‖ < 1 := by
  let B := (K : ℝ) * Real.log (2 * X) + (L : ℝ) * lambda * (2 * X)
  let phi (i : Fin v) (w : ℂ) :=
    w ^ (row i).1.val * Complex.exp (((row i).2.val : ℂ) * (lambda : ℂ) * w)
  have hp (i : Fin v) : Differentiable ℂ (phi i) := by
    dsimp [phi]
    fun_prop
  have hR : 0 < 2 * X := by linarith
  have hR1 : 1 ≤ 2 * X := by linarith
  have hphi (i : Fin v) (w : ℂ) (hw : ‖w‖ ≤ 2 * X) : ‖phi i w‖ ≤ Real.exp B := by
    have hk : (row i).1.val ≤ K := (row i).1.isLt.le
    have hl : ((row i).2.val : ℝ) ≤ L := by exact_mod_cast (row i).2.isLt.le
    have hpoly : ‖w‖ ^ (row i).1.val ≤ Real.exp ((K : ℝ) * Real.log (2 * X)) := calc
      _ ≤ (2 * X) ^ (row i).1.val := pow_le_pow_left₀ (norm_nonneg _) hw _
      _ ≤ (2 * X) ^ K := pow_le_pow_right₀ hR1 hk
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hR]
    have hlinear : ‖((row i).2.val : ℂ) * (lambda : ℂ) * w‖ ≤ (L : ℝ) * lambda * (2 * X) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlambda]
      gcongr
    change ‖w ^ (row i).1.val * Complex.exp (((row i).2.val : ℂ) * (lambda : ℂ) * w)‖ ≤
      Real.exp ((K : ℝ) * Real.log (2 * X) + (L : ℝ) * lambda * (2 * X))
    rw [norm_mul, norm_pow, Real.exp_add]
    exact mul_le_mul hpoly ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hlinear))
      (norm_nonneg _) (Real.exp_pos _).le
  have hratio : X / (2 * X) = (1 / 2 : ℝ) := by field_simp
  have hd1 : delta ≤ 1 := by
    have hp1 : (1 / 2 : ℝ)^v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hdet := Laurent.norm_det_mul_exp_le_refined phi hp z (by linarith : 0 < X)
    (by linarith : X ≤ 2 * X) hz (fun _ => Real.exp B) hphi E hE hdelta hd1
    (by rwa [hratio])
  rw [hratio, prod_const, Finset.card_fin] at hdet
  refine hdet.trans_lt ?_
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hf : (v.factorial : ℝ) ≤ (v : ℝ) ^ v := by exact_mod_cast Nat.factorial_le_pow v
  have hdiv : ((v * (v - 1) / 2 : ℕ) : ℝ) = (v : ℝ) * ((v - 1 : ℕ) : ℝ) / 2 := by
    have hd := Nat.div_mul_cancel (Nat.even_mul_pred_self v).two_dvd
    have hr := congrArg (fun m : ℕ => (m : ℝ)) hd
    push_cast at hr
    linarith
  calc
    _ ≤ (2 : ℝ)^v * ((v : ℝ)^v * (Real.exp B)^v * (1/2 : ℝ)^(v*(v-1)/2)) := by gcongr
    _ = Real.exp ((v : ℝ) * (B + Real.log (2 * (v : ℝ)) -
          Real.log 2 * ((v - 1 : ℕ) : ℝ) / 2)) := by
      have exp_pow_log (x : ℝ) (hx : 0 < x) (k : ℕ) : x^k = Real.exp ((k : ℝ) * Real.log x) := by
        rw [Real.exp_nat_mul, Real.exp_log hx]
      rw [exp_pow_log 2 (by norm_num) v, exp_pow_log (v : ℝ) hvR v,
        exp_pow_log (1/2) (by norm_num) (v*(v-1)/2), ← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1
      rw [Real.log_mul (by norm_num) hvR.ne', Real.log_div (by norm_num) (by norm_num),
        Real.log_one, zero_sub, hdiv]
      ring
    _ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hvR (by dsimp [B]; linarith))

end LegendreHighPowers

namespace LegendreHighPowers

open Finset

theorem window_log {n p e : ℕ} (hn : 16 ≤ n) (hp : p.Prime)
    (hw : p^e ∈ Finset.Ioc (n^2) (n^2+2*n)) :
    0 ≤ (e : ℝ)*Real.log p - 2*Real.log n ∧
    (e : ℝ)*Real.log p - 2*Real.log n ≤ 2/(n : ℝ) ∧
    (e : ℝ) ≤ 6*Real.log n := by
  have nr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have low : (n : ℝ)^2 ≤ (p : ℝ)^e := by
    exact_mod_cast (mem_Ioc.mp hw).1.le
  have high : (p : ℝ)^e ≤ (n : ℝ)^2+2*n := by
    exact_mod_cast (mem_Ioc.mp hw).2
  have left := Real.log_le_log (pow_pos np 2) low
  have right := Real.log_le_log (pow_pos pp e) high
  have ht : (n : ℝ)^2+2*n = (n : ℝ)^2*(1+2/(n : ℝ)) := by field_simp
  rw [ht, Real.log_mul (pow_ne_zero _ np.ne') (by positivity), Real.log_pow] at right
  rw [Real.log_pow, Real.log_pow] at left
  rw [Real.log_pow] at right
  have small := Real.log_le_sub_one_of_pos (show 0 < 1+2/(n : ℝ) by positivity)
  have nlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by linarith)
  have plog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le)
  have plog_half : (1 : ℝ)/2 ≤ Real.log p := by linarith [Real.log_two_gt_d9]
  have two : 2/(n : ℝ) ≤ 1/2 := (div_le_iff₀ np).mpr (by linarith)
  norm_num at left right
  have upper : (e : ℝ)*Real.log p ≤ 3*Real.log n := by
    linarith [Real.log_two_gt_d9]
  exact ⟨by linarith, by linarith, by
    linarith [mul_le_mul_of_nonneg_left plog_half (Nat.cast_nonneg e)]⟩

private theorem count_of_four_excluded
    (h : ∃ N : ℕ, ∀ n ≥ N, ∀ p e : Fin 4 → ℕ, Function.Injective e →
      (∀ i, (p i).Prime ∧ (e i).Prime ∧ Real.log n < (e i : ℝ)^3 ∧
        (p i)^(e i) ∈ Finset.Ioc (n^2) (n^2+2*n)) → False) :
    by
      classical
      exact
        ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, 3≤N ∧ ∀ n≥N,
          (∀ m ∈ Finset.Ioc (n^2) (n^2+2*n), ¬m.Prime) →
          (((Finset.Icc n (2*n)).filter (fun r =>
            r.Prime ∧ ∃ p e : ℕ, p.Prime ∧ e.Prime ∧ Real.log n < (e : ℝ)^3 ∧
              p^e ∈ Finset.Ioc (n^2) (n^2+2*n) ∧ 18480*r ∣ p^e-1)).card : ℝ)
            ≤ C*(Real.log n)^(1/3 : ℝ) := by
  classical
  obtain ⟨N, hexclude⟩ := h
  refine ⟨3, by norm_num, max N 16, by omega, ?_⟩
  intro n hn _
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  let W := (Ioc (n^2) (n^2+2*n)).filter (fun m =>
    ∃ p e : ℕ, p.Prime ∧ e.Prime ∧ Real.log n < (e : ℝ)^3 ∧ p^e = m)
  have subset_window {m : ℕ} (hm : m ∈ W) : m ∈ Ioc (n^2) (n^2+2*n) :=
    (mem_filter.mp hm).1
  have cardW : W.card ≤ 3 := by
    by_contra! many
    obtain ⟨S, hSW, hS⟩ := exists_subset_card_eq (show 4 ≤ W.card by omega)
    let f : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
    have hw (i : Fin 4) : (f i : ℕ) ∈ W := hSW (f i).property
    have witnesses (i : Fin 4) : ∃ p e : ℕ, p.Prime ∧ e.Prime ∧
        Real.log n < (e : ℝ)^3 ∧ p^e = (f i : ℕ) := (mem_filter.mp (hw i)).2
    choose p e hpe hpr hhigh hpow using witnesses
    have inWindow (i : Fin 4) : (p i)^(e i) ∈ Ioc (n^2) (n^2+2*n) := by
      rw [hpow i]
      exact subset_window (hw i)
    have inSquareWindow (i : Fin 4) : (p i)^(e i) ∈ Ioo (n^2) ((n+1)^2) := by
      obtain ⟨lo, hi⟩ := mem_Ioc.mp (inWindow i)
      exact mem_Ioo.mpr ⟨lo, by nlinarith⟩
    have he_inj : Function.Injective e := by
      intro i j hij
      have right := inSquareWindow j
      rw [← hij] at right
      have hpij := LegendreTheta.fixed_exponent_unique (hpr i).two_le (inSquareWindow i) right
      apply f.injective
      apply Subtype.ext
      rw [← hpow i, ← hpow j, hpij, hij]
    exact hexclude n ((le_max_left _ _).trans hn) p e he_inj
      (fun i => ⟨hpe i, hpr i, hhigh i, inWindow i⟩)
  apply le_trans (b := (3 : ℝ))
  · apply Nat.cast_le.mpr
    apply le_trans _ cardW
    apply LegendreTheta.exceptional_card_le_witnesses (n := n) (by omega)
    · intro r hr
      exact ⟨(mem_filter.mp hr).2.1, (mem_Icc.mp (mem_filter.mp hr).1).1⟩
    · exact fun _ hm => subset_window hm
    · intro r hr
      obtain ⟨p, e, hp, he, hlog, hwindow, hdvd⟩ := (mem_filter.mp hr).2.2
      exact ⟨p^e, mem_filter.mpr ⟨hwindow, p, e, hp, he, hlog, rfl⟩, hdvd⟩
  · have hlog : 1 ≤ Real.log (n : ℝ) :=
      Laurent.one_le_log_of_four_le (by exact_mod_cast (show 4 ≤ n by omega))
    have hroot := Real.one_le_rpow hlog (by norm_num : (0 : ℝ) ≤ 1/3)
    linarith

end LegendreHighPowers

open Filter
open scoped Asymptotics BigOperators

namespace LegendreHighPowers

private theorem parameter_affine_log_bound (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ x ≥ T, 0 ≤ x → a + b * Real.log x ≤ ε * x := by
  have h : (fun x : ℝ => a + b * Real.log x) =o[atTop] id :=
    (Asymptotics.isLittleO_const_id_atTop a).add
      (Real.isLittleO_log_id_atTop.const_mul_left b)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp h hε)
  refine ⟨T, fun x hx hx0 => ?_⟩
  have hTx := hT x hx
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx0] at hTx
  exact (le_abs_self _).trans hTx

theorem parameter_budget : ∃ N : ℕ, 16 ≤ N ∧ ∀ n ≥ N, ∃ u : ℕ, 2 ≤ u ∧
    ∀ e : Fin 4 → ℕ, (∀ i, Real.log n < (e i : ℝ)^3) →
      (∀ i, (e i : ℝ) ≤ 6 * Real.log n) →
      (let R := u^8
       let L := u
       let K := u^31
       let v := K*L
       let c (i : Fin 4) := ∏ j ∈ Finset.univ.erase i, e j
       let X : ℝ := ((R+L : ℕ):ℝ) * ∑ i, (c i : ℝ)
       let lam : ℝ := 2 * Real.log n / ((∏ i, e i : ℕ):ℝ)
       let δ : ℝ := (L:ℝ) * (R+L : ℕ) * 8 / (n:ℝ)
       R ≤ (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty e ∧
         2*δ ≤ (1/2 : ℝ)^v ∧
         (K:ℝ)*Real.log (2*X) + (L:ℝ)*lam*(2*X) + Real.log (2*(v:ℝ)) <
           (Real.log 2) * (((v-1:ℕ):ℝ))/2) := by
  classical
  let D : ℝ := 2^33
  let C : ℝ := 6 * D
  let A : ℝ := 16 * C^3
  let B : ℝ := 32 * D
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨T, hT⟩ := parameter_affine_log_bound (Real.log A + B + Real.log 2) 139
    (show 0 < Real.log 2 / 8 by positivity)
  obtain ⟨U₀, hU₀⟩ := exists_nat_ge T
  let U := max 64 U₀
  have hU64 : 64 ≤ U := le_max_left _ _
  have hTU : T ≤ (U : ℝ) := hU₀.trans (by exact_mod_cast (le_max_right 64 U₀))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp ((U : ℝ)^33))
  refine ⟨max 16 N₀, le_max_left _ _, ?_⟩
  intro n hn
  have hn16 : 16 ≤ n := (le_max_left 16 N₀).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let t := Real.log (n : ℝ)
  have hUt : (U : ℝ)^33 ≤ t := (Real.le_log_iff_exp_le hn0).2 <|
    hN₀.trans (by exact_mod_cast ((le_max_right 16 N₀).trans hn))
  -- The predecessor of the first power above t gives the desired window.
  have hex : ∃ m : ℕ, t < (m : ℝ)^33 := by
    obtain ⟨m, hm⟩ := exists_nat_ge (max 2 (t + 1))
    have hm1 : 1 ≤ (m : ℝ) := by linarith [(le_max_left (2 : ℝ) (t + 1)).trans hm]
    have ht' : t < (m : ℝ) := by linarith [(le_max_right (2 : ℝ) (t + 1)).trans hm]
    exact ⟨m, ht'.trans_le (by simpa using pow_le_pow_right₀ hm1 (by decide : 1 ≤ 33))⟩
  let m := Nat.find hex
  have hm : t < (m : ℝ)^33 := Nat.find_spec hex
  have hUm : U < m := by
    by_contra! hmU
    have hpow : (m : ℝ)^33 ≤ (U : ℝ)^33 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmU) _
    exact (not_lt_of_ge (hpow.trans hUt)) hm
  let u := m - 1
  have hus : u + 1 = m := by dsimp [u]; omega
  have hUu : U ≤ u := by omega
  have hu64 : 64 ≤ u := hU64.trans hUu
  have hu2 : 2 ≤ u := by omega
  let w : ℝ := u
  have hw64 : 64 ≤ w := by
    change (64 : ℝ) ≤ (u : ℝ)
    exact_mod_cast hu64
  have hw2 : 2 ≤ w := le_trans (by norm_num) hw64
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hwt : w^33 ≤ t := le_of_not_gt (Nat.find_min hex (show u < m by omega))
  have ht0 : 0 < t := (pow_pos hw0 _).trans_le hwt
  have htD : t ≤ D * w^33 := by
    have hupper : t < (w + 1)^33 := by
      have hc : (m : ℝ) = w + 1 := by
        change (m : ℝ) = (u : ℝ) + 1
        exact_mod_cast hus.symm
      rw [hc] at hm
      exact hm
    calc
      t ≤ (w + 1)^33 := hupper.le
      _ ≤ (2*w)^33 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = D * w^33 := mul_pow _ _ _
  refine ⟨u, hu2, ?_⟩
  intro e helo hehi
  dsimp only
  let c (i : Fin 4) : ℕ := ∏ j ∈ Finset.univ.erase i, e j
  let S : ℝ := (u^8 + u : ℕ)
  let M : ℝ := (∏ i, e i : ℕ)
  let X : ℝ := S * ∑ i, (c i : ℝ)
  let v : ℕ := u^31 * u
  have hew (i : Fin 4) : w^11 < (e i : ℝ) := by
    by_contra! h
    have hcube := pow_le_pow_left₀ (Nat.cast_nonneg (e i)) h 3
    have heq : (w^11)^3 = w^33 := by rw [← pow_mul]
    rw [heq] at hcube
    exact ((helo i).trans_le (hcube.trans hwt)).false
  have he0 (i : Fin 4) : (0 : ℝ) < e i := (pow_pos hw0 _).trans (hew i)
  have heC (i : Fin 4) : (e i : ℝ) ≤ C * w^33 :=
    (hehi i).trans (by dsimp [C]; linarith)
  have hc0 (i : Fin 4) : 0 < (c i : ℝ) := by
    dsimp [c]
    rw [Nat.cast_prod]
    exact Finset.prod_pos fun j _ => he0 j
  have hM : 0 < M := by
    dsimp [M]
    rw [Nat.cast_prod]
    exact Finset.prod_pos fun i _ => he0 i
  have hS : S = w^8 + w := by simp [S, w]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hSle : S ≤ 2 * w^8 := by
    have hw8 : w ≤ w^8 := by simpa using pow_le_pow_right₀ hw1 (by decide : 1 ≤ 8)
    rw [hS]
    linarith
  have hv : (v : ℝ) = w^32 := by
    simp only [v, Nat.cast_mul, Nat.cast_pow]
    change w^31 * w = w^32
    exact (pow_succ w 31).symm
  have hv2 : (2 : ℝ) ≤ (v : ℝ) := by
    rw [hv]
    have hw32 : w ≤ w^32 := by simpa using pow_le_pow_right₀ hw1 (by decide : 1 ≤ 32)
    linarith
  have hv1n : 1 ≤ v := by exact_mod_cast (show (1 : ℝ) ≤ v by linarith)
  simp only [Nat.cast_pow]
  change u^8 ≤ Finset.univ.inf' Finset.univ_nonempty e ∧
    2 * (w * S * 8 / (n : ℝ)) ≤ (1/2 : ℝ)^v ∧
    w^31 * Real.log (2*X) + w * (2*t/M) * (2*X) + Real.log (2*(v:ℝ)) <
      Real.log 2 * ((v-1:ℕ):ℝ)/2
  constructor
  · apply (Finset.le_inf'_iff Finset.univ_nonempty e).mpr
    intro i _
    have h8 := pow_le_pow_right₀ hw1 (by decide : 8 ≤ 11)
    have hei : (u : ℝ)^8 ≤ (e i : ℝ) := h8.trans (hew i).le
    exact_mod_cast hei
  constructor
  · have h29 : (32 : ℝ) * w^9 / (n : ℝ) > 0 := by positivity
    have hhalf : (0 : ℝ) < (1/2 : ℝ)^v := by positivity
    have hpert : (32 : ℝ) * w^9 / (n : ℝ) ≤ (1/2 : ℝ)^v := by
      apply (Real.log_le_log_iff h29 hhalf).mp
      rw [Real.log_div (by positivity) hn0.ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one,
        zero_sub, hv]
      have hlogw : Real.log w ≤ w := (Real.log_le_sub_one_of_pos hw0).trans (by linarith)
      have hlog32 : Real.log 32 ≤ 32 :=
        (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 32 by norm_num)).trans (by norm_num)
      have hlog2le : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at h
        exact h
      have hw32 : 10 * w ≤ w^32 := by
        have hsq : 10 * w ≤ w^2 := by nlinarith [mul_nonneg (show 0 ≤ w - 10 by linarith) hw0.le]
        exact hsq.trans (pow_le_pow_right₀ hw1 (by decide : 2 ≤ 32))
      have hdouble : 2 * w^32 ≤ w^33 := by
        rw [mul_comm 2, pow_succ w 32]
        exact mul_le_mul_of_nonneg_left hw2 (pow_nonneg hw0.le _)
      have hlogmul := mul_le_mul_of_nonneg_left hlog2le (show 0 ≤ w^32 by positivity)
      change Real.log 32 + (9 : ℝ) * Real.log w - t ≤ w^32 * -Real.log 2
      linarith
    have hnum : 2 * (w * S * 8 / (n : ℝ)) ≤ 32 * w^9 / (n : ℝ) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn0.le
      calc
        2 * (w * S * 8) ≤ 2 * (w * (2*w^8) * 8) := by gcongr
        _ = 32 * w^9 := by ring
    exact hnum.trans hpert
  -- Bound the scale of the rows and cancel one exponent in each product ratio.
  have hcC (i : Fin 4) : (c i : ℝ) ≤ (C * w^33)^3 := by
    have hcard : (Finset.univ.erase i).card = 3 := by simp [Finset.card_erase_of_mem]
    calc
      (c i : ℝ) = ∏ j ∈ Finset.univ.erase i, (e j : ℝ) := by simp [c]
      _ ≤ ∏ _j ∈ Finset.univ.erase i, (C * w^33) :=
        Finset.prod_le_prod₀ (fun j _ => (he0 j).le) (fun j _ => heC j)
      _ = (C * w^33)^3 := by rw [Finset.prod_const, hcard]
  have hX0 : 0 < X := by
    apply mul_pos hS0
    exact Finset.sum_pos (fun i _ => hc0 i) Finset.univ_nonempty
  let P := (w^33)^3 * w^8
  have hXle : 2 * X ≤ A * P := by
    have hsum : ∑ i, (c i : ℝ) ≤ 4 * (C * w^33)^3 := by
      calc
        ∑ i, (c i : ℝ) ≤ ∑ _i : Fin 4, (C * w^33)^3 :=
          Finset.sum_le_sum (fun i _ => hcC i)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      2 * X ≤ 2 * ((2*w^8) * (4 * (C * w^33)^3)) := by
        dsimp [X]
        gcongr
      _ = A * P := by dsimp [A, P]; ring
  have hlogX : Real.log (2*X) ≤ Real.log A + 107 * Real.log w := by
    have htwoX : 0 < 2 * X := mul_pos (by norm_num) hX0
    have hw33 : 0 < w^33 := pow_pos hw0 33
    have hw8 : 0 < w^8 := pow_pos hw0 8
    have hP : 0 < P := mul_pos (pow_pos hw33 3) hw8
    calc
      Real.log (2*X) ≤ Real.log (A * P) := Real.log_le_log htwoX hXle
      _ = Real.log A + 107 * Real.log w := by
        rw [Real.log_mul hA.ne' hP.ne']
        dsimp [P]
        rw [Real.log_mul (pow_pos hw33 3).ne' hw8.ne']
        simp only [Real.log_pow, Nat.cast_ofNat]
        ring
  have hratio : (∑ i, (c i : ℝ)) / M ≤ 4 / w^11 := by
    apply (div_le_div_iff₀ hM (pow_pos hw0 _)).2
    rw [Finset.sum_mul]
    calc
      ∑ i, (c i : ℝ) * w^11 ≤ ∑ _i : Fin 4, M := by
        apply Finset.sum_le_sum
        intro i _
        have hprod : (c i : ℝ) * (e i : ℝ) = M := by
          have hprodNat : c i * e i = ∏ j, e j :=
            Finset.prod_erase_mul Finset.univ e (Finset.mem_univ i)
          simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k : ℝ)) hprodNat
        rw [← hprod]
        exact mul_le_mul_of_nonneg_left (hew i).le (hc0 i).le
      _ = 4 * M := by simp [Finset.sum_const, nsmul_eq_mul]
  have hlamX : (2*t/M) * (2*X) ≤ B * w^30 := by
    calc
      (2*t/M) * (2*X) = 4*t*S * ((∑ i, (c i : ℝ)) / M) := by dsimp [X]; ring
      _ ≤ 4*(D*w^33)*(2*w^8) * (4/w^11) := by
        have hratio0 : 0 ≤ (∑ i, (c i : ℝ)) / M :=
          div_nonneg (Finset.sum_nonneg fun i _ => (hc0 i).le) hM.le
        have hleft : 4*t*S ≤ 4*(D*w^33)*(2*w^8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htD (by norm_num)) hSle hS0.le
            (mul_nonneg (by norm_num) (mul_nonneg hD.le (pow_nonneg hw0.le _)))
        exact mul_le_mul hleft hratio hratio0
          (mul_nonneg (mul_nonneg (by norm_num)
            (mul_nonneg hD.le (pow_nonneg hw0.le _))) (mul_nonneg (by norm_num) (pow_nonneg hw0.le _)))
      _ = B*w^30 := by
        dsimp [B]
        field_simp [hw0.ne']
        <;> ring
  have hlogv : Real.log (2*(v:ℝ)) = Real.log 2 + 32 * Real.log w := by
    rw [hv, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_pos hw0 32).ne',
      Real.log_pow, Nat.cast_ofNat]
  have hlogv0 : 0 ≤ Real.log 2 + 32 * Real.log w := by
    linarith [Real.log_nonneg hw1]
  have hw31 : 1 ≤ w^31 := one_le_pow₀ hw1
  have hUw : (U : ℝ) ≤ w := by
    change (U : ℝ) ≤ (u : ℝ)
    exact_mod_cast hUu
  have hT' := hT w (hTU.trans hUw) hw0.le
  have hscaled := mul_le_mul_of_nonneg_left hT' (show 0 ≤ w^31 by positivity)
  have hrhs : Real.log 2 / 4 * w^32 ≤ Real.log 2 * ((v-1:ℕ):ℝ)/2 := by
    rw [Nat.cast_sub hv1n, Nat.cast_one, hv]
    rw [hv] at hv2
    have hhalf : w^32 / 2 ≤ w^32 - 1 := by linarith only [hv2]
    have hmul := mul_le_mul_of_nonneg_left hhalf hlog2.le
    linarith only [hmul]
  calc
    _ ≤ w^31 * (Real.log A + 107 * Real.log w) + w * (B * w^30) +
        w^31 * (Real.log 2 + 32 * Real.log w) := by
      rw [mul_assoc w, hlogv]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hlogX (pow_nonneg hw0.le _))
          (mul_le_mul_of_nonneg_left hlamX hw0.le))
        (le_mul_of_one_le_left hlogv0 hw31)
    _ = w^31 * (Real.log A + B + Real.log 2 + 139 * Real.log w) := by ring
    _ ≤ w^31 * (Real.log 2 / 8 * w) := hscaled
    _ = Real.log 2 / 8 * w^32 := by ring
    _ < Real.log 2 / 4 * w^32 := by
      exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hw0 _)
    _ ≤ _ := hrhs

end LegendreHighPowers

namespace LegendreHighPowers

open Finset Matrix

private theorem coefficient_injective {R : ℕ} {e : Fin 4 → ℕ}
    (he : ∀ i, (e i).Prime) (heinj : Function.Injective e) (hR : ∀ i, R ≤ e i) :
    Function.Injective (gridZ (fun i => ∏ j ∈ univ.erase i, e j) (S := R)) := by
  let c (i : Fin 4) := ∏ j ∈ univ.erase i, e j
  intro g g' h
  funext i
  apply Fin.ext
  have hc : (e i).Coprime (c i) := (he i).coprime_iff_not_dvd.mpr <| by
    apply (Nat.prime_iff.mp (he i)).not_dvd_finsetProd
    intro j hj hd
    exact (mem_erase.mp hj).1 ((heinj ((Nat.prime_dvd_prime_iff_eq (he i) (he j)).mp hd)).symm)
  have hzero (f : Fin 4 → Fin R) : e i ∣ ∑ j ∈ univ.erase i, c j * (f j).val := by
    apply dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem e (by simp [(mem_erase.mp hj).1.symm])) _
  change ∑ j, c j * (g j).val = ∑ j, c j * (g' j).val at h
  have hg := sum_erase_add univ (fun j => c j * (g j).val) (mem_univ i)
  have hg' := sum_erase_add univ (fun j => c j * (g' j).val) (mem_univ i)
  have hz (f : Fin 4 → Fin R) : Nat.ModEq (e i) (∑ j ∈ univ.erase i, c j * (f j).val) 0 := by
    exact (Nat.modEq_zero_iff_dvd.mpr (hzero f))
  have heq : Nat.ModEq (e i) (c i * (g i).val) (c i * (g' i).val) := by
    have h₁ := (hz g).add (Nat.ModEq.refl (c i * (g i).val))
    have h₂ := (hz g').add (Nat.ModEq.refl (c i * (g' i).val))
    rw [hg, zero_add] at h₁
    rw [hg', zero_add] at h₂
    rw [h] at h₁
    exact h₁.symm.trans h₂
  have heq' := heq.cancel_left_of_coprime hc
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ((g i).isLt.trans_le (hR i)),
    Nat.mod_eq_of_lt ((g' i).isLt.trans_le (hR i))] using heq'

private theorem incompatible_grid {n R L K : ℕ} {p e : Fin 4 → ℕ}
    (hn : 16 ≤ n) (hK : 0 < K) (hL : 0 < L) (heinj : Function.Injective e)
    (hw : ∀ i, (p i).Prime ∧ (e i).Prime ∧
      (p i)^(e i) ∈ Ioc (n^2) (n^2+2*n))
    (hR : ∀ i, R ≤ e i) (hsize : (K - 1) * L < R^4)
    (hbudgets :
      let c (i : Fin 4) := ∏ j ∈ univ.erase i, e j
      let X : ℝ := ((R + L : ℕ) : ℝ) * ∑ i, (c i : ℝ)
      let lambda : ℝ := 2 * Real.log n / ((∏ i, e i : ℕ) : ℝ)
      let delta : ℝ := (L : ℝ) * ((R + L : ℕ) : ℝ) * 8 / (n : ℝ)
      2 * delta ≤ (1 / 2 : ℝ) ^ (K * L) ∧
        (K : ℝ) * Real.log (2 * X) + (L : ℝ) * lambda * (2 * X) +
          Real.log (2 * ((K * L : ℕ) : ℝ)) <
            Real.log 2 * ((K * L - 1 : ℕ) : ℝ) / 2) : False := by
  let c (i : Fin 4) := ∏ j ∈ univ.erase i, e j
  let M : ℕ := ∏ i, e i
  let v := K * L
  let X : ℝ := ((R + L : ℕ) : ℝ) * ∑ i, (c i : ℝ)
  let lambda : ℝ := 2 * Real.log n / (M : ℝ)
  let delta : ℝ := (L : ℝ) * ((R + L : ℕ) : ℝ) * 8 / (n : ℝ)
  have hM : 0 < M := prod_pos fun i _ => (hw i).2.1.pos
  have hc (i : Fin 4) : c i * e i = M := prod_erase_mul _ _ (mem_univ i)
  have hcpos (i : Fin 4) : 0 < c i := prod_pos fun j _ => (hw j).2.1.pos
  have hp (i : Fin 4) : 1 < p i := (hw i).1.one_lt
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlambda : 0 ≤ lambda := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n)) (Nat.cast_nonneg _)
  have hX : 1 ≤ X := by
    have hs : 1 ≤ ∑ i, c i := (hcpos 0).trans_le <|
      single_le_sum (f := c) (fun j _ => Nat.zero_le _) (mem_univ (0 : Fin 4))
    have hm : 1 ≤ (R + L) * ∑ i, c i :=
      one_le_mul_of_one_le_of_one_le (by omega) hs
    have hmR : (1 : ℝ) ≤ (((R + L) * ∑ i, c i : ℕ) : ℝ) := by exact_mod_cast hm
    simpa only [X, Nat.cast_mul, Nat.cast_sum] using hmR
  obtain ⟨row, col, hminor⟩ := grid_minor hp
    (coefficient_injective (fun i => (hw i).2.1) heinj hR) hsize
  let z (j : Fin v) : ℂ := gridZ c (col j)
  have hz (j : Fin v) : ‖z j‖ ≤ X := by
    rw [show ‖z j‖ = (gridZ c (col j) : ℝ) from Complex.norm_natCast _]
    simp only [gridZ, Nat.cast_sum, Nat.cast_mul, X, mul_sum]
    exact sum_le_sum fun i _ => by
      have h : (((col j i).val : ℕ) : ℝ) ≤ ((R+L : ℕ) : ℝ) := by exact_mod_cast (col j i).isLt.le
      rw [mul_comm ((R+L : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  let d (i : Fin 4) : ℝ := Real.log (p i) - lambda * (c i : ℝ)
  have hde (i : Fin 4) : (e i : ℝ) * d i = (e i : ℝ) * Real.log (p i) - 2 * Real.log n := by
    have heq : (c i : ℝ) * (e i : ℝ) = (M : ℝ) := by exact_mod_cast hc i
    have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    dsimp [d, lambda]
    rw [mul_sub]
    congr 1
    calc
      (e i : ℝ) * (2 * Real.log n / (M : ℝ) * (c i : ℝ)) =
          (2 * Real.log n / (M : ℝ)) * ((c i : ℝ) * (e i : ℝ)) := by ring
      _ = 2 * Real.log n := by rw [heq, div_mul_cancel₀ _ hm]
  have hd (i : Fin 4) : 0 ≤ d i ∧ d i ≤ 2 / (n : ℝ) := by
    have he : (1 : ℝ) ≤ e i := by exact_mod_cast (hw i).2.1.pos
    obtain ⟨hlo, hhi, _⟩ := window_log hn (hw i).1 (hw i).2.2
    rw [← hde i] at hlo hhi
    have hd0 : 0 ≤ d i := nonneg_of_mul_nonneg_right hlo (by linarith)
    exact ⟨hd0, (le_mul_of_one_le_left hd0 he).trans hhi⟩
  let a (j : Fin v) : ℝ := ∑ i, ((col j i).val : ℝ) * d i
  have ha (j : Fin v) : 0 ≤ a j ∧ a j ≤ ((R+L : ℕ) : ℝ) * 8 / (n : ℝ) := by
    refine ⟨sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hd i).1), ?_⟩
    have hac : a j ≤ ∑ _i : Fin 4, ((R+L : ℕ) : ℝ) * (2 / (n : ℝ)) :=
      sum_le_sum fun i _ => mul_le_mul
        (by exact_mod_cast (col j i).isLt.le) (hd i).2 (hd i).1 (Nat.cast_nonneg _)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      hac.trans_eq (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; ring)
  let E : Matrix (Fin v) (Fin v) ℂ := of fun i j => (((row i).2.val : ℝ) * a j : ℝ)
  have hE (i j : Fin v) : ‖E i j‖ ≤ delta := by
    have hi : ((row i).2.val : ℝ) ≤ L := by exact_mod_cast (row i).2.isLt.le
    rw [show E i j = ((((row i).2.val : ℝ) * a j : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha j).1)]
    exact (mul_le_mul hi (ha j).2 (ha j).1 (Nat.cast_nonneg _)).trans_eq (by dsimp [delta]; ring)
  rcases hbudgets with ⟨hpert, hbudget⟩
  have hsmall := small_determinant (Nat.mul_pos hK hL) hX hlambda
    (show 0 ≤ delta from by dsimp [delta]; positivity) hpert hbudget row z hz E hE
  let A : Matrix (Fin v) (Fin v) ℤ := of fun i j =>
    (gridZ c (col j) : ℤ) ^ (row i).1.val * (gridY p (col j) : ℤ) ^ (row i).2.val
  have hA (i j : Fin v) : ((A i j : ℤ) : ℂ) = (z j) ^ (row i).1.val *
      Complex.exp (((row i).2.val : ℂ) * (lambda : ℂ) * z j) * Complex.exp (E i j) := by
    have hlogs : Real.log (gridY p (col j) : ℝ) = ∑ k, ((col j k).val : ℝ) * Real.log (p k) := by
      simp only [gridY, Nat.cast_prod, Nat.cast_pow]
      rw [Real.log_prod (fun k _ => pow_ne_zero _ (by exact_mod_cast (hw k).1.ne_zero))]
      simp_rw [Real.log_pow]
    have hreal : lambda * (gridZ c (col j) : ℝ) + a j = Real.log (gridY p (col j) : ℝ) := by
      rw [hlogs]
      simp only [gridZ, Nat.cast_sum, Nat.cast_mul, a, d, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      ring
    have hY : 0 < (gridY p (col j) : ℝ) := by
      exact_mod_cast (show 0 < gridY p (col j) from prod_pos fun k _ =>
        Nat.pow_pos (hw k).1.pos)
    have hexp : (Complex.exp (((row i).2.val : ℂ) * (lambda : ℂ) * z j) *
        Complex.exp (E i j)) = (gridY p (col j) : ℂ) ^ (row i).2.val := by
      rw [← Complex.exp_add]
      have hh : ((row i).2.val : ℂ) * (lambda : ℂ) * z j + E i j =
          (((row i).2.val : ℝ) * Real.log (gridY p (col j) : ℝ) : ℝ) := by
        rw [← hreal]
        simp only [E, of_apply, z, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast]
        ring
      rw [hh, ← Complex.ofReal_exp, Real.exp_nat_mul, Real.exp_log hY]
      simp
    rw [mul_assoc, hexp]
    simp [A, z]
  have hdet_eq : ((det A : ℤ) : ℂ) = det (of fun i j => (z j) ^ (row i).1.val *
      Complex.exp (((row i).2.val : ℂ) * (lambda : ℂ) * z j) * Complex.exp (E i j)) := by
    rw [show ((det A : ℤ) : ℂ) = (Int.castRingHom ℂ) (det A) from rfl, RingHom.map_det]
    congr 1
    ext i j
    exact hA i j
  rw [← hdet_eq, Complex.norm_intCast, ← Int.cast_abs] at hsmall
  have habs : (1 : ℤ) ≤ |det A| := by
    have := abs_pos.mpr (show det A ≠ 0 from hminor)
    omega
  exact (not_lt_of_ge (by exact_mod_cast habs : (1 : ℝ) ≤ (|det A| : ℤ))) hsmall

end LegendreHighPowers

namespace LegendreHighPowers

private theorem four_excluded :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p e : Fin 4 → ℕ, Function.Injective e →
      (∀ i, (p i).Prime ∧ (e i).Prime ∧ Real.log n < (e i : ℝ)^3 ∧
        (p i)^(e i) ∈ Finset.Ioc (n^2) (n^2+2*n)) → False := by
  obtain ⟨N, hN, hpar⟩ := parameter_budget
  refine ⟨N, ?_⟩
  intro n hn p e hinj hw
  have hn16 := hN.trans hn
  obtain ⟨u, hu, h⟩ := hpar n hn
  have hlarge i := (hw i).2.2.1
  have hupper i := (window_log hn16 (hw i).1 (hw i).2.2.2).2.2
  obtain ⟨hR, hb⟩ := h e hlarge hupper
  have hRu : ∀ i, u^8 ≤ e i := fun i =>
    hR.trans (Finset.inf'_le e (Finset.mem_univ i))
  have hK : 0 < u^31 := Nat.pow_pos (by omega)
  have hL : 0 < u := by omega
  have hsize : (u^31-1) * u < (u^8)^4 := by
    calc
      _ < u^31 * u := Nat.mul_lt_mul_of_pos_right (by omega) hL
      _ = _ := by rw [← pow_succ, ← pow_mul]
  exact incompatible_grid hn16 hK hL hinj (fun i => ⟨(hw i).1, (hw i).2.1, (hw i).2.2.2⟩)
    hRu hsize hb

end LegendreHighPowers

private theorem high_prime_exponent_bound :
by
  classical
  exact
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, 3≤N ∧ ∀ n≥N,
      (∀ m ∈ Finset.Ioc (n^2) (n^2+2*n), ¬m.Prime) →
      (((Finset.Icc n (2*n)).filter (fun r =>
        r.Prime ∧ ∃ p e : ℕ, p.Prime ∧ e.Prime ∧ Real.log n < (e : ℝ)^3 ∧
          p^e ∈ Finset.Ioc (n^2) (n^2+2*n) ∧ 18480*r ∣ p^e-1)).card : ℝ)
        ≤ C*(Real.log n)^(1/3 : ℝ) := by
  exact LegendreHighPowers.count_of_four_excluded LegendreHighPowers.four_excluded

namespace LegendreCubicLog

open Finset Filter Classical

private lemma witness_of_exceptional {n r d : ℕ} (hn : 3 ≤ n)
    (hempty : ∀ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n), ¬ m.Prime)
    (hr : r.Prime)
    (hloss :
      -(n * (LegendreThetaTriangle.remainder (LegendreTheta.residueWeight (18480 * r) d)
          (Nat.totient (18480 * r)) ((n : ℝ) ^ 2)) -
        (2 * (n : ℝ) + 1) * LegendreThetaTriangle.remainder (LegendreTheta.residueWeight (18480 * r) d)
          (Nat.totient (18480 * r)) ((n : ℝ) * (n + 1 : ℕ)) +
        ((n : ℝ) + 1) * LegendreThetaTriangle.remainder (LegendreTheta.residueWeight (18480 * r) d)
          (Nat.totient (18480 * r)) (((n : ℝ) + 1) ^ 2)) <
        Real.log (1 + 1 / (n : ℝ)) / (Nat.totient (18480 * r) : ℝ)) :
    ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p ^ e ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) ∧
      18480 * r ∣ p ^ e - 1 := by
  let q := 18480 * r
  have hr0 : 0 < r := hr.pos
  have hloss' : -LegendreThetaTriangle.delta
      (LegendreThetaTriangle.remainder (LegendreTheta.residueWeight q d) (Nat.totient q)) n <
      Real.log (1 + 1 / (n : ℝ)) / (Nat.totient q : ℝ) := hloss
  obtain ⟨m, hm, hweight⟩ : ∃ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n),
      LegendreTheta.residueWeight q d m ≠ 0 := by
    by_contra! hzero
    rw [LegendreThetaTriangle.delta_remainder_eq_of_window_zero _ (by omega) hzero, neg_neg] at hloss'
    exact lt_irrefl _ hloss'
  by_cases hmod : m % q = 1
  · have hv : ArithmeticFunction.vonMangoldt m ≠ 0 := by
      intro hz
      simp [LegendreTheta.residueWeight, hmod, hz] at hweight
    have hpp : IsPrimePow m := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv
    obtain ⟨p, e, hp, hepos, hpe⟩ := (isPrimePow_nat_iff m).mp hpp
    have hnp : ¬ m.Prime := hempty m hm
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      rw [he1, pow_one] at hpe
      exact hnp (hpe ▸ hp)
    have hdvd : q ∣ m - 1 := by
      apply Nat.ModEq.dvd' (a := 1) (b := m)
      change 1 % q = m % q
      rw [hmod, Nat.mod_eq_of_lt (show 1 < q by dsimp [q]; omega)]
    exact ⟨p, e, hp, he2, hpe.symm ▸ hm, hpe.symm ▸ hdvd⟩
  · simp [LegendreTheta.residueWeight, hmod] at hweight

private lemma card_powers_with_exp_le (n B : ℕ) (hn : 1 ≤ n) :
    ((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter
      (fun m => ∃ a e : ℕ, 2 ≤ e ∧ e ≤ B ∧ a ^ e = m)).card ≤ B := by
  classical
  let W := (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter
    (fun m => ∃ a e : ℕ, 2 ≤ e ∧ e ≤ B ∧ a ^ e = m)
  let F : ℕ → Finset ℕ := fun e =>
    (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m => ∃ a : ℕ, a ^ e = m)
  have hsub : W ⊆ (Icc 2 B).biUnion F := by
    intro m hm
    rcases (mem_filter.mp hm) with ⟨hmI, a, e, he2, heB, hae⟩
    exact mem_biUnion.mpr ⟨e, mem_Icc.mpr ⟨he2, heB⟩, mem_filter.mpr ⟨hmI, a, hae⟩⟩
  have hcard1 : ∀ e ∈ Icc 2 B, (F e).card ≤ 1 := by
    intro e he
    have he2 : 2 ≤ e := (mem_Icc.mp he).1
    refine Finset.card_le_one.mpr ?_
    intro m₁ hm₁ m₂ hm₂
    rcases mem_filter.mp hm₁ with ⟨hm₁I, a₁, ha₁⟩
    rcases mem_filter.mp hm₂ with ⟨hm₂I, a₂, ha₂⟩
    have hlt_imp : ∀ {x y : ℕ}, x ^ e ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) →
        y ^ e ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) → x < y → False := by
      intro x y hx hy hxy
      have hge := LegendreTheta.next_power_ge_square he2 (mem_Ioc.mp hx).1 hxy
      have hle := (mem_Ioc.mp hy).2
      have : (n + 1) ^ 2 ≤ n ^ 2 + 2 * n := hge.trans hle
      nlinarith
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hlt
    · exact False.elim (hlt_imp (ha₁.symm ▸ hm₁I) (ha₂.symm ▸ hm₂I) hlt)
    · exact ha₁ ▸ ha₂ ▸ congrArg (· ^ e) heq
    · exact False.elim (hlt_imp (ha₂.symm ▸ hm₂I) (ha₁.symm ▸ hm₁I) hlt)
  calc W.card ≤ ((Icc 2 B).biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ Icc 2 B, (F e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Icc 2 B, 1 := Finset.sum_le_sum hcard1
    _ = (Icc 2 B).card := by simp
    _ ≤ B := by rw [Nat.card_Icc]; omega

private lemma baker_high_card_le_one :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      ((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter
        (fun m => ∃ p e : ℕ, p.Prime ∧
          A * Real.sqrt (Real.log n) * Real.log (Real.log n) < (e : ℝ) ∧ p ^ e = m)).card ≤ 1 := by
  classical
  obtain ⟨A, hA, param⟩ := LegendreThetaBaker.eventual_laurent_parameters (1 / 8) (by norm_num)
  have lim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨A, hA, ?_⟩
  filter_upwards [lim.eventually param, lim.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_ge_atTop (16 : ℕ)] with n spec log1 hn
  refine Finset.card_le_one.mpr ?_
  intro m₁ hm₁ m₂ hm₂
  rcases mem_filter.mp hm₁ with ⟨hm₁I, p, k, hp, high₁, hpk⟩
  rcases mem_filter.mp hm₂ with ⟨hm₂I, q, l, hq, high₂, hql⟩
  have hpkI : p ^ k ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) := hpk.symm ▸ hm₁I
  have hqlI : q ^ l ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) := hql.symm ▸ hm₂I
  have hp_eq_q : p = q := by
    let T := Real.log n
    have T0 : 0 < T := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    change 1 ≤ Real.log T at log1
    have cut0 : 0 ≤ A * Real.sqrt T * Real.log T :=
      mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by linarith)
    have kp : 0 < k := by exact_mod_cast (cut0.trans_lt high₁)
    have lp : 0 < l := by exact_mod_cast (cut0.trans_lt high₂)
    have pow_iff : p ^ k = q ^ l → p = q := by
      intro he
      have dv : p ∣ q ^ l := he ▸ dvd_pow_self _ (Nat.ne_of_gt kp)
      exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dv)
    obtain cop | he := LegendreTheta.coprime_or_equal_in_window (p := p) (q := q) kp
      (mem_Ioo.mpr ⟨(mem_Ioc.mp hpkI).1, by nlinarith [(mem_Ioc.mp hpkI).2]⟩)
      (mem_Ioo.mpr ⟨(mem_Ioc.mp hqlI).1, by nlinarith [(mem_Ioc.mp hqlI).2]⟩)
    · have win_log {v e : ℕ} (hv : v.Prime) (hlow : n ^ 2 < v ^ e) (hhi : v ^ e ≤ n ^ 2 + 2 * n) :
          2 * Real.log n ≤ (e : ℝ) * Real.log v ∧
            (e : ℝ) * Real.log v ≤ 2 * Real.log n + 2 / (n : ℝ) ∧
            (e : ℝ) * Real.log v ≤ 3 * Real.log n := by
        have nr : (16 : ℝ) ≤ n := by exact_mod_cast hn
        have np : (0 : ℝ) < n := by linarith
        have kpos : 0 < (v : ℝ) ^ e := pow_pos (by exact_mod_cast hv.pos) _
        have ll : (n : ℝ) ^ 2 ≤ (v : ℝ) ^ e := by exact_mod_cast hlow.le
        have hh : (v : ℝ) ^ e ≤ (n : ℝ) ^ 2 + 2 * n := by exact_mod_cast hhi
        have left := Real.log_le_log (pow_pos np 2) ll
        have right := Real.log_le_log kpos hh
        have ft : (n : ℝ) ^ 2 + 2 * n = (n : ℝ) ^ 2 * (1 + 2 / (n : ℝ)) := by field_simp
        rw [ft, Real.log_mul (pow_ne_zero _ np.ne') (by positivity), Real.log_pow] at right
        rw [Real.log_pow, Real.log_pow] at left
        rw [Real.log_pow] at right
        have small := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / (n : ℝ) by positivity)
        have el : Real.log (2 : ℝ) ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
        have two : 2 / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ np).mpr (by linarith)
        norm_num at left right
        exact ⟨left, by linarith, by linarith [Real.log_two_gt_d9]⟩
      have l₁ := win_log hp (mem_Ioc.mp hpkI).1 (mem_Ioc.mp hpkI).2
      have l₂ := win_log hq (mem_Ioc.mp hqlI).1 (mem_Ioc.mp hqlI).2
      have height {v e : ℕ} (hv : v.Prime) (H : (e : ℝ) * Real.log v ≤ 3 * T) :
          1 ≤ Real.log v + 1 ∧ (e : ℝ) * (Real.log v + 1) ≤ 12 * T := by
        have hlogv := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hv.two_le : (2 : ℝ) ≤ v)
        have hv₁ : 1 / 2 ≤ Real.log v := by linarith [Real.log_two_gt_d9]
        exact ⟨by linarith, by nlinarith only [H, T0,
          mul_le_mul_of_nonneg_left hv₁ (Nat.cast_nonneg e)]⟩
      let P := Real.log p + 1
      let Q := Real.log q + 1
      let J := ⌈3 + 2 * Real.log (2255 * P * Q * (max (k : ℝ) (l : ℝ) + 1))⌉₊
      let K := ⌈450 * (J : ℝ) * P * Q⌉₊
      have HP := height hp l₁.2.2
      have HQ := height hq l₂.2.2
      have hj := spec k l P Q HP.1 HQ.1 HP.2 HQ.2 high₁.le high₂.le
      change 1000 * (J : ℝ) * Q ≤ k ∧ (K : ℝ) * J ≤ 1 / 8 * T at hj
      have gap := Laurent.rational_window_bound (J := J) (K := K) hp.two_le hq.two_le lp cop
        (le_refl _) (le_refl _) rfl rfl hj.1
      have low := Real.log_lt_log (Real.exp_pos _) gap
      rw [Real.log_exp, Nat.cast_mul] at low
      have ub : |(k : ℝ) * Real.log p - (l : ℝ) * Real.log q| ≤ 2 / (n : ℝ) :=
        abs_le.mpr ⟨by linarith [l₁.1, l₂.2.1], by linarith [l₂.1, l₁.2.1]⟩
      have upper := Real.log_le_log ((Real.exp_pos _).trans gap) ub
      have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [Real.log_div (by norm_num) np.ne'] at upper
      have lt₄ := Real.log_lt_log (by norm_num : 0 < (2 : ℝ) ^ 2)
        (by exact_mod_cast (show 2 ^ 2 < n by omega) : (2 : ℝ) ^ 2 < n)
      rw [Real.log_pow] at lt₄
      norm_num at lt₄
      dsimp [T] at hj
      exfalso
      linarith [hj.2]
    · exact pow_iff he
  subst hp_eq_q
  have impossible {u v : ℕ} (hu : n ^ 2 < p ^ u) (hv : p ^ v ≤ n ^ 2 + 2 * n) (hlt : u < v) : False := by
    have H := Nat.pow_le_pow_right hp.pos (show u + 1 ≤ v by omega)
    rw [pow_succ] at H
    have hh := Nat.mul_le_mul_left (p ^ u) hp.two_le
    nlinarith [show n * 2 ≤ n * n from Nat.mul_le_mul_left n (by omega : 2 ≤ n)]
  rcases lt_trichotomy k l with hlt | heq | hlt
  · exact False.elim (impossible (mem_Ioc.mp hpkI).1 (mem_Ioc.mp hqlI).2 hlt)
  · rw [← hpk, ← hql, heq]
  · exact False.elim (impossible (mem_Ioc.mp hqlI).1 (mem_Ioc.mp hpkI).2 hlt)

private lemma baker_cut_le_rpow (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      A * Real.sqrt (Real.log n) * Real.log (Real.log n) ≤ (Real.log n) ^ (2 / 3 : ℝ) := by
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).bound
    (show (0 : ℝ) < A⁻¹ by positivity)
  have lim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually hlo, eventually_ge_atTop (3 : ℕ)] with n hbound hn
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) (h2.le.trans h3)
    simpa using h1
  have hTpos : 0 < Real.log (n : ℝ) := by linarith
  have hlogT_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog_ge1
  have hrpow_nn : 0 ≤ (Real.log (n : ℝ)) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hTpos.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogT_nn, abs_of_nonneg hrpow_nn] at hbound
  have hAlog : A * Real.log (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ (1 / 6 : ℝ) := by
    calc A * Real.log (Real.log (n : ℝ))
        ≤ A * (A⁻¹ * (Real.log (n : ℝ)) ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound hA.le
      _ = (Real.log (n : ℝ)) ^ (1 / 6 : ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
  calc A * Real.sqrt (Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ))
      = Real.sqrt (Real.log (n : ℝ)) * (A * Real.log (Real.log (n : ℝ))) := by ring
    _ ≤ Real.sqrt (Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hAlog hsqrt_nn
    _ = (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
    _ = (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hTpos]
        norm_num

theorem main_proof :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      (∀ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n), ¬ m.Prime) →
      (((Icc n (2 * n)).filter (fun r =>
        r.Prime ∧ ∃ d : ℕ, d.Prime ∧ d % (18480 * r) = (18480 * r) / 2 - 1 ∧
          -(n * (LegendreThetaTriangle.remainder (LegendreTheta.residueWeight (18480 * r) d)
              (Nat.totient (18480 * r)) ((n : ℝ) ^ 2)) -
            (2 * (n : ℝ) + 1) * LegendreThetaTriangle.remainder (LegendreTheta.residueWeight (18480 * r) d)
              (Nat.totient (18480 * r)) ((n : ℝ) * (n + 1 : ℕ)) +
            ((n : ℝ) + 1) * LegendreThetaTriangle.remainder (LegendreTheta.residueWeight (18480 * r) d)
              (Nat.totient (18480 * r)) (((n : ℝ) + 1) ^ 2)) <
            Real.log (1 + 1 / (n : ℝ)) / (Nat.totient (18480 * r) : ℝ))).card : ℝ)
        ≤ C * (Real.log n) ^ (1 / 3 : ℝ) := by
  classical
  obtain ⟨C_hi, hC_hi, N_hi, hN_hi3, h_hi⟩ := high_prime_exponent_bound
  obtain ⟨A, hA1, h_baker_ev⟩ := baker_high_card_le_one
  have hA0 : 0 < A := by linarith
  obtain ⟨N_baker, h_baker⟩ := eventually_atTop.mp h_baker_ev
  obtain ⟨N_cut, h_cut⟩ := eventually_atTop.mp (baker_cut_le_rpow A hA0)
  refine ⟨C_hi + 2, by linarith, max (max N_hi 16) (max N_baker N_cut),
    by omega, fun n hn hempty => ?_⟩
  have hn_hi : N_hi ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_baker : N_baker ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_cut : N_cut ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn3 : 3 ≤ n := by omega
  let B : ℕ := ⌊(Real.log n) ^ (1 / 3 : ℝ)⌋₊
  let W_small : Finset ℕ := (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter
    (fun m => ∃ a e : ℕ, 2 ≤ e ∧ e ≤ B ∧ a ^ e = m)
  let W_baker : Finset ℕ := (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter
    (fun m => ∃ p e : ℕ, p.Prime ∧
      A * Real.sqrt (Real.log n) * Real.log (Real.log n) < (e : ℝ) ∧ p ^ e = m)
  let E : Finset ℕ := (Icc n (2 * n)).filter (fun r =>
    r.Prime ∧ ∃ d : ℕ, d.Prime ∧ d % (18480 * r) = (18480 * r) / 2 - 1 ∧
      -(n * (LegendreThetaTriangle.remainder (LegendreTheta.residueWeight (18480 * r) d)
          (Nat.totient (18480 * r)) ((n : ℝ) ^ 2)) -
        (2 * (n : ℝ) + 1) * LegendreThetaTriangle.remainder (LegendreTheta.residueWeight (18480 * r) d)
          (Nat.totient (18480 * r)) ((n : ℝ) * (n + 1 : ℕ)) +
        ((n : ℝ) + 1) * LegendreThetaTriangle.remainder (LegendreTheta.residueWeight (18480 * r) d)
          (Nat.totient (18480 * r)) (((n : ℝ) + 1) ^ 2)) <
        Real.log (1 + 1 / (n : ℝ)) / (Nat.totient (18480 * r) : ℝ))
  let E₁ : Finset ℕ := (Icc n (2 * n)).filter (fun r =>
    r.Prime ∧ ∃ p e : ℕ, p.Prime ∧ e.Prime ∧ Real.log n < (e : ℝ) ^ 3 ∧
      p ^ e ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) ∧ 18480 * r ∣ p ^ e - 1)
  let E₂ : Finset ℕ := E.filter (fun r => ∃ m ∈ W_small, 18480 * r ∣ m - 1)
  let E₃ : Finset ℕ := E.filter (fun r => ∃ m ∈ W_baker, 18480 * r ∣ m - 1)
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have h2 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) (h2.le.trans h3)
    simpa using h1
  have hrpow_pos : 0 < (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hrpow_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := by simp
      _ ≤ (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hlog_ge1 (by norm_num)
  have hcover : E ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro r hr
    rcases mem_filter.mp hr with ⟨hrI, hrp, d, _, _, hloss⟩
    obtain ⟨p, e, hp, he2, hpeI, hdvd⟩ := witness_of_exceptional hn3 hempty hrp hloss
    by_cases hbak : A * Real.sqrt (Real.log n) * Real.log (Real.log n) < (e : ℝ)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hr, p ^ e,
        mem_filter.mpr ⟨hpeI, p, e, hp, hbak, rfl⟩, hdvd⟩))
    · have hcut_e : (e : ℝ) ≤ (Real.log n) ^ (2 / 3 : ℝ) :=
        (le_of_not_gt hbak).trans (h_cut n hn_cut)
      by_cases hpow3 : Real.log n < (e : ℝ) ^ 3
      · by_cases hep : e.Prime
        · exact mem_union_left _ (mem_filter.mpr ⟨hrI, hrp, p, e, hp, hep, hpow3, hpeI, hdvd⟩)
        · have he0 : e ≠ 0 := by omega
          let q := e.minFac
          have hq2 : 2 ≤ q := (Nat.minFac_prime (by omega : e ≠ 1)).two_le
          have hqdvd : q ∣ e := Nat.minFac_dvd e
          have hq2_le : q ^ 2 ≤ e := Nat.minFac_sq_le_self (by omega) hep
          have hqR_sq : (q : ℝ) ^ 2 ≤ ((Real.log (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 := by
            have h1 : (q : ℝ) ^ 2 ≤ (e : ℝ) := by exact_mod_cast hq2_le
            have h2 : ((Real.log (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              norm_num
            linarith
          have hq_le_rpow : (q : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) q, hrpow_pos.le]
          have hqB : q ≤ B := Nat.le_floor hq_le_rpow
          have hpow_eq : (p ^ (e / q)) ^ q = p ^ e := by
            rw [← pow_mul, Nat.div_mul_cancel hqdvd]
          exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hr, p ^ e,
            mem_filter.mpr ⟨hpeI, p ^ (e / q), q, hq2, hqB, hpow_eq⟩, hdvd⟩))
      · have he3_le : (e : ℝ) ^ 3 ≤ Real.log (n : ℝ) := le_of_not_gt hpow3
        have he_le_rpow : (e : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := by
          have h1 : ((e : ℝ) ^ 3) ^ (1 / 3 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg e) 3) he3_le (by norm_num)
          have h2 : ((e : ℝ) ^ 3) ^ (1 / 3 : ℝ) = (e : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg e)]
            norm_num
          linarith
        have heB : e ≤ B := Nat.le_floor he_le_rpow
        exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hr, p ^ e,
          mem_filter.mpr ⟨hpeI, p, e, he2, heB, rfl⟩, hdvd⟩))
  have hE_card : E.card ≤ E₁.card + E₂.card + E₃.card := by
    calc E.card ≤ (E₁ ∪ (E₂ ∪ E₃)).card := Finset.card_le_card hcover
      _ ≤ E₁.card + (E₂ ∪ E₃).card := Finset.card_union_le _ _
      _ ≤ E₁.card + (E₂.card + E₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = E₁.card + E₂.card + E₃.card := by omega
  have hE₁ : (E₁.card : ℝ) ≤ C_hi * (Real.log n) ^ (1 / 3 : ℝ) :=
    h_hi n hn_hi hempty
  have hE₂ : (E₂.card : ℝ) ≤ (Real.log n) ^ (1 / 3 : ℝ) := by
    have hleW : E₂.card ≤ W_small.card := by
      apply LegendreTheta.exceptional_card_le_witnesses (n := n) (by omega) E₂ W_small
      · intro r hr
        have hrE := (mem_filter.mp hr).1
        exact ⟨(mem_filter.mp hrE).2.1, (mem_Icc.mp (mem_filter.mp hrE).1).1⟩
      · exact filter_subset _ _
      · intro r hr
        exact (mem_filter.mp hr).2
    have hW_le : W_small.card ≤ B := card_powers_with_exp_le n B (by omega)
    have hB_le : (B : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := Nat.floor_le hrpow_pos.le
    exact le_trans (by exact_mod_cast (hleW.trans hW_le)) hB_le
  have hE₃ : (E₃.card : ℝ) ≤ (Real.log n) ^ (1 / 3 : ℝ) := by
    have hleW : E₃.card ≤ W_baker.card := by
      apply LegendreTheta.exceptional_card_le_witnesses (n := n) (by omega) E₃ W_baker
      · intro r hr
        have hrE := (mem_filter.mp hr).1
        exact ⟨(mem_filter.mp hrE).2.1, (mem_Icc.mp (mem_filter.mp hrE).1).1⟩
      · exact filter_subset _ _
      · intro r hr
        exact (mem_filter.mp hr).2
    have hW_le : W_baker.card ≤ 1 := h_baker n hn_baker
    have h1 : (E₃.card : ℝ) ≤ 1 := by exact_mod_cast (hleW.trans hW_le)
    exact h1.trans hrpow_ge1
  calc (E.card : ℝ)
      ≤ (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) := by exact_mod_cast hE_card
    _ ≤ C_hi * (Real.log n) ^ (1 / 3 : ℝ) + (Real.log n) ^ (1 / 3 : ℝ) +
          (Real.log n) ^ (1 / 3 : ℝ) := add_le_add (add_le_add hE₁ hE₂) hE₃
    _ = (C_hi + 2) * (Real.log n) ^ (1 / 3 : ℝ) := by ring

end LegendreCubicLog

theorem Conjectures.Legendre.RedBCubicLogThetaExceptions :
by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if m % q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    let R (q d : ℕ) (x : ℝ) : ℝ :=
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, beta q d m * H x m) - Real.log x / (Nat.totient q : ℝ)
    let delta (G : ℝ → ℝ) (n : ℕ) : ℝ :=
      (n : ℝ) * G ((n : ℝ) ^ 2) - (2 * (n : ℝ) + 1) * G ((n : ℝ) * (n + 1 : ℕ)) +
        ((n : ℝ) + 1) * G (((n : ℝ) + 1) ^ 2)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      (∀ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), ¬ m.Prime) →
      (((Finset.Icc n (2 * n)).filter (fun r =>
        r.Prime ∧ ∃ d : ℕ, d.Prime ∧ d % (18480 * r) = (18480 * r) / 2 - 1 ∧
          -delta (R (18480 * r) d) n < Real.log (1 + 1 / (n : ℝ)) / (Nat.totient (18480 * r) : ℝ))).card : ℝ)
        ≤ C * (Real.log n)^(1/3 : ℝ) := by
  exact LegendreCubicLog.main_proof
