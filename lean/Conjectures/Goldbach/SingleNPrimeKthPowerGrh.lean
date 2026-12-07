import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh

/- The low powers use Hua differencing. The higher moments use a finite
prime-power form of the bilinear iteration of Guo, Li, Yung and Zorin-Kranich
(arXiv 1912.09798), with orthogonality in a finite frequency group. -/

section PPScalar
namespace PrimePowerVM

lemma scalar_four {p s : ℕ} (hp : 17 ≤ p) (hs : 3 ≤ s) :
    (4 : ℝ)^s * p / (p : ℝ)^s ≤ 1 / 2 := by
  have hp' : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hbase : (4 : ℝ)^3 * p ≤ (1 / 2 : ℝ) * (p : ℝ)^3 := by
    calc
      (4 : ℝ)^3 * p ≤ ((1 / 2 : ℝ) * (p : ℝ)^2) * p :=
        mul_le_mul_of_nonneg_right (by nlinarith) hp₀.le
      _ = _ := by ring
  apply (div_le_iff₀ (pow_pos hp₀ s)).mpr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add, pow_add]
  calc
    (4 : ℝ)^3 * 4^k * p = (4^3 * (p : ℝ)) * 4^k := by ring
    _ ≤ ((1 / 2 : ℝ) * (p : ℝ)^3) * (p : ℝ)^k :=
      mul_le_mul hbase
        (pow_le_pow_left₀ (by norm_num) (by linarith) k)
        (by positivity) (by positivity)
    _ = _ := by ring

lemma scalar_tail {p s u b : ℕ} (hp : 17 ≤ p)
    (hu : u < s) (hb : 5 * s + 4 ≤ b) :
    (p : ℝ)^(2*s + 2*u) * p * p * s / (p : ℝ)^b ≤ 1 / 2 := by
  have hp' : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hp₁ : 1 ≤ (p : ℝ) := by linarith
  have hs : (s : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ)^s := by
    have h := one_add_mul_le_pow (a := (p : ℝ) - 1) (by linarith) s
    rw [show 1 + ((p : ℝ) - 1) = (p : ℝ) by ring] at h
    nlinarith [mul_le_mul_of_nonneg_right hp'
      (show 0 ≤ (s : ℝ) by positivity)]
  apply (div_le_iff₀ (pow_pos hp₀ b)).mpr
  calc
    (p : ℝ)^(2*s + 2*u) * p * p * s =
        (s : ℝ) * (p : ℝ)^(2*s + 2*u + 2) := by
      rw [pow_add (p : ℝ) (2*s + 2*u) 2]
      ring
    _ ≤ ((1 / 2 : ℝ) * (p : ℝ)^s) * (p : ℝ)^(2*s + 2*u + 2) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (1 / 2 : ℝ) * (p : ℝ)^(s + (2*s + 2*u + 2)) := by
      rw [pow_add (p : ℝ) s (2*s + 2*u + 2), mul_assoc]
    _ ≤ (1 / 2 : ℝ) * (p : ℝ)^b :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hp₁ (by omega)) (by norm_num)

lemma scalar_gain {p d s u a b : ℕ} {g : ℝ}
    (hp : 17 ≤ p) (hd : 2 ≤ d)
    (hab : a ≤ d * b) (hu : u ≤ s)
    (hg : (d : ℝ) * s + 1 ≤ g) :
    (p : ℝ)^((a - 1) * u) *
      (p : ℝ)^((b - 1) * (s - u)) *
      (p : ℝ)^(-g * (b : ℝ)) ≤ 1 / (p : ℝ)^b := by
  have hp₁ : 1 ≤ (p : ℝ) := by
    exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hb' : b - 1 ≤ d * b :=
    (Nat.sub_le b 1).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hnat : (a - 1) * u + (b - 1) * (s - u) ≤ d * s * b := by
    calc
      (a - 1) * u + (b - 1) * (s - u) ≤
          d * b * u + d * b * (s - u) :=
        Nat.add_le_add
          (Nat.mul_le_mul_right u ((Nat.sub_le a 1).trans hab))
          (Nat.mul_le_mul_right (s - u) hb')
      _ = d * s * b := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hu]
        ring
  have hreal :
      (((a - 1) * u + (b - 1) * (s - u) : ℕ) : ℝ) ≤
        (d : ℝ) * s * b := by
    exact_mod_cast hnat
  rw [← pow_add, one_div,
      ← Real.rpow_natCast (p : ℝ) ((a - 1) * u + (b - 1) * (s - u)),
      ← Real.rpow_natCast (p : ℝ) b,
      ← Real.rpow_neg hp₀.le, ← Real.rpow_add hp₀]
  apply Real.rpow_le_rpow_of_exponent_le hp₁
  linarith only [hreal,
    mul_le_mul_of_nonneg_right hg (show 0 ≤ (b : ℝ) by positivity)]

end PrimePowerVM
end PPScalar

section PPPhase
open Finset Polynomial
open scoped Classical
noncomputable section
namespace PrimePowerVM

abbrev PolynomialFamily (d : ℕ) := Fin d → Polynomial ℤ
def regular {d : ℕ} (p : ℕ) (φ : PolynomialFamily d) : Prop :=
  ∃ u : ZMod p, u ≠ 0 ∧ ∀ j, (φ j).map (Int.castRingHom (ZMod p)) = C u * X^(j.val+1)

def scalePoly (p a l j : ℕ) (v : ℤ) (H : Polynomial ℤ) : Polynomial ℤ :=
  C v * X^(j+1) + C ((p:ℤ)^(a*(l-j))) * X^(l+1) * H.comp (C ((p:ℤ)^a)*X)

lemma scale_mod {p a l j : ℕ} (ha : 1 ≤ a) (hj : j < l) (v : ℤ) (H : Polynomial ℤ) :
    (scalePoly p a l j v H).map (Int.castRingHom (ZMod p)) =
      C (v : ZMod p) * X^(j+1) := by
  have hp : a*(l-j) ≠ 0 := by have := Nat.sub_pos_of_lt hj; positivity
  simp [scalePoly, hp, ZMod.natCast_self]

lemma scale_eq {p a l j : ℕ} (hj : j < l) {x v : ℤ} {G H : Polynomial ℤ}
    (hg : taylor x G = C (G.eval x) + C v * X^(j+1) + X^(l+1)*H)
    (z : ℤ) :
    G.eval (x+(p:ℤ)^a*z) - G.eval x =
      (p:ℤ)^(a*(j+1)) * (scalePoly p a l j v H).eval z := by
  rw [add_comm x, ← taylor_eval, hg]
  simp only [scalePoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_comp, mul_pow]
  rw [← pow_mul, ← pow_mul,
    show a*(l+1) = a*(j+1)+a*(l-j) by rw [← Nat.left_distrib]; congr 1;omega, pow_add]
  ring

lemma other_center {p b l d : ℕ} {y t : ℤ} {G K : Polynomial ℤ}
    (hg : taylor y G = C (G.eval y) + X^(d-l+1)*K)
    (ht : (p:ℤ)^b ∣ t-y) : (p:ℤ)^(b*(d-l+1)) ∣ G.eval t - G.eval y := by
  have he := taylor_eval_sub y G t
  rw [hg, eval_add, eval_C, eval_mul, eval_pow, eval_X] at he
  rw [← he, add_sub_cancel_left, pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _

abbrev RingP (p R : ℕ) := ZMod (p^R)
abbrev Freq (p R d : ℕ) := Fin d → RingP p R

def phase {p R d : ℕ} (n : ℕ) (φ : PolynomialFamily d) (t : ℤ) (α : Freq p R d) : RingP p R :=
  (p:RingP p R)^(R-d*n) * ∑ i, α i * (↑((φ i).eval t) : RingP p R)

def delta {p R d l : ℕ} (n a c : ℕ) (U : Fin l → Fin d → ℤ)
    (β : Freq p R l) : Freq p R d :=
  fun i => ∑ j, β j * (p:RingP p R)^(d*n - l*(c-a) - a*(j.val+1)) * (U j i : RingP p R)

def comb {d : ℕ} (φ : PolynomialFamily d) (v : Fin d → ℤ) : Polynomial ℤ :=
  ∑ i, C (v i) * φ i

lemma phase_add {p R d : ℕ} (n : ℕ) (φ : PolynomialFamily d) (t : ℤ) (α β : Freq p R d) :
    phase n φ t (α+β) = phase n φ t α + phase n φ t β := by
  simp only [phase, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

lemma delta_expand {p R d l : ℕ} (n a c : ℕ) (φ : PolynomialFamily d) (t x : ℤ)
    (U : Fin l → Fin d → ℤ) (β : Freq p R l) :
    phase n φ t (delta n a c U β) - phase n φ x (delta n a c U β) =
      ∑ j, β j * ((p:RingP p R)^(R-d*n) * (p:RingP p R)^(d*n-l*(c-a)-a*(j.val+1))) *
        (((comb φ (U j)).eval t - (comb φ (U j)).eval x : ℤ) : RingP p R) := by
  unfold phase delta
  rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  simp only [sum_mul, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [comb, eval_finsetSum, eval_mul, eval_C, Int.cast_sub, Int.cast_sum,
    Int.cast_mul, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by ring

end PrimePowerVM
end
end PPPhase

section PPJets
open Polynomial Finset

namespace PrimePowerVM

lemma jet_dvd {K : Type*} [Field K] (f : K[X]) (a : K) (m : ℕ)
    (h : ∀ j < m, (taylor a f).coeff (j + 1) = 0) :
    (X - C a)^m ∣ derivative f := by
  have h' : X^m ∣ taylor a (derivative f) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [taylor_derivative, coeff_derivative, h j hj, zero_mul]
  obtain ⟨g, hg⟩ := h'
  refine ⟨taylor (-a) g, ?_⟩
  apply taylor_injective a
  rw [taylor_mul, taylor_pow, taylor_X_sub_C, taylor_taylor, add_neg_cancel, taylor_zero]
  exact hg

lemma two_jet_zero {p d l : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (ξ η : ZMod p) (hne : ξ ≠ η) (f : Polynomial (ZMod p))
    (hf : f.natDegree ≤ d) (hc : f.coeff 0 = 0)
    (hξ : ∀ j < l, (taylor ξ f).coeff (j + 1) = 0)
    (hη : ∀ j < d-l, (taylor η f).coeff (j + 1) = 0) : f = 0 := by
  have hcop : IsCoprime ((X - C ξ)^l) ((X - C η)^(d-l)) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  have hdiv := hcop.mul_dvd (jet_dvd f ξ l hξ) (jet_dvd f η (d-l) hη)
  have hder : derivative f = 0 := by
    by_contra hn
    have hbd := natDegree_le_of_dvd hdiv hn
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero ξ))
      (pow_ne_zero _ (X_sub_C_ne_zero η)), natDegree_pow, natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, Nat.mul_one, Nat.mul_one] at hbd
    have hlt := natDegree_derivative_le f
    omega
  ext j
  rw [coeff_zero]
  cases j with
  | zero => exact hc
  | succ j =>
    by_cases hj : j + 1 ≤ d
    · have hno : (j : ZMod p) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        intro hzero
        have hpj := (ZMod.natCast_eq_zero_iff (j + 1) p).mp hzero
        have := Nat.le_of_dvd (Nat.succ_pos j) hpj
        omega
      have h : (derivative f).coeff j = 0 := by rw [hder, coeff_zero]
      rw [coeff_derivative] at h
      exact (mul_eq_zero.mp h).resolve_right hno
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma jet_det_ne_zero {p d l : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (φ : Fin d → Polynomial ℤ) (u : ZMod p) (hu : u ≠ 0)
    (hφ : ∀ j, (φ j).map (Int.castRingHom (ZMod p)) = C u * X^(j.val+1))
    (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i j, A i j = if i.val < l then (taylor x (φ j)).coeff (i.val+1)
                         else (taylor y (φ j)).coeff (i.val-l+1)) :
    (A.det : ZMod p) ≠ 0 := by
  classical
  let ι : ℤ →+* ZMod p := Int.castRingHom _
  change ι A.det ≠ 0
  rw [RingHom.map_det]
  intro hdet
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let f : Polynomial (ZMod p) := ∑ i : Fin d, C (v i) * (φ i).map ι
  have hφ' (i : Fin d) : (φ i).map ι = C u * X^(i.val+1) := hφ i
  have hcoeff (j : ℕ) : f.coeff j =
      ∑ i : Fin d, v i * (if j = i.val+1 then u else 0) := by
    unfold f
    rw [finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul, hφ', coeff_C_mul_X_pow]
  have hdeg : f.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [hcoeff]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    rw [if_neg (show j ≠ i.val+1 by omega), mul_zero]
  have h0 : f.coeff 0 = 0 := by simp [hcoeff]
  have hjet (z : ℤ) (k : ℕ) : (taylor (ι z) f).coeff k =
      ∑ j : Fin d, ι ((taylor z (φ j)).coeff k) * v j := by
    unfold f
    rw [map_sum, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    rw [taylor_mul, taylor_C, coeff_C_mul, ← Polynomial.map_taylor,
      Polynomial.coeff_map, mul_comm]
  have row (i : Fin d) : (if i.val < l then (taylor (ι x) f).coeff (i.val+1)
      else (taylor (ι y) f).coeff (i.val-l+1)) = 0 := by
    have hz := congrFun hker i
    change (∑ j : Fin d, ι (A i j) * v j) = 0 at hz
    by_cases hi : i.val < l
    · rw [if_pos hi, hjet]
      simpa only [hA, if_pos hi] using hz
    · rw [if_neg hi, hjet]
      simpa only [hA, if_neg hi] using hz
  have hx (j : ℕ) (hj : j < l) : (taylor (ι x) f).coeff (j+1) = 0 := by
    simpa [hj] using row ⟨j, by omega⟩
  have hy (j : ℕ) (hj : j < d-l) : (taylor (ι y) f).coeff (j+1) = 0 := by
    have hn : ¬ j+l < l := by omega
    simpa [hn] using row ⟨j+l, by omega⟩
  have hf := two_jet_zero hd hl₀ hl (ι x) (ι y) hne f hdeg h0 hx hy
  apply hv
  funext i
  have hi : f.coeff (i.val+1) = v i * u := by
    rw [hcoeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i.val+1 ≠ j.val+1 := fun he => hji (Fin.ext (by omega))
      rw [if_neg hij, mul_zero]
    · simp
  rw [hf, coeff_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_right hu

end PrimePowerVM
end PPJets

section PPProjection
open Polynomial Finset

namespace PrimePowerVM

private lemma jet_remainder
    (G R : Polynomial ℤ) (z : ℤ) (m : ℕ)
    (h0 : R.coeff 0 = G.eval z)
    (hs : ∀ k < m, (taylor z G).coeff (k + 1) = R.coeff (k + 1)) :
    ∃ H : Polynomial ℤ, taylor z G = R + X^(m + 1) * H := by
  have hd : X^(m + 1) ∣ taylor z G - R := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [coeff_sub, sub_eq_zero]
    cases n with
    | zero =>
      rw [taylor_coeff_zero, h0]
    | succ k =>
      exact hs k (by omega)
  obtain ⟨H, hH⟩ := hd
  exact ⟨H, (sub_eq_iff_eq_add.mp hH).trans (add_comm _ _)⟩

theorem jet_projection {p d l : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (φ : Fin d → Polynomial ℤ) (u : ZMod p) (hu : u ≠ 0)
    (hφ : ∀ j, (φ j).map (Int.castRingHom (ZMod p)) =
      C u * X^(j.val + 1)) :
    ∃ U : Fin l → Fin d → ℤ, ∃ v : ℤ,
      (v : ZMod p) ≠ 0 ∧
      ∀ j : Fin l,
        let G : Polynomial ℤ := ∑ i : Fin d, C (U j i) * φ i
        (∃ H : Polynomial ℤ, taylor x G =
          C (G.eval x) + C v * X^(j.val + 1) + X^(l + 1) * H) ∧
        (∃ K : Polynomial ℤ, taylor y G =
          C (G.eval y) + X^(d - l + 1) * K) := by
  classical
  let A : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of fun r i =>
      if r.val < l then (taylor x (φ i)).coeff (r.val + 1)
      else (taylor y (φ i)).coeff (r.val - l + 1)
  have hA (r i : Fin d) :
      A r i = if r.val < l then (taylor x (φ i)).coeff (r.val + 1)
              else (taylor y (φ i)).coeff (r.val - l + 1) := by
    rfl
  have hdet : (A.det : ZMod p) ≠ 0 :=
    jet_det_ne_zero hd hl₀ hl x y hne φ u hu hφ A hA
  let emb : Fin l → Fin d := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hl⟩
  let U : Fin l → Fin d → ℤ := fun j i => A.adjugate i (emb j)
  refine ⟨U, A.det, hdet, ?_⟩
  intro j
  let G : Polynomial ℤ := ∑ i : Fin d, C (U j i) * φ i
  have hit (r : Fin d) :
      (∑ i : Fin d, A r i * U j i) =
        if r.val = j.val then A.det else 0 := by
    change (A * A.adjugate) r (emb j) =
      if r.val = j.val then A.det else 0
    rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_boole]
    by_cases he : r = emb j
    · subst r
      simp [emb]
    · have hv : r.val ≠ j.val := by
        intro h
        apply he
        exact Fin.ext h
      rw [if_neg he, if_neg hv]
  have row_sum (z : ℤ) (k : ℕ) :
      (taylor z G).coeff k =
        ∑ i : Fin d, (taylor z (φ i)).coeff k * U j i := by
    unfold G
    rw [map_sum, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]
  have hx (k : ℕ) (hk : k < l) :
      (taylor x G).coeff (k + 1) =
        if k = j.val then A.det else 0 := by
    let r : Fin d := ⟨k, lt_of_lt_of_le hk hl⟩
    have hr : r.val = k := rfl
    rw [row_sum]
    simpa only [hA, hr, if_pos hk] using hit r
  have hy (k : ℕ) (hk : k < d - l) :
      (taylor y G).coeff (k + 1) = 0 := by
    let r : Fin d := ⟨k + l, by omega⟩
    have hr : r.val = k + l := rfl
    have hn : ¬ k + l < l := by omega
    have hj := j.isLt
    have hneq : k + l ≠ j.val := by omega
    rw [row_sum]
    simpa only [hA, hr, if_neg hn, if_neg hneq, Nat.add_sub_cancel]
      using hit r
  constructor
  · refine jet_remainder G (C (G.eval x) + C A.det * X^(j.val + 1)) x l ?_ ?_
    · rw [coeff_add, coeff_C_zero, coeff_C_mul_X_pow,
        if_neg (show 0 ≠ j.val + 1 by omega), add_zero]
    · intro k hk
      rw [hx k hk, coeff_add, coeff_C,
        if_neg (show k + 1 ≠ 0 by omega), zero_add, coeff_C_mul_X_pow]
      by_cases he : k = j.val
      · simp [he]
      · rw [if_neg he, if_neg (show k + 1 ≠ j.val + 1 by omega)]
  · refine jet_remainder G (C (G.eval y)) y (d - l) ?_ ?_
    · exact coeff_C_zero
    · intro k hk
      rw [hy k hk, coeff_C, if_neg (show k + 1 ≠ 0 by omega)]

end PrimePowerVM
end PPProjection

section PPBlocks
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

def block (p a : ℕ) (x t : ℤ) : Prop :=
  (p : ℤ)^a ∣ t-x

def center (p a : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  x + (p : ℤ)^a * i

private lemma scaled_dvd_iff {A B y j : ℤ} (hA : A ≠ 0) :
    A*B ∣ y-A*j ↔ A ∣ y ∧ B ∣ y/A-j := by
  constructor
  · rintro ⟨v,hv⟩
    have hy : y = A*(j+B*v) := by
      calc
        y = (y-A*j)+A*j := (sub_add_cancel _ _).symm
        _ = _ := by rw [hv]; ring
    refine ⟨⟨j+B*v,hy⟩,?_⟩
    rw [hy,Int.mul_ediv_cancel_left _ hA]
    exact ⟨v,by ring⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    rw [hu,Int.mul_ediv_cancel_left _ hA] at hv
    refine ⟨v,?_⟩
    rw [hu,← mul_sub,hv,mul_assoc]

lemma block_center_iff {p a c : ℕ} (hp : 2 ≤ p) (hac : a ≤ c)
    (x t : ℤ) (j : ℕ) :
    block p c (center p a x j) t ↔
      block p a x t ∧
      block p (c-a) (j : ℤ) ((t-x)/(p : ℤ)^a) := by
  have hp0 : 0 < p := by omega
  have hc : (p : ℤ)^c = (p : ℤ)^a * (p : ℤ)^(c-a) := by
    rw [← pow_add,Nat.add_sub_of_le hac]
  have he : t - center p a x j = (t-x) - (p : ℤ)^a*j := by
    unfold center
    ring
  unfold block
  rw [hc,he]
  exact scaled_dvd_iff (by positivity)

/-- The canonical digit uses Euclidean remainder before conversion to ℕ. -/
def blockDigit (p e : ℕ) (u : ℤ) : ℕ :=
  (u % (p : ℤ)^e).toNat

lemma blockDigit_mem {p : ℕ} (hp : 2 ≤ p) (e : ℕ) (u : ℤ) :
    blockDigit p e u ∈ range (p^e) := by
  have hp0 : 0 < p := by omega
  have hpow : (0 : ℤ) < (p : ℤ)^e := by positivity
  have hn := Int.emod_nonneg u hpow.ne'
  have hl := Int.emod_lt_of_pos u hpow
  have hc : (blockDigit p e u : ℤ) < (p : ℤ)^e := by
    unfold blockDigit
    rw [Int.toNat_of_nonneg hn]
    exact hl
  exact mem_range.mpr (by exact_mod_cast hc)

lemma block_digit_iff {p e j : ℕ} (hp : 2 ≤ p) (u : ℤ)
    (hj : j ∈ range (p^e)) :
    block p e (j : ℤ) u ↔ j = blockDigit p e u := by
  have hp0 : 0 < p := by omega
  have hpow : (0 : ℤ) < (p : ℤ)^e := by positivity
  have hju : (j : ℤ) < (p : ℤ)^e := by
    exact_mod_cast (mem_range.mp hj)
  have hn := Int.emod_nonneg u hpow.ne'
  unfold block
  rw [← Int.modEq_iff_dvd]
  change (j : ℤ) % (p : ℤ)^e = u % (p : ℤ)^e ↔
    j = blockDigit p e u
  rw [Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ (j : ℤ)) hju]
  unfold blockDigit
  omega

lemma block_center_digit {p a c j : ℕ}
    (hp : 2 ≤ p) (hac : a ≤ c) (x t : ℤ)
    (hj : j ∈ range (p^(c-a))) :
    block p c (center p a x j) t ↔
      block p a x t ∧ j = blockDigit p (c-a) ((t-x)/(p : ℤ)^a) := by
  rw [block_center_iff hp hac x t j,
    block_digit_iff hp ((t-x)/(p : ℤ)^a) hj]

variable {V : Type*} [AddCommMonoid V]

lemma block_weight {p a c : ℕ} (hp : 2 ≤ p) (hac : a ≤ c)
    (x t : ℤ) (v : V) :
    (if block p a x t then v else 0) =
      ∑ j ∈ range (p^(c-a)),
        if block p c (center p a x j) t then v else 0 := by
  classical
  let d := blockDigit p (c-a) ((t-x)/(p : ℤ)^a)
  have hd : d ∈ range (p^(c-a)) :=
    blockDigit_mem hp (c-a) ((t-x)/(p : ℤ)^a)
  symm
  calc
    _ = ∑ j ∈ range (p^(c-a)),
        if j = d then (if block p a x t then v else 0) else 0 := by
      refine sum_congr rfl ?_
      intro j hj
      rw [block_center_digit hp hac x t hj]
      by_cases hb : block p a x t <;> by_cases hjd : j = blockDigit p (c-a) ((t-x)/(p:ℤ)^a) <;> simp [d,hb,hjd]
    _ = _ := by simp [hd]

lemma block_sum_finset {ι : Type*} {p a c : ℕ}
    (hp : 2 ≤ p) (hac : a ≤ c) (x : ℤ)
    (I : Finset ι) (t : ι → ℤ) (w : ι → V) :
    (∑ i ∈ I, if block p a x (t i) then w i else 0) =
      ∑ j ∈ range (p^(c-a)), ∑ i ∈ I,
        if block p c (center p a x j) (t i) then w i else 0 := by
  classical
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun i _ => block_weight hp hac x (t i) (w i))

lemma block_sum {ι : Type*} [Fintype ι] {p a c : ℕ}
    (hp : 2 ≤ p) (hac : a ≤ c) (x : ℤ)
    (t : ι → ℤ) (w : ι → V) :
    (∑ i, if block p a x (t i) then w i else 0) =
      ∑ j ∈ range (p^(c-a)), ∑ i,
        if block p c (center p a x j) (t i) then w i else 0 :=
  block_sum_finset hp hac x univ t w

/-- The low digit i varies inside each length-m interval. -/
lemma sum_radix (m n : ℕ) (f : ℕ → V) :
    (∑ t ∈ range (m*n), f t) =
      ∑ i ∈ range m, ∑ j ∈ range n, f (i+m*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    exact congrArg
      (fun v => (∑ i ∈ range m, ∑ j ∈ range n, f (i+m*j)) + v)
      (sum_congr rfl (fun i _ => congrArg f (Nat.add_comm (m*n) i)))

lemma center_comp {p a c : ℕ} (hac : a ≤ c)
    (x : ℤ) (i j : ℕ) :
    center p a x (i + p^(c-a)*j) =
      center p c (center p a x i) j := by
  have hc : (p : ℤ)^c = (p : ℤ)^a * (p : ℤ)^(c-a) := by
    rw [← pow_add,Nat.add_sub_of_le hac]
  unfold center
  push_cast
  rw [hc]
  ring

def L (p n : ℕ) (f : ℤ → V) (a : ℕ) (x : ℤ) : V :=
  ∑ j ∈ range (p^(n-a)), f (center p a x j)

lemma L_split {p n a c : ℕ} (hac : a ≤ c) (hcn : c ≤ n)
    (f : ℤ → V) (x : ℤ) :
    L p n f a x =
      ∑ i ∈ range (p^(c-a)), L p n f c (center p a x i) := by
  have hrad : p^(n-a) = p^(c-a)*p^(n-c) := by
    rw [← pow_add,show c-a+(n-c)=n-a by omega]
  unfold L
  rw [hrad,sum_radix]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro j _
  exact congrArg f (center_comp hac x i j)

end PrimePowerVM
end
end PPBlocks

section PPTransport
open Finset Polynomial
open scoped Classical
noncomputable section
namespace PrimePowerVM

lemma project_phase {p R d n l a c : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d) (hR : d*n ≤ R)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (φ : PolynomialFamily d) (hφ : regular p φ) :
    ∃ ψ : PolynomialFamily l, regular p ψ ∧ ∃ τ : Freq p R l → Freq p R d,
    ∀ β, (∀ t : ℤ, block p a x t →
      phase n φ t (τ β) - phase n φ x (τ β) =
        phase (c-a) ψ ((t-x)/(p:ℤ)^a) β) ∧
      (∀ b : ℕ, l*c ≤ (d-l+1)*b → ∀ t : ℤ, block p b y t →
        phase n φ t (τ β) = phase n φ y (τ β)) := by
  obtain ⟨u,hu,hφ⟩ := hφ
  obtain ⟨U,v,hv,hUV⟩ := jet_projection hd hl₀ hl x y hne φ u hu hφ
  let G (j : Fin l) := comb φ (U j)
  have hex (j : Fin l) : ∃ H : Polynomial ℤ, taylor x (G j) =
      C ((G j).eval x) + C v * X^(j.val+1) + X^(l+1)*H := (hUV j).1
  choose H hH using hex
  let ψ : PolynomialFamily l := fun j => scalePoly p a l j.val v (H j)
  refine ⟨ψ, ⟨(v:ZMod p), hv, fun j => scale_mod ha j.isLt v (H j)⟩, delta n a c U, ?_⟩
  have hb (j : Fin l) : l*(c-a) + a*(j.val+1) ≤ l*c := by
    rw [Nat.mul_sub, mul_comm a (j.val+1)]
    have h1 := Nat.mul_le_mul_right a (show j.val+1 ≤ l by omega)
    have h2 := Nat.mul_le_mul_left l hac
    omega
  have hc : l*c ≤ d*n := Nat.mul_le_mul hl hcn
  intro β
  constructor
  · intro t ht
    let z := (t-x)/(p:ℤ)^a
    have htz : t = x+(p:ℤ)^a*z := by
      dsimp only [z]
      rw [Int.mul_ediv_cancel' ht]; ring
    have hs (j : Fin l) : (G j).eval t - (G j).eval x =
        (p:ℤ)^(a*(j.val+1)) * (ψ j).eval z := by
      conv_lhs => lhs; rw [htz]
      exact scale_eq j.isLt (hH j) z
    rw [delta_expand]
    conv_rhs => unfold phase; rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change β j * ((p:RingP p R)^(R-d*n) * (p:RingP p R)^(d*n-l*(c-a)-a*(j.val+1))) *
        (((G j).eval t - (G j).eval x : ℤ) : RingP p R) = _
    have he : R-l*(c-a) = R-d*n + (d*n-l*(c-a)-a*(j.val+1)) + a*(j.val+1) := by
      have := hb j
      omega
    rw [hs, Int.cast_mul, Int.cast_pow, Int.cast_natCast, he, pow_add, pow_add]
    dsimp only [z]
    ring
  · intro b hbc t ht
    apply sub_eq_zero.mp
    rw [delta_expand]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨K,hK⟩ := (hUV j).2
    have hv := other_center (G:=G j) (b:=b) (p:=p) (l:=l) (d:=d) hK ht
    obtain ⟨q,hq⟩ := hv
    have hs : R ≤ R-d*n + (d*n-l*(c-a)-a*(j.val+1)) + b*(d-l+1) := by
      have := hb j
      rw [mul_comm b]
      omega
    have hz : (p:RingP p R)^(R-d*n + (d*n-l*(c-a)-a*(j.val+1)) + b*(d-l+1)) = 0 := by
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs
      rw [hr, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    rw [pow_add, pow_add] at hz
    change β j * ((p:RingP p R)^(R-d*n) * (p:RingP p R)^(d*n-l*(c-a)-a*(j.val+1))) *
        (((G j).eval t - (G j).eval y : ℤ) : RingP p R) = 0
    rw [hq, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← mul_assoc, mul_assoc (β j), hz,
      mul_zero, zero_mul]

end PrimePowerVM
end
end PPTransport

section PPModel
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

structure Packet (ι : Type) (d : ℕ) where
  φ : PolynomialFamily d
  t : ι → ℤ
  w : ι → ℂ

variable {p R n d l : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

def amp (n : ℕ) (D : Packet ι d) (a : ℕ) (x : ℤ) (α : Freq p R d) : ℂ :=
  ∑ i, if block p a x (D.t i) then
    D.w i * ZMod.stdAddChar (phase n D.φ (D.t i) α) else 0

def val (n : ℕ) (D : Packet ι d) (a : ℕ) (x : ℤ) (α : Freq p R d) : ℝ :=
  ‖amp n D a x α‖^2 / (p:ℝ)^(n-a)

lemma val_nonneg (n : ℕ) (D : Packet ι d) (a : ℕ) (x : ℤ) (α : Freq p R d) :
    0 ≤ val n D a x α := by unfold val; positivity

lemma amp_split (n : ℕ) (D : Packet ι d) {a c : ℕ} (hac : a ≤ c)
    (x : ℤ) (α : Freq p R d) :
    amp n D a x α =
      ∑ j ∈ range (p^(c-a)), amp n D c (center p a x j) α := by
  unfold amp
  exact block_sum (Fact.out : p.Prime).two_le hac x D.t _

lemma phase_unit (z : RingP p R) : ‖ZMod.stdAddChar z‖ = 1 := by
  change ‖(ZMod.toCircle z : ℂ)‖ = 1
  exact Circle.norm_coe _

def zoom (n : ℕ) (D : Packet ι d) (ψ : PolynomialFamily l) (α : Freq p R d)
    (a : ℕ) (x : ℤ) : Packet ι l where
  φ := ψ
  t i := (D.t i-x)/(p:ℤ)^a
  w i := if block p a x (D.t i)
    then D.w i * ZMod.stdAddChar (phase n D.φ (D.t i) α) else 0

lemma flat_phase (D : Packet ι d) (b : ℕ) (y : ℤ) (α δ : Freq p R d)
    (h : ∀ t : ℤ, block p b y t → phase n D.φ t δ = phase n D.φ y δ) :
    val n D b y (α+δ) = val n D b y α := by
  have he : amp n D b y (α+δ) = amp n D b y α * ZMod.stdAddChar (phase n D.φ y δ) := by
    unfold amp
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : block p b y (D.t i)
    · rw [if_pos hi, if_pos hi, phase_add, h _ hi, AddChar.map_add_eq_mul, mul_assoc]
    · simp [hi]
  unfold val
  rw [he, norm_mul, phase_unit, mul_one]

lemma zoom_norm (D : Packet ι d) (ψ : PolynomialFamily l) (a c : ℕ) (x : ℤ)
    (α δ : Freq p R d) (β : Freq p R l)
    (h : ∀ t : ℤ, block p a x t → phase n D.φ t δ - phase n D.φ x δ =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β)
    (j : ℕ) (b : ℕ) (hab : a ≤ b) :
    ‖amp n D b (center p a x j) (α+δ)‖ =
      ‖amp (c-a) (zoom n D ψ α a x) (b-a) j β‖ := by
  have he : amp n D b (center p a x j) (α+δ) =
      amp (c-a) (zoom n D ψ α a x) (b-a) j β * ZMod.stdAddChar (phase n D.φ x δ) := by
    simp only [amp, zoom, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [block_center_iff (Fact.out : p.Prime).two_le hab]
    by_cases hi : block p a x (D.t i)
    · simp only [hi,true_and,ite_true,phase_add,sub_eq_iff_eq_add.mp (h _ hi),
        AddChar.map_add_eq_mul]
      split <;> simp [mul_assoc]
    · simp [hi]
  rw [he, norm_mul, phase_unit, mul_one]

lemma zoom_val (D : Packet ι d) (ψ : PolynomialFamily l) {a c : ℕ} (hac : a ≤ c) (hcn : c ≤ n)
    (x : ℤ) (α δ : Freq p R d) (β : Freq p R l)
    (h : ∀ t : ℤ, block p a x t → phase n D.φ t δ - phase n D.φ x δ =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β)
    (j : ℕ) (b : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    val n D b (center p a x j) (α+δ) =
      val (c-a) (zoom n D ψ α a x) (b-a) j β / (p:ℝ)^(n-c) := by
  unfold val
  rw [zoom_norm D ψ a c x α δ β h j b hab,
    show n-b = c-a-(b-a)+(n-c) by omega, pow_add]
  exact (div_div _ _ _).symm

def tri (d : ℕ) := d*(d+1)/2

def mass (p R n : ℕ) [Fact p.Prime] (D : Packet ι d) (a : ℕ) (x : ℤ) : ℝ :=
  L p n (fun y => ∑ α : Freq p R d, val n D n y α ^ tri d) a x / (p:ℝ)^(n-a)

def Linear (p d n : ℕ) [Fact p.Prime] (K : ℝ) : Prop :=
  ∀ (R : ℕ), d*n ≤ R → ∀ {ι : Type} [Fintype ι] (D : Packet ι d), regular p D.φ →
    (∑ α : Freq p R d, val n D 0 0 α ^ tri d) ≤ K * mass p R n D 0 0

end PrimePowerVM
end
end PPModel

section PPInterp
open Finset

noncomputable section
namespace PrimePowerVM



def hmono (d l : ℕ) (X Y : ℝ) : ℝ :=
  X ^ (tri l) * Y ^ (tri d - tri l)

lemma interp_tri_cast (n : ℕ) :
    (tri n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  have h : tri n * 2 = n * (n + 1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  exact_mod_cast h

lemma interp_tri_mono {a b : ℕ} (h : a ≤ b) :
    tri a ≤ tri b := by
  unfold tri
  exact Nat.div_le_div_right
    (Nat.mul_le_mul h (Nat.succ_le_succ h))

lemma hmono_indices {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d) :
    tri l * (d - l + 1) =
      (tri d - tri (d - l)) + tri (l - 1) * (d - l) ∧
    (tri d - tri l) * (d - l + 1) =
      tri (d - l) + (tri d - tri (l - 1)) * (d - l) := by
  have ha := interp_tri_mono (show d - l ≤ d by omega)
  have hb := interp_tri_mono hl.le
  have hc := interp_tri_mono (show l - 1 ≤ d by omega)
  constructor <;>
    apply Nat.cast_injective (R := ℝ) <;>
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_sub hc,
      interp_tri_cast, Nat.cast_sub hl.le, Nat.cast_sub hl₀] <;>
    ring

lemma hmono_power {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d)
    (X Y : ℝ) :
    hmono d l X Y ^ (d - l + 1) =
      hmono d (d - l) Y X * hmono d (l - 1) X Y ^ (d - l) := by
  obtain ⟨h₁, h₂⟩ := hmono_indices hl₀ hl
  unfold hmono
  rw [mul_pow, ← pow_mul, ← pow_mul, h₁, h₂,
      pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul]
  ring

private lemma interp_amgm {n : ℕ} (hn : 0 < n) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z ^ (n + 1) = x * y ^ n) :
    ((n : ℝ) + 1) * z ≤ x + (n : ℝ) * y := by
  rcases eq_or_lt_of_le hy with h0 | hy'
  · subst y
    rw [zero_pow hn.ne', mul_zero] at h
    have hz0 := eq_zero_of_pow_eq_zero h
    simpa [hz0] using hx
  have hB := pow_add_mul_le_add_pow (a := y) (b := z - y)
    hy (by linarith) (n + 1)
  rw [show y + (z - y) = z by ring, h, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, pow_succ] at hB
  apply le_of_mul_le_mul_right _ (pow_pos hy' n)
  linarith only [hB]

lemma hmono_pointwise {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d)
    {X Y P Q K : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d - l + 1) = P * Q ^ (d - l)) :
    (((d - l : ℕ) : ℝ) + 1) * (hmono d l X Y / K) ≤
      hmono d (d - l) Y X / P +
      ((d - l : ℕ) : ℝ) * (hmono d (l - 1) X Y / Q) := by
  apply interp_amgm (n := d - l) (by omega)
  · unfold hmono
    positivity
  · unfold hmono
    positivity
  · unfold hmono
    positivity
  · rw [div_pow, hpow, hmono_power hl₀ hl,
        div_pow, div_mul_div_comm]

theorem hmono_interp {Ω : Type*} [Fintype Ω]
    {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d)
    (X Y : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω)
    {A B P Q K : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d - l + 1) = P * Q ^ (d - l))
    (h₁ : (∑ ω, hmono d (d - l) (Y ω) (X ω)) ≤
      P * (((tri d - tri (d - l) : ℕ) : ℝ) * A +
           (tri (d - l) : ℝ) * B))
    (h₂ : (∑ ω, hmono d (l - 1) (X ω) (Y ω)) ≤
      Q * ((tri (l - 1) : ℝ) * A +
           ((tri d - tri (l - 1) : ℕ) : ℝ) * B)) :
    (∑ ω, hmono d l (X ω) (Y ω)) ≤
      K * ((tri l : ℝ) * A + ((tri d - tri l : ℕ) : ℝ) * B) := by
  classical
  have h₁' : (∑ ω, hmono d (d - l) (Y ω) (X ω)) / P ≤
      ((tri d - tri (d - l) : ℕ) : ℝ) * A +
      (tri (d - l) : ℝ) * B := by
    apply (div_le_iff₀ hP).mpr
    rw [mul_comm _ P]
    exact h₁
  have h₂' : (∑ ω, hmono d (l - 1) (X ω) (Y ω)) / Q ≤
      (tri (l - 1) : ℝ) * A +
      ((tri d - tri (l - 1) : ℕ) : ℝ) * B := by
    apply (div_le_iff₀ hQ).mpr
    rw [mul_comm _ Q]
    exact h₂
  obtain ⟨hi₁, hi₂⟩ := hmono_indices hl₀ hl
  have hr₁ := congrArg (fun t : ℕ => (t : ℝ)) hi₁
  have hr₂ := congrArg (fun t : ℕ => (t : ℝ)) hi₂
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hr₁ hr₂
  rw [mul_comm K]
  apply (div_le_iff₀ hK).mp
  apply le_of_mul_le_mul_left _
    (show 0 < ((d - l : ℕ) : ℝ) + 1 by positivity)
  calc
    (((d - l : ℕ) : ℝ) + 1) *
        ((∑ ω, hmono d l (X ω) (Y ω)) / K)
        ≤ (∑ ω, hmono d (d - l) (Y ω) (X ω)) / P +
          ((d - l : ℕ) : ℝ) *
            ((∑ ω, hmono d (l - 1) (X ω) (Y ω)) / Q) := by
      rw [Finset.sum_div, Finset.sum_div, Finset.sum_div,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro ω _
      exact hmono_pointwise hl₀ hl (hX ω) (hY ω) hP hQ hK hpow
    _ ≤ (((tri d - tri (d - l) : ℕ) : ℝ) * A +
           (tri (d - l) : ℝ) * B) +
          ((d - l : ℕ) : ℝ) *
            ((tri (l - 1) : ℝ) * A +
             ((tri d - tri (l - 1) : ℕ) : ℝ) * B) :=
      by exact add_le_add h₁' (mul_le_mul_of_nonneg_left h₂' (by positivity))
    _ = (((d - l : ℕ) : ℝ) + 1) *
          ((tri l : ℝ) * A + ((tri d - tri l : ℕ) : ℝ) * B) := by
      linear_combination (-A) * hr₁ - B * hr₂

end PrimePowerVM
end
end PPInterp

section PPRefine
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p R n d l a b c : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma shift_sums {A B : Type} [Fintype A] [Fintype B] [Nonempty B] [AddGroup A]
    (τ : B → A) (f g : A → ℝ)
    (h : ∀ α, (∑ β, f (α+τ β)) ≤ ∑ β, g (α+τ β)) :
    (∑ α, f α) ≤ ∑ α, g α := by
  have he (v : A → ℝ) : ∑ α, ∑ β, v (α+τ β) = (Fintype.card B:ℝ) * ∑ α, v α := by
    rw [sum_comm]
    have hi (β : B) : ∑ α, v (α+τ β) = ∑ α, v α :=
      Equiv.sum_comp (Equiv.addRight (τ β)) v
    simp_rw [hi]
    simp
  have hh := sum_le_sum (s:=univ) (fun α _ => h α)
  rw [he,he] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Fintype.card_pos)

lemma zoom_average {K : ℝ} (hlin : Linear p l (c-a) K)
    (hR : l*(c-a) ≤ R) (hac : a ≤ c) (hcn : c ≤ n)
    (D : Packet ι d) (ψ : PolynomialFamily l) (hψ : regular p ψ) (x : ℤ)
    (α : Freq p R d) (τ : Freq p R l → Freq p R d)
    (h : ∀ β t, block p a x t → phase n D.φ t (τ β) - phase n D.φ x (τ β) =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β) :
    (∑ β, val n D a x (α+τ β) ^ tri l) ≤
     K * ((∑ j ∈ range (p^(c-a)), ∑ β,
       val n D c (center p a x j) (α+τ β) ^ tri l) / (p:ℝ)^(c-a)) := by
  let B := zoom n D ψ α a x
  have hroot (β : Freq p R l) :
      val n D a x (α+τ β) = val (c-a) B 0 0 β / (p:ℝ)^(n-c) := by
    simpa only [B,center,Nat.cast_zero,mul_zero,add_zero,Nat.sub_self]
      using zoom_val D ψ hac hcn x α (τ β) β (h β) 0 a le_rfl hac
  have hchild (j : ℕ) (β : Freq p R l) :
      val n D c (center p a x j) (α+τ β) =
        val (c-a) B (c-a) (j:ℤ) β / (p:ℝ)^(n-c) :=
    zoom_val D ψ hac hcn x α (τ β) β (h β) j c hac le_rfl
  have hl := hlin R hR B hψ
  simp only [mass,L,center,pow_zero,one_mul,zero_add,Nat.sub_zero] at hl
  simp only [hroot,hchild,div_pow, ← sum_div]
  exact (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ ((p:ℝ)^(n-c))^tri l)).trans_eq
    (by ring)

lemma lift_bound {K : ℝ} (hlin : Linear p l (c-a) K) (hd : d < p)
    (hl₀ : 1 ≤ l) (hl : l ≤ d) (hR : d*n ≤ R)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n) (hbc : l*c ≤ (d-l+1)*b)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (D : Packet ι d) (hD : regular p D.φ)
    (F : Freq p R d → ℝ) (hf : ∀ α, 0 ≤ F α)
    (hinv : ∀ δ : Freq p R d, (∀ t : ℤ, block p b y t →
      phase n D.φ t δ = phase n D.φ y δ) → ∀ α, F (α+δ) = F α) :
    (∑ α, val n D a x α ^ tri l * F α) ≤ K *
      ((∑ j ∈ range (p^(c-a)), ∑ α, val n D c (center p a x j) α ^ tri l * F α)
      / (p:ℝ)^(c-a)) := by
  obtain ⟨ψ,hψ,τ,hτ⟩ := project_phase hd hl₀ hl hR ha hac hcn x y hne D.φ hD
  have hR' : l*(c-a) ≤ R := (Nat.mul_le_mul hl (by omega : c-a ≤ n)).trans hR
  let G (j : ℕ) (α : Freq p R d) := val n D c (center p a x j) α ^ tri l
  let g (α : Freq p R d) := K * ((∑ j ∈ range (p^(c-a)), G j α * F α) / (p:ℝ)^(c-a))
  have he : ∑ α, g α = K * ((∑ j ∈ range (p^(c-a)), ∑ α, G j α * F α) / (p:ℝ)^(c-a)) := by
    unfold g
    rw [← mul_sum, ← sum_div, sum_comm]
  refine le_trans ?_ he.le
  apply shift_sums τ
  intro α
  have hi (β : Freq p R l) : F (α+τ β) = F α :=
    hinv (τ β) ((hτ β).2 b hbc) α
  have hh := zoom_average hlin hR' hac hcn D ψ hψ x α τ (fun β => (hτ β).1)
  simp only [g,hi, ← sum_mul, ← mul_sum, ← sum_div]
  refine (mul_le_mul_of_nonneg_right hh (hf α)).trans_eq ?_
  unfold G
  rw [sum_comm (s:=range _)]
  ring

lemma local_linear {K : ℝ} (hlin : Linear p d (n-a) K)
    (hd : d < p) (hd₀ : 1 ≤ d) (hR : d*n ≤ R) (ha : 1 ≤ a) (han : a ≤ n)
    (D : Packet ι d) (hD : regular p D.φ) (x : ℤ) :
    (∑ α : Freq p R d, val n D a x α ^ tri d) ≤ K * mass p R n D a x := by
  have hne : (x : ZMod p) ≠ ((x+1:ℤ) : ZMod p) := by simp
  have he := lift_bound hlin hd hd₀ le_rfl hR ha han le_rfl
    (b:=d*n) (by simp) x (x+1) hne D hD (fun _ => 1) (by simp) (by simp)
  simpa only [mass,L,mul_one] using he

end PrimePowerVM
end
end PPRefine

section PPBill
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p R n d l a b c : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

def bill (d l : ℕ) (A B : ℝ) := (tri l:ℝ)*A + ((tri d-tri l:ℕ):ℝ)*B

def bil (p R n l : ℕ) [Fact p.Prime] (D : Packet ι d) (a b : ℕ) (x y : ℤ) : ℝ :=
  ∑ α : Freq p R d, hmono d l (val n D a x α) (val n D b y α)

def Mixed (p d n l a b : ℕ) [Fact p.Prime] (K : ℝ) : Prop :=
  ∀ (R : ℕ), d*n ≤ R → ∀ {ι : Type} [Fintype ι] (D : Packet ι d), regular p D.φ →
    ∀ x y : ℤ, (x:ZMod p) ≠ (y:ZMod p) →
    bil p R n l D a b x y ≤ K * bill d l (mass p R n D a x) (mass p R n D b y)

lemma mass_nonneg (p R n : ℕ) [Fact p.Prime] (D : Packet ι d) (a : ℕ) (x : ℤ) :
    0 ≤ mass p R n D a x :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    pow_nonneg (val_nonneg _ _ _ _ _) _) (by positivity)

lemma mass_mean (p R : ℕ) [Fact p.Prime] (D : Packet ι d) (x : ℤ) (hac : a ≤ c) (hcn : c ≤ n) :
    (∑ j ∈ range (p^(c-a)), mass p R n D c (center p a x j)) / (p:ℝ)^(c-a) =
      mass p R n D a x := by
  unfold mass
  rw [← sum_div,div_div,← L_split hac hcn,← pow_add, show n-c+(c-a)=n-a by omega]

lemma mass_bill (p R : ℕ) [Fact p.Prime] (D : Packet ι d) (x : ℤ) (B : ℝ) (l : ℕ)
    (hac : a ≤ c) (hcn : c ≤ n) :
    (∑ j ∈ range (p^(c-a)), bill d l (mass p R n D c (center p a x j)) B)
      / (p:ℝ)^(c-a) = bill d l (mass p R n D a x) B := by
  have hp := (Fact.out : p.Prime).pos
  unfold bill
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_pow, add_div, mul_div_assoc, mass_mean p R D x hac hcn, mul_div_cancel_left₀ _ (by positivity)]

lemma lift_mixed {K T : ℝ} (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n) (hbc : l*c ≤ (d-l+1)*b)
    (hT : 0 ≤ T) (hlin : Linear p l (c-a) T) (hmix : Mixed p d n l c b K) :
    Mixed p d n l a b (T*K) := by
  intro R hR ι inst D hD x y hxy
  have h := lift_bound hlin hd hl₀ hl hR ha hac hcn hbc x y hxy D hD
    (fun α => val n D b y α ^ (tri d-tri l))
    (fun α => pow_nonneg (val_nonneg _ _ _ _ _) _)
    (fun δ he α => by rw [flat_phase D b y α δ he])
  refine h.trans ?_
  have hout (j : ℕ) : (center p a x j : ZMod p) ≠ (y : ZMod p) := by
    simpa [center,zero_pow (show a ≠ 0 by omega)] using hxy
  have hh := sum_le_sum (s:=range (p^(c-a))) (fun j _ =>
    hmix R hR D hD _ y (hout j))
  rw [← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (p:ℝ)^(c-a))) hT).trans_eq ?_
  rw [mul_div_assoc, mass_bill p R D x _ l hac hcn, mul_assoc]

lemma mixed_mono {K T : ℝ} (h : Mixed p d n l a b K) (hk : K ≤ T) :
    Mixed p d n l a b T := by
  intro R hR ι inst D hD x y hxy
  refine (h R hR D hD x y hxy).trans (mul_le_mul_of_nonneg_right hk ?_)
  unfold bill
  exact add_nonneg (mul_nonneg (by positivity) (mass_nonneg _ _ _ _ _ _))
    (mul_nonneg (by positivity) (mass_nonneg _ _ _ _ _ _))

lemma mixed_combine {P Q K : ℝ} (hl₀ : 1 ≤ l) (hl : l < d)
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d-l+1) = P * Q ^ (d-l))
    (h₁ : Mixed p d n (d-l) b a P) (h₂ : Mixed p d n (l-1) a b Q) :
    Mixed p d n l a b K := by
  intro R hR ι inst D hD x y hxy
  apply hmono_interp hl₀ hl (val n D a x) (val n D b y)
    (val_nonneg _ _ _ _) (val_nonneg _ _ _ _) hP hQ hK hpow
  · simpa only [bil,bill,add_comm] using h₁ R hR D hD y x hxy.symm
  · exact h₂ R hR D hD x y hxy

end PrimePowerVM
end
end PPBill

section PPGain
open Finset

namespace PrimePowerVM

noncomputable def gain (d : ℕ) (e : ℝ) : ℕ → ℕ → ℝ
  | 0, l => if l = 0 then e else 0
  | r+1, l =>
      if l = 0 then e
      else gain d e r (d-l) / (l : ℝ)
        + ((d-l : ℕ) : ℝ) / (((d-l : ℕ) : ℝ) + 1) *
            gain d e r (l-1)
        - e / (2*d)

private lemma gain_at_zero (d r : ℕ) (e : ℝ) :
    gain d e r 0 = e := by
  cases r <;> simp [gain]

private lemma gain_sum_step (n r : ℕ) (e : ℝ) :
    (∑ i ∈ range n, gain (n+1) e (r+1) (i+1)) =
      (∑ i ∈ range n, gain (n+1) e r (i+1)) +
        (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by
  let F : ℕ → ℝ := gain (n+1) e r
  let U : ℕ → ℝ := fun i =>
    F (n-i) / ((i : ℝ) + 1)
  let V : ℕ → ℝ := fun i =>
    ((n-i : ℕ) : ℝ) / (((n-i : ℕ) : ℝ) + 1) * F i

  have hflip :
      (∑ i ∈ range n, U i) =
        ∑ i ∈ range n, (F (i+1) - V (i+1)) := by
    rw [← Finset.sum_range_reflect U n]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he₁ : n - (n - 1 - i) = i + 1 := by omega
    have he₂ : n - 1 - i = n - (i + 1) := by omega
    dsimp only [U, V]
    rw [he₁, he₂]
    have hden : 0 < ((n - (i+1) : ℕ) : ℝ) + 1 := by
      positivity
    field_simp <;> ring

  have hv₀ : V 0 = (n : ℝ) / ((n : ℝ) + 1) * e := by
    simp [V, F, gain_at_zero]
  have hvn : V n = 0 := by
    simp [V]
  have htel := Finset.sum_range_sub' V n
  rw [Finset.sum_sub_distrib, hv₀, hvn] at htel
  have hc :
      (n : ℝ) / ((n : ℝ) + 1) * e =
        2 * (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    field_simp <;> ring
  rw [hc] at htel

  calc
    _ = ∑ i ∈ range n,
        (U i + V i - e / (2 * ((n : ℝ) + 1))) := by
      apply sum_congr rfl
      intro i hi
      simp [gain, U, V, F, Nat.succ_sub_succ_eq_sub]
    _ = (∑ i ∈ range n, F (i+1)) +
          (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hflip, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith only [htel]
    _ = _ := rfl

lemma gain_sum (n r : ℕ) (e : ℝ) :
    (∑ i ∈ range n, gain (n+1) e r (i+1)) =
      (n : ℝ) * ((r : ℝ) * (e / (2 * ((n : ℝ) + 1)))) := by
  induction r with
  | zero =>
    simp [gain]
  | succ r ih =>
    rw [gain_sum_step, ih, Nat.cast_succ]
    ring

theorem gain_large {d : ℕ} (hd : 2 ≤ d)
    {e : ℝ} (he : 0 < e) (T : ℝ) :
    ∃ r l, 1 ≤ l ∧ l < d ∧ T < gain d e r l := by
  cases d with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hstep : 0 < e / (2 * ((n : ℝ) + 1)) := by
      positivity
    obtain ⟨r, hr⟩ :=
      exists_nat_gt (T / (e / (2 * ((n : ℝ) + 1))))
    have hr' : T < (r : ℝ) * (e / (2 * ((n : ℝ) + 1))) :=
      (div_lt_iff₀ hstep).mp hr
    have hsum :
        (n : ℝ) * T < ∑ i ∈ range n, gain (n+1) e r (i+1) := by
      rw [gain_sum]
      exact mul_lt_mul_of_pos_left hr' hn'
    by_contra h
    have hub :
        (∑ i ∈ range n, gain (n+1) e r (i+1)) ≤ (n : ℝ) * T := by
      calc
        _ ≤ ∑ _i ∈ range n, T := by
          apply sum_le_sum
          intro i hi
          have hi' := mem_range.mp hi
          exact le_of_not_gt fun ht =>
            h ⟨r, i+1, by omega, by omega, ht⟩
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (not_lt_of_ge hub) hsum

end PrimePowerVM
end PPGain

section PPStart
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p R n d l a b c : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [interp_tri_cast,interp_tri_cast,Nat.cast_succ]
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]

lemma tri_pos (h : 1 ≤ l) : 1 ≤ tri l :=
  interp_tri_mono h

lemma mixed_start {K : ℝ} (hd : d < p) (hl₀ : 1 ≤ l) (hl : l < d)
    (ha : 1 ≤ a) (han : a ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hK : 0 ≤ K) (h₁ : Linear p d (n-a) K) (h₂ : Linear p d (n-b) K) :
    Mixed p d n l a b K := by
  have hd1 := hl₀.trans hl.le
  have hs := interp_tri_mono hl.le
  intro R hR ι inst D hD x y _
  have hpt (α : Freq p R d) :
      hmono d l (val n D a x α) (val n D b y α) ≤
      val n D a x α ^ tri d + val n D b y α ^ tri d := by
    let X := val n D a x α
    let Y := val n D b y α
    have hx : 0 ≤ X := val_nonneg _ _ _ _ _
    have hy : 0 ≤ Y := val_nonneg _ _ _ _ _
    change X^tri l * Y^(tri d-tri l) ≤ X^tri d + Y^tri d
    rcases le_total X Y with h | h
    · apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) (pow_nonneg hy _))
      rw [← pow_add, Nat.add_sub_of_le hs]
      exact le_add_of_nonneg_left (by positivity)
    · apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) (pow_nonneg hx _))
      rw [← pow_add, Nat.add_sub_of_le hs]
      exact le_add_of_nonneg_right (by positivity)
  refine (sum_le_sum (s:=univ) (fun α _ => hpt α)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (local_linear h₁ hd hd1 hR ha han D hD x)
    (local_linear h₂ hd hd1 hR hb hbn D hD y)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hK
  exact add_le_add
    (le_mul_of_one_le_left (mass_nonneg _ _ _ _ _ _) (by exact_mod_cast tri_pos hl₀))
    (le_mul_of_one_le_left (mass_nonneg _ _ _ _ _ _) (by
      exact_mod_cast Nat.sub_pos_of_lt (tri_strict hl)))

lemma mixed_zero {K : ℝ} (hd : d < p) (hd₀ : 1 ≤ d)
    (hb : 1 ≤ b) (hbn : b ≤ n) (hK : 0 ≤ K)
    (h₂ : Linear p d (n-b) K) : Mixed p d n 0 a b K := by
  intro R hR ι inst D hD x y _
  have hz : tri 0 = 0 := rfl
  simp only [bil,hmono,bill,hz,pow_zero,one_mul,tsub_zero,Nat.cast_zero,zero_mul,zero_add]
  exact (local_linear h₂ hd hd₀ hR hb hbn D hD y).trans
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (mass_nonneg _ _ _ _ _ _) (by exact_mod_cast tri_pos hd₀)) hK)

def charge (p d : ℕ) (e C : ℝ) (n r l b : ℕ) :=
  C * (p:ℝ)^(e*n - gain d e r l * b)

def fee (p d : ℕ) (e : ℝ) (b : ℕ) := (p:ℝ)^(e/(2*d)*b)

lemma charge_pos (d : ℕ) (e : ℝ) {C : ℝ} (hC : 0<C) (n r l b : ℕ) :
    0 < charge p d e C n r l b := by
  have := (Fact.out : p.Prime).pos
  unfold charge
  positivity

lemma fee_pos (d : ℕ) (e : ℝ) (b : ℕ) : 0 < fee p d e b := by
  have := (Fact.out : p.Prime).pos
  unfold fee
  positivity

lemma charge_step (n r : ℕ) (e C : ℝ)
    (hl₀ : 1 ≤ l) (hl : l < d) (ha : l*a = (d-l+1)*b) :
    charge p d e C n (r+1) l b ^ (d-l+1) =
      (fee p d e b * charge p d e C n r (d-l) a) *
        (fee p d e b * charge p d e C n r (l-1) b)^(d-l) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he : (l:ℝ)*a = (((d-l:ℕ):ℝ)+1)*b := by exact_mod_cast ha
  have h₀ : 0 < (l:ℝ) := by positivity
  have h₁ : 0 < ((d-l:ℕ):ℝ)+1 := by positivity
  have hu : (gain d e r (d-l) / l) * b * (((d-l:ℕ):ℝ)+1) =
      gain d e r (d-l) * a := by
    field_simp
    linear_combination (gain d e r (d-l)) * (-he)
  have hv : ((d-l:ℕ):ℝ) / (((d-l:ℕ):ℝ)+1) * gain d e r (l-1) * b *
      (((d-l:ℕ):ℝ)+1) = ((d-l:ℕ):ℝ) * gain d e r (l-1) * b := by field_simp
  have hx : (e*n-gain d e (r+1) l*b)*((d-l+1:ℕ):ℝ) =
      (e/(2*d)*b + (e*n-gain d e r (d-l)*a)) +
      (e/(2*d)*b + (e*n-gain d e r (l-1)*b))*((d-l:ℕ):ℝ) := by
    rw [gain, if_neg (show l≠0 by omega), Nat.cast_add, Nat.cast_one]
    linear_combination -hu - hv
  unfold charge fee
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, hx,
    Real.rpow_add hp, Real.rpow_mul_natCast hp.le, Real.rpow_add hp, Real.rpow_add hp,
    pow_succ C]
  ring

end PrimePowerVM
end
end PPStart

section PPPairSum
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

variable {p R n d l : ℕ} [Fact p.Prime]
  {ι : Type} [Fintype ι]

lemma mixed_root_sum {K : ℝ}
    (hn : 1 ≤ n) (_hl₀ : 1 ≤ l) (hl : l < d)
    (hK : 0 ≤ K) (hM : Mixed p d n l 1 1 K)
    (hR : d * n ≤ R) (D : Packet ι d) (hD : regular p D.φ) :
    (∑ i ∈ range p, ∑ j ∈ range p,
      if i ≠ j then bil p R n l D 1 1 i j else 0) ≤
      K * ((p : ℝ) * p * tri d * mass p R n D 0 0) := by
  let m (i : ℕ) := mass p R n D 1 (i : ℤ)
  let m₀ := mass p R n D 0 0
  have hp : (0 : ℝ) < p := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hm (i : ℕ) : 0 ≤ m i :=
    mass_nonneg p R n D 1 i
  have hsum : (∑ i ∈ range p, m i) = m₀ * (p : ℝ) := by
    have h := mass_mean (a := 0) (c := 1) (n := n)
      p R D 0 (by omega) hn
    have h' : (∑ i ∈ range p, m i) / (p : ℝ) = m₀ := by
      simpa only [m, m₀, center, Nat.sub_zero, pow_zero, pow_one,
        one_mul, zero_add] using h
    exact (div_eq_iff hp.ne').mp h'
  have hrow (i : ℕ) :
      (∑ j ∈ range p, bill d l (m i) (m j)) =
        (p : ℝ) * ((tri l : ℝ) * m i) +
        ((tri d - tri l : ℕ) : ℝ) * (m₀ * p) := by
    unfold bill
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, hsum]
  have hbill :
      (∑ i ∈ range p, ∑ j ∈ range p, bill d l (m i) (m j)) =
        (p : ℝ) * p * tri d * m₀ := by
    simp_rw [hrow]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum,
      sum_const, card_range, nsmul_eq_mul,
      Nat.cast_sub (interp_tri_mono hl.le)]
    ring
  calc
    (∑ i ∈ range p, ∑ j ∈ range p,
        if i ≠ j then bil p R n l D 1 1 i j else 0)
        ≤ ∑ i ∈ range p, ∑ j ∈ range p,
            K * bill d l (m i) (m j) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases hij : i ≠ j
      · rw [if_pos hij]
        apply hM R hR D hD (i : ℤ) (j : ℤ)
        intro he
        rw [Int.cast_natCast, Int.cast_natCast] at he
        have hv := congrArg (fun z : ZMod p => z.val) he
        change (i : ZMod p).val = (j : ZMod p).val at hv
        rw [ZMod.val_natCast_of_lt (mem_range.mp hi),
            ZMod.val_natCast_of_lt (mem_range.mp hj)] at hv
        exact hij hv
      · rw [if_neg hij]
        apply mul_nonneg hK
        unfold bill
        exact add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (hm i))
          (mul_nonneg (Nat.cast_nonneg _) (hm j))
    _ = K * ((p : ℝ) * p * tri d * m₀) := by
      rw [← hbill, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]

end PrimePowerVM
end
end PPPairSum

section PPMoment
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate Classical

noncomputable section

namespace PrimePowerMoment

abbrev Vec (A : Finset ℕ) (s : ℕ) := Fin s → ↥A

def score (A : Finset ℕ) (k s : ℕ) (x : Vec A s) : ℕ :=
  ∑ i, (x i : ℕ)^k

def solutions (A : Finset ℕ) (k s : ℕ) :
    Finset (Vec A s × Vec A s) :=
  univ.filter fun z => score A k s z.1 = score A k s z.2

def wave (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)

def powerSum (A : Finset ℕ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ A.image (fun n => -((n^k : ℕ) : ℤ)), wave m t

lemma wave_continuous (m : ℤ) : Continuous (wave m) := by
  unfold wave
  fun_prop

lemma wave_orth (m : ℤ) :
    intervalIntegral (wave m) (0 : ℝ) 1 volume =
      if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    rw [show wave 0 = fun _ => 1 by ext t; simp [wave]]
    simp
  · have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      simpa only [Ne, Complex.ofReal_eq_zero] using Real.pi_ne_zero
    have hc : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero hmc
        (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
    have he (t : ℝ) :
        wave m t =
          Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * t) := by
      unfold wave
      congr 1
      push_cast
      ring
    have hi :
        intervalIntegral (wave m) (0 : ℝ) 1 volume =
          ∫ t in (0 : ℝ)..1,
            Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * t) :=
      intervalIntegral.integral_congr fun t _ => he t
    rw [hi, integral_exp_mul_complex hc]
    simp [hm, Complex.exp_int_mul_two_pi_mul_I]

lemma neg_wave_prod {ι : Type*}
    (T : Finset ι) (n : ι → ℕ) (t : ℝ) :
    (∏ i ∈ T, wave (-(n i : ℤ)) t) =
      wave (-((∑ i ∈ T, n i : ℕ) : ℤ)) t := by
  induction T using Finset.induction_on with
  | empty => simp [wave]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

lemma wave_pair (a b : ℕ) (t : ℝ) :
    wave (-(a : ℤ)) t * conj (wave (-(b : ℤ)) t) =
      wave ((b : ℤ) - (a : ℤ)) t := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma powerSum_pow (A : Finset ℕ) (k s : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    powerSum A k t ^ s =
      ∑ x : Vec A s, wave (-(score A k s x : ℤ)) t := by
  have hinj : Function.Injective (fun n : ℕ => -((n^k : ℕ) : ℤ)) := by
    intro a b hab
    change -((a^k : ℕ) : ℤ) = -((b^k : ℕ) : ℤ) at hab
    exact Nat.pow_left_injective (show k ≠ 0 by omega)
      (Int.ofNat_inj.mp (neg_inj.mp hab))
  have he :
      powerSum A k t =
        ∑ a : ↥A, wave (-(((a : ℕ)^k : ℕ) : ℤ)) t := by
    unfold powerSum
    rw [Finset.sum_image hinj.injOn]
    exact (Finset.sum_coe_sort A
      (fun n : ℕ => wave (-((n^k : ℕ) : ℤ)) t)).symm
  rw [he, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact neg_wave_prod univ (fun i : Fin s => (x i : ℕ)^k) t

lemma square_point {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (t : ℝ) :
    ((‖∑ i, wave (-(m i : ℤ)) t‖^2 : ℝ) : ℂ) =
      ∑ z : ι × ι, wave ((m z.2 : ℤ) - (m z.1 : ℤ)) t := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact wave_pair (m i) (m j) t

lemma ofReal_cancel {x y : ℝ} (h : (x : ℂ) = (y : ℂ)) :
    x = y := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

lemma square_integral_eq {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    intervalIntegral
      (fun t : ℝ => ‖∑ i, wave (-(m i : ℤ)) t‖^2)
      (0 : ℝ) 1 volume =
    (((univ : Finset (ι × ι)).filter
      (fun z => m z.1 = m z.2)).card : ℝ) := by
  let d : ι × ι → ℤ := fun z => (m z.2 : ℤ) - (m z.1 : ℤ)
  have hi : ∀ z ∈ (univ : Finset (ι × ι)),
      IntervalIntegrable (wave (d z)) volume (0 : ℝ) 1 :=
    fun z _ => (wave_continuous (d z)).intervalIntegrable 0 1
  have hterm (z : ι × ι) :
      intervalIntegral (wave (d z)) (0 : ℝ) 1 volume =
        if m z.1 = m z.2 then (1 : ℂ) else 0 := by
    rw [wave_orth]
    have hd : d z = 0 ↔ m z.1 = m z.2 := by
      unfold d
      omega
    simp only [hd]
  apply ofReal_cancel
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_natCast]
  calc
    _ = intervalIntegral
          (fun t : ℝ => ∑ z : ι × ι, wave (d z) t)
          (0 : ℝ) 1 volume := by
      exact intervalIntegral.integral_congr fun t _ => square_point m t
    _ = ∑ z : ι × ι,
          intervalIntegral (wave (d z)) (0 : ℝ) 1 volume := by
      exact intervalIntegral.integral_finsetSum
        (f := fun z => wave (d z)) hi
    _ = _ := by
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem powerMoment_eq (A : Finset ℕ) (k s : ℕ) (hk : 1 ≤ k) :
    intervalIntegral
      (fun α : ℝ =>
        ‖Finset.sum (A.image (fun x => -((x^k : ℕ) : ℤ)))
          (fun m => Complex.exp
            (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ (2*s))
      (0 : ℝ) 1 MeasureTheory.volume =
      ((solutions A k s).card : ℝ) := by
  change intervalIntegral
    (fun α : ℝ => ‖powerSum A k α‖ ^ (2*s))
    (0 : ℝ) 1 volume = _
  calc
    _ = intervalIntegral
          (fun α : ℝ =>
            ‖∑ x : Vec A s, wave (-(score A k s x : ℤ)) α‖^2)
          (0 : ℝ) 1 volume := by
      refine intervalIntegral.integral_congr fun α _ => ?_
      rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow,
        powerSum_pow A k s hk α]
    _ = _ := square_integral_eq (score A k s)

end PrimePowerMoment
end
end PPMoment

section PPCollisions
open Finset
open scoped Classical

noncomputable section

namespace PrimePowerMoment

def vectorScore (A : Finset ℕ) (k s : ℕ)
    (x : Vec A s) (i : Fin k) : ℕ :=
  score A (i.val+1) s x

def fullSolutions (A : Finset ℕ) (k s : ℕ) :
    Finset (Vec A s × Vec A s) :=
  univ.filter fun z =>
    vectorScore A k s z.1 = vectorScore A k s z.2

private lemma collision_count {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (T : Finset Y) (hf : ∀ x, f x ∈ T) :
    ((univ : Finset (X × X)).filter
      (fun z => f z.1 = f z.2)).card =
    ∑ b ∈ T, ((univ : Finset X).filter (fun x => f x = b)).card ^ 2 := by
  let R := (univ : Finset (X × X)).filter
    (fun z => f z.1 = f z.2)
  have hm : Set.MapsTo (fun z : X × X => f z.1) (↑R : Set (X × X))
      (↑T : Set Y) := fun z _ => hf z.1
  change R.card = _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he :
      R.filter (fun z => f z.1 = b) =
      ((univ : Finset X).filter (fun x => f x = b)) ×ˢ
      ((univ : Finset X).filter (fun x => f x = b)) := by
    ext z
    simp only [R, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨heq, hx⟩
      exact ⟨hx, heq.symm.trans hx⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hx.trans hy.symm, hx⟩
  rw [he, Finset.card_product, pow_two]

private lemma collision_refinement
    {X Y Z : Type*} [Fintype X] [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : X → Z)
    (B : Finset Z) (hg : ∀ x, g x ∈ B) :
    ((univ : Finset (X × X)).filter
      (fun z => f z.1 = f z.2)).card ≤
    B.card * ((univ : Finset (X × X)).filter
      (fun z => (f z.1, g z.1) = (f z.2, g z.2))).card := by
  let T := (univ : Finset X).image f
  have hf (x : X) : f x ∈ T := mem_image_of_mem f (mem_univ x)
  have hfg (x : X) : (f x, g x) ∈ T ×ˢ B :=
    mem_product.mpr ⟨hf x, hg x⟩
  rw [collision_count f T hf,
      collision_count (fun x => (f x, g x)) (T ×ˢ B) hfg,
      Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  let S := (univ : Finset X).filter (fun x => f x = b)
  have hs : S.card = ∑ c ∈ B, (S.filter (fun x => g x = c)).card :=
    Finset.card_eq_sum_card_fiberwise (s := S) (t := B) (f := g)
      (fun x _ => hg x)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) B
    (fun _ => 1) (fun c => (S.filter (fun x => g x = c)).card)
  have hbound :
      S.card ^ 2 ≤
        B.card * ∑ c ∈ B, (S.filter (fun x => g x = c)).card ^ 2 := by
    rw [hs]
    simpa only [one_mul, one_pow, Finset.sum_const,
      Nat.nsmul_eq_mul, mul_one] using hc
  simpa only [S, Finset.filter_filter, Prod.mk.injEq] using hbound

private lemma lower_degree_sum (k : ℕ) (hk : 1 ≤ k) :
    (∑ i : Fin (k-1), (i.val+1)) = k*(k-1)/2 := by
  calc
    _ = ∑ i ∈ range (k-1), (i+1) :=
      Fin.sum_univ_eq_sum_range (fun i => i+1) (k-1)
    _ = ∑ i ∈ range k, i := by
      have he := Finset.sum_range_succ' (fun i : ℕ => i) (k-1)
      simpa only [show k-1+1 = k by omega, add_zero] using he.symm
    _ = _ := Finset.sum_range_id k

private def lowerBox (M k s : ℕ) : Finset (Fin (k-1) → ℕ) :=
  Fintype.piFinset fun i : Fin (k-1) =>
    range ((s+1) * M^(i.val+1))

private lemma lowerBox_card (M k s : ℕ) (hk : 1 ≤ k) :
    (lowerBox M k s).card = (s+1)^(k-1) * M^(k*(k-1)/2) := by
  simp only [lowerBox, Fintype.card_piFinset, Finset.card_range]
  rw [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, lower_degree_sum k hk]

private lemma score_upper {A : Finset ℕ} {M : ℕ}
    (hA : A ⊆ Icc 1 M) (j s : ℕ) (x : Vec A s) :
    score A j s x ≤ s * M^j := by
  unfold score
  calc
    _ ≤ ∑ _i : Fin s, M^j := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Nat.pow_le_pow_left (mem_Icc.mp (hA (x i).property)).2 j
    _ = s * M^j := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Nat.nsmul_eq_mul]

theorem solutions_le_full_strong {A : Finset ℕ} {M : ℕ}
    (hA : A ⊆ Icc 1 M) (hM : 1 ≤ M)
    (k s : ℕ) (hk : 1 ≤ k) :
    (solutions A k s).card ≤
      (s+1)^(k-1) * M^(k*(k-1)/2) * (fullSolutions A k s).card := by
  let lo : Vec A s → Fin (k-1) → ℕ :=
    fun x i => score A (i.val+1) s x
  have hlo (x : Vec A s) : lo x ∈ lowerBox M k s := by
    unfold lowerBox
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    have hpos : 0 < M^(i.val+1) :=
      pow_pos (show 0 < M by omega) _
    have hscore := score_upper hA (i.val+1) s x
    change score A (i.val+1) s x < (s+1)*M^(i.val+1)
    rw [Nat.add_mul, one_mul]
    omega
  let R := (univ : Finset (Vec A s × Vec A s)).filter
    (fun z => (score A k s z.1, lo z.1) =
              (score A k s z.2, lo z.2))
  have hR : R ⊆ fullSolutions A k s := by
    intro z hz
    have he : (score A k s z.1, lo z.1) =
        (score A k s z.2, lo z.2) := (mem_filter.mp hz).2
    have htop : score A k s z.1 = score A k s z.2 :=
      congrArg Prod.fst he
    have hlow : lo z.1 = lo z.2 := congrArg Prod.snd he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val < k-1
    · exact congrFun hlow ⟨i.val, hi⟩
    · have hi' : i.val+1 = k := by omega
      simpa only [vectorScore, hi'] using htop
  have hcount : (solutions A k s).card ≤ (lowerBox M k s).card * R.card :=
    collision_refinement (score A k s) lo (lowerBox M k s) hlo
  rw [lowerBox_card M k s hk] at hcount
  exact hcount.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hR))

end PrimePowerMoment
end
end PPCollisions

section PPResidue
open Finset
open scoped BigOperators ComplexConjugate Classical

noncomputable section

namespace PrimePowerMoment

def residueScore (A : Finset ℕ) (k s Q : ℕ) (x : Vec A s) :
    Fin k → ZMod Q :=
  fun i => (vectorScore A k s x i : ZMod Q)

def residueSolutions (A : Finset ℕ) (k s Q : ℕ) :
    Finset (Vec A s × Vec A s) :=
  univ.filter fun z =>
    residueScore A k s Q z.1 = residueScore A k s Q z.2

def residueDot {k Q : ℕ} (α v : Fin k → ZMod Q) : ZMod Q :=
  ∑ i, v i * α i

def residueSum (A : Finset ℕ) {k Q : ℕ} [NeZero Q]
    (α : Fin k → ZMod Q) : ℂ :=
  ∑ x : ↥A, ZMod.stdAddChar
    (∑ i, α i * ((x : ℕ) : ZMod Q)^(i.val+1))

private lemma stdChar_sum {ι : Type*} {Q : ℕ} [NeZero Q]
    (T : Finset ι) (f : ι → ZMod Q) :
    ZMod.stdAddChar (∑ i ∈ T, f i) =
      ∏ i ∈ T, ZMod.stdAddChar (f i) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty,
      AddChar.map_zero_eq_one]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
        AddChar.map_add_eq_mul, ih]

private lemma stdChar_conj {Q : ℕ} [NeZero Q] (x : ZMod Q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (↑(ZMod.toCircle x) : ℂ) =
    (↑(ZMod.toCircle (-x)) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma residue_orth {k Q : ℕ} [NeZero Q] (v : Fin k → ZMod Q) :
    (∑ α : Fin k → ZMod Q, ZMod.stdAddChar (residueDot α v)) =
      if v = 0 then (Fintype.card (Fin k → ZMod Q) : ℂ) else 0 := by
  by_cases hv : v = 0
  · subst v
    simp [residueDot, AddChar.map_zero_eq_one]
  · rw [ite_eq_right hv]
    have hex : ∃ i : Fin k, v i ≠ 0 := by
      by_contra h
      apply hv
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have hz : (∑ a : ZMod Q, ZMod.stdAddChar (v i * a)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q hi)
    calc
      _ = ∏ j : Fin k, ∑ a : ZMod Q, ZMod.stdAddChar (v j * a) := by
        rw [Fintype.prod_sum (κ := fun _ : Fin k => ZMod Q)
          (fun j : Fin k => fun a : ZMod Q => ZMod.stdAddChar (v j * a))]
        refine Finset.sum_congr rfl fun α _ => ?_
        exact stdChar_sum univ (fun j => v j * α j)
      _ = 0 := Finset.prod_eq_zero (mem_univ i) hz

lemma residueSum_pow (A : Finset ℕ) (s : ℕ) {k Q : ℕ}
    [NeZero Q] (α : Fin k → ZMod Q) :
    residueSum A α ^ s =
      ∑ x : Vec A s, ZMod.stdAddChar
        (residueDot α (residueScore A k s Q x)) := by
  unfold residueSum
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← stdChar_sum, Finset.sum_comm]
  apply congrArg (fun z : ZMod Q => ZMod.stdAddChar z)
  unfold residueDot
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold residueScore vectorScore score
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_pow, mul_comm]

lemma residue_pair {k Q : ℕ} [NeZero Q]
    (α u v : Fin k → ZMod Q) :
    ZMod.stdAddChar (residueDot α u) *
      conj (ZMod.stdAddChar (residueDot α v)) =
      ZMod.stdAddChar (residueDot α (u-v)) := by
  rw [stdChar_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  simp only [residueDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma residue_point (A : Finset ℕ) (s : ℕ) {k Q : ℕ}
    [NeZero Q] (α : Fin k → ZMod Q) :
    ((‖residueSum A α‖^(2*s) : ℝ) : ℂ) =
      ∑ z : Vec A s × Vec A s,
        ZMod.stdAddChar (residueDot α
          (residueScore A k s Q z.1 - residueScore A k s Q z.2)) := by
  rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow,
      Complex.ofReal_pow, ← Complex.mul_conj',
      residueSum_pow, map_sum, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  exact residue_pair α
    (residueScore A k s Q x) (residueScore A k s Q y)

theorem residueMoment_eq (A : Finset ℕ) (k s Q : ℕ) [NeZero Q] :
    (∑ α : Fin k → ZMod Q, ‖residueSum A α‖^(2*s)) /
      (Fintype.card (Fin k → ZMod Q) : ℝ) =
    ((residueSolutions A k s Q).card : ℝ) := by
  have hpos : 0 < (Fintype.card (Fin k → ZMod Q) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  apply (div_eq_iff hpos.ne').mpr
  apply ofReal_cancel
  simp only [Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simp_rw [residue_point A s]
  rw [Finset.sum_comm]
  simp_rw [residue_orth, sub_eq_zero]
  unfold residueSolutions
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma fullSolutions_subset_residueSolutions
    (A : Finset ℕ) (k s Q : ℕ) :
    fullSolutions A k s ⊆ residueSolutions A k s Q := by
  intro z hz
  have he : vectorScore A k s z.1 = vectorScore A k s z.2 :=
    (Finset.mem_filter.mp hz).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  funext i
  exact congrArg (fun n : ℕ => (n : ZMod Q)) (congrFun he i)

theorem fullSolutions_le_residueMoment
    (A : Finset ℕ) (k s Q : ℕ) [NeZero Q] :
    ((fullSolutions A k s).card : ℝ) ≤
      (∑ α : Fin k → ZMod Q,
        ‖∑ x : ↥A, ZMod.stdAddChar
          (∑ i, α i * ((x : ℕ) : ZMod Q)^(i.val+1))‖^(2*s)) /
      (Fintype.card (Fin k → ZMod Q) : ℝ) := by
  change ((fullSolutions A k s).card : ℝ) ≤
    (∑ α : Fin k → ZMod Q, ‖residueSum A α‖^(2*s)) /
      (Fintype.card (Fin k → ZMod Q) : ℝ)
  rw [residueMoment_eq]
  exact_mod_cast Finset.card_le_card
    (fullSolutions_subset_residueSolutions A k s Q)

end PrimePowerMoment

end
end PPResidue

section PPRoot
open Finset
open scoped BigOperators Classical

noncomputable section

namespace PrimePowerMoment

lemma coarse_split {ι : Type*} (T : Finset ι) (F : ι → ℂ)
    {r : ℕ} (hr : 1 ≤ r) :
    ‖∑ i ∈ T, F i‖ ^ (2*r) ≤
      (T.card : ℝ) ^ (2*r-1) * ∑ i ∈ T, ‖F i‖ ^ (2*r) := by
  have hn : 1 ≤ 2*r := by omega
  have h := Real.rpow_sum_le_const_mul_sum_rpow T
    (fun i => ‖F i‖) (p := ((2*r : ℕ) : ℝ))
    (by exact_mod_cast hn)
  have he : ((2*r : ℕ) : ℝ) - 1 = ((2*r-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [he] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T F) (2*r)).trans ?_
  simpa only [abs_norm, Real.rpow_natCast] using h

lemma root_split (F : ℕ → ℂ) {p s u : ℕ}
    (hp : 17 ≤ p) (_hs : 3 ≤ s) (_hu : 0 < u) (hus : u < s) :
    ‖∑ i ∈ range p, F i‖ ^ (2*s) ≤
      (4 : ℝ)^s * (∑ i ∈ range p, ‖F i‖ ^ (2*s)) +
      (p : ℝ)^(2*s+2*u) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then ‖F i‖^(2*u) * ‖F j‖^(2*(s-u)) else 0) := by
  have hp0 : 0 < p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (range p)
    (fun i => ‖F i‖) ⟨0, mem_range.mpr hp0⟩
  let c : ℕ → ℕ → ℝ := fun a b =>
    if a ≠ b then ‖F a‖^(2*u) * ‖F b‖^(2*(s-u)) else 0
  have hc (a b : ℕ) : 0 ≤ c a b := by
    dsimp only [c]
    split <;> positivity
  have hC : 0 ≤ ∑ a ∈ range p, ∑ b ∈ range p, c a b :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => hc a b
  have hd : 0 ≤ (4 : ℝ)^s * (∑ i ∈ range p, ‖F i‖^(2*s)) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  change ‖∑ i ∈ range p, F i‖ ^ (2*s) ≤
    (4 : ℝ)^s * (∑ i ∈ range p, ‖F i‖^(2*s)) +
    (p : ℝ)^(2*s+2*u) * (∑ a ∈ range p, ∑ b ∈ range p, c a b)
  by_cases h : ∃ i ∈ range p, i ≠ j ∧ ‖F j‖ < (p : ℝ) * ‖F i‖
  · obtain ⟨i, hi, hij, hlarge⟩ := h
    have ht : ‖∑ a ∈ range p, F a‖ ≤ (p : ℝ) * ‖F j‖ := by
      calc
        _ ≤ ∑ a ∈ range p, ‖F a‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ range p, ‖F j‖ := sum_le_sum hmax
        _ = _ := by simp
    have hpair :
        ‖F i‖^(2*u) * ‖F j‖^(2*(s-u)) ≤
          ∑ a ∈ range p, ∑ b ∈ range p, c a b := by
      calc
        _ = c i j := by simp [c, hij]
        _ ≤ ∑ b ∈ range p, c i b :=
          single_le_sum (f := c i) (fun b _ => hc i b) hj
        _ ≤ ∑ a ∈ range p, ∑ b ∈ range p, c a b :=
          single_le_sum (f := fun a => ∑ b ∈ range p, c a b)
            (fun a _ => sum_nonneg fun b _ => hc a b) hi
    refine le_trans ?_ (le_add_of_nonneg_left hd)
    calc
      _ ≤ ((p : ℝ) * ‖F j‖)^(2*s) :=
        pow_le_pow_left₀ (norm_nonneg _) ht _
      _ = (p : ℝ)^(2*s) * (‖F j‖^(2*u) * ‖F j‖^(2*(s-u))) := by
        rw [mul_pow, ← pow_add, show 2*u + 2*(s-u) = 2*s by omega]
      _ ≤ (p : ℝ)^(2*s) *
          (((p : ℝ) * ‖F i‖)^(2*u) * ‖F j‖^(2*(s-u))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hlarge.le _) (by positivity))
          (by positivity)
      _ = (p : ℝ)^(2*s+2*u) *
          (‖F i‖^(2*u) * ‖F j‖^(2*(s-u))) := by
        rw [mul_pow, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpair (by positivity)
  · have hrest :
        (p : ℝ) * (∑ a ∈ (range p).erase j, ‖F a‖) ≤
          (p : ℝ) * ‖F j‖ := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _a ∈ (range p).erase j, ‖F j‖ := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨haj, ha'⟩ := mem_erase.mp ha
          exact le_of_not_gt fun hlt => h ⟨a, ha', haj, hlt⟩
        _ ≤ ∑ _a ∈ range p, ‖F j‖ :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            (fun _ _ _ => norm_nonneg _)
        _ = _ := by simp
    have hr : (∑ a ∈ (range p).erase j, ‖F a‖) ≤ ‖F j‖ :=
      le_of_mul_le_mul_left hrest hpR
    have ht : ‖∑ a ∈ range p, F a‖ ≤ 2 * ‖F j‖ := by
      calc
        _ ≤ ∑ a ∈ range p, ‖F a‖ := norm_sum_le _ _
        _ = ‖F j‖ + ∑ a ∈ (range p).erase j, ‖F a‖ :=
          (add_sum_erase (range p) (fun a => ‖F a‖) hj).symm
        _ ≤ ‖F j‖ + ‖F j‖ := add_le_add_right hr _
        _ = _ := (two_mul _).symm
    have hsingle : ‖F j‖^(2*s) ≤ ∑ a ∈ range p, ‖F a‖^(2*s) :=
      single_le_sum (f := fun a => ‖F a‖^(2*s)) (fun _ _ => by positivity) hj
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (by positivity) hC))
    calc
      _ ≤ (2 * ‖F j‖)^(2*s) :=
        pow_le_pow_left₀ (norm_nonneg _) ht _
      _ = (4 : ℝ)^s * ‖F j‖^(2*s) := by
        rw [mul_pow, pow_mul (2 : ℝ) 2 s]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)

end PrimePowerMoment
end
end PPRoot

section PPValSplit
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

variable {p R n d l : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma root_val_split (hp : 17 ≤ p) (hn : 1 ≤ n)
    (hl₀ : 1 ≤ l) (hl : l < d)
    (D : Packet ι d) (α : Freq p R d) :
    val n D 0 0 α ^ tri d ≤
      (4 : ℝ)^tri d / (p : ℝ)^tri d *
        (∑ i ∈ range p, val n D 1 (i : ℤ) α ^ tri d) +
      (p : ℝ)^(2*tri d + 2*tri l) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then
            hmono d l (val n D 1 (i : ℤ) α) (val n D 1 (j : ℤ) α)
          else 0) := by
  have hp0 : 0 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ (p : ℝ) := by
    exact_mod_cast (show 1 ≤ p by omega)
  have hs : 3 ≤ tri d :=
    show tri 2 ≤ tri d from interp_tri_mono (by omega)
  have hu : tri l < tri d := tri_strict hl
  let q : ℝ := (p : ℝ)^(n-1)
  let F : ℕ → ℂ := fun i => amp n D 1 (i : ℤ) α
  let X : ℕ → ℝ := fun i => val n D 1 (i : ℤ) α
  let A : ℝ := ∑ i ∈ range p, X i ^ tri d
  let M : ℝ := ∑ i ∈ range p, ∑ j ∈ range p,
    if i ≠ j then hmono d l (X i) (X j) else 0
  have hq : 0 < q := pow_pos hp0 _
  have hpn : (p : ℝ)^n = q * (p : ℝ) := by
    dsimp only [q]
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hsplit : amp n D 0 0 α = ∑ i ∈ range p, F i := by
    simpa [F, center] using
      amp_split n D (show 0 ≤ (1 : ℕ) by omega) 0 α
  have hpow (i r : ℕ) : ‖F i‖^(2*r) = q^r * X i^r := by
    have h0 : q * X i = ‖F i‖^2 := by
      change q * (‖F i‖^2 / q) = ‖F i‖^2
      rw [mul_comm, div_mul_cancel₀ _ hq.ne']
    rw [pow_mul, ← mul_pow, h0]
  have hA :
      (∑ i ∈ range p, ‖F i‖^(2*tri d)) = q^tri d * A := by
    dsimp only [A]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => hpow i (tri d)
  have hM :
      (∑ i ∈ range p, ∑ j ∈ range p,
        if i ≠ j then ‖F i‖^(2*tri l) * ‖F j‖^(2*(tri d-tri l))
        else 0) = q^tri d * M := by
    dsimp only [M]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [if_pos hij, if_pos hij, hpow, hpow, hmono]
      have hqpow : q^tri d = q^tri l * q^(tri d-tri l) := by
        rw [← pow_add, Nat.add_sub_of_le hu.le]
      rw [hqpow]
      ring
    · simp [hij]
  have hm : 0 ≤ M := by
    have hx (i : ℕ) : 0 ≤ X i := val_nonneg _ _ _ _ _
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (pow_nonneg (hx i) _) (pow_nonneg (hx j) _)
    · exact le_rfl
  have hroot := PrimePowerMoment.root_split F hp hs (tri_pos hl₀) hu
  rw [← hsplit, hA, hM] at hroot
  have hv : val n D 0 0 α ^ tri d =
      ‖amp n D 0 0 α‖^(2*tri d) / (q^tri d * (p : ℝ)^tri d) := by
    rw [val, Nat.sub_zero, div_pow, ← pow_mul, hpn, mul_pow]
  change val n D 0 0 α ^ tri d ≤
    (4 : ℝ)^tri d / (p : ℝ)^tri d * A +
    (p : ℝ)^(2*tri d + 2*tri l) * M
  rw [hv]
  calc
    _ ≤ (4 : ℝ)^tri d / (p : ℝ)^tri d * A +
        (p : ℝ)^(2*tri d + 2*tri l) / (p : ℝ)^tri d * M := by
      apply (div_le_iff₀ (mul_pos (pow_pos hq _) (pow_pos hp0 _))).mpr
      refine hroot.trans_eq ?_
      field_simp
      <;> ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (one_le_pow₀ hp1)) hm)

lemma root_val_sum_split (p R : ℕ) [Fact p.Prime]
    (hp : 17 ≤ p) (hn : 1 ≤ n)
    (hl₀ : 1 ≤ l) (hl : l < d) (D : Packet ι d) :
    (∑ α : Freq p R d, val n D 0 0 α ^ tri d) ≤
      (4 : ℝ)^tri d / (p : ℝ)^tri d *
        (∑ i ∈ range p, ∑ α : Freq p R d,
          val n D 1 (i : ℤ) α ^ tri d) +
      (p : ℝ)^(2*tri d + 2*tri l) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then bil p R n l D 1 1 (i : ℤ) (j : ℤ) else 0) := by
  refine (sum_le_sum (s := univ)
    (fun (α : Freq p R d) _ => root_val_split hp hn hl₀ hl D α)).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine congrArg₂ (· + ·)
    (congrArg ((4 : ℝ)^tri d / (p : ℝ)^tri d * ·) Finset.sum_comm)
    (congrArg ((p : ℝ)^(2*tri d + 2*tri l) * ·) ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j <;> simp [hij, bil]


end PrimePowerVM
end
end PPValSplit

section PPCoarse
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM
variable {p R n d l a b c r : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma coarse_at (D : Packet ι d) (x : ℤ) (α : Freq p R d)
    (hr : 1 ≤ r) (hac : a ≤ c) (hcn : c ≤ n) :
    val n D a x α ^ r ≤ (p:ℝ)^((c-a)*r) *
      ((∑ j ∈ range (p^(c-a)), val n D c (center p a x j) α ^ r) / (p:ℝ)^(c-a)) := by
  have hp := (Fact.out : p.Prime).pos
  have hc := PrimePowerMoment.coarse_split (range (p^(c-a)))
    (fun j => amp n D c (center p a x j) α) hr
  simp only [card_range, Nat.cast_pow, ← amp_split n D hac x α, pow_mul _ 2 r] at hc
  have hd : (p:ℝ)^(n-a) = (p:ℝ)^(c-a)*(p:ℝ)^(n-c) := by
    rw [← pow_add, show c-a+(n-c)=n-a by omega]
  simp only [val,div_pow,← sum_div,hd]
  refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ ((p:ℝ)^(c-a)*(p:ℝ)^(n-c))^r)).trans_eq ?_
  rw [pow_mul (p:ℝ) (c-a), mul_pow]
  have hh : ((p:ℝ)^(c-a))^(2*r-1) * (p:ℝ)^(c-a) = ((p:ℝ)^(c-a))^r * ((p:ℝ)^(c-a))^r := by
    rw [← pow_succ, ← pow_add, show 2*r-1+1=r+r by omega]
  field_simp
  linear_combination (∑ j ∈ range (p^(c-a)), (‖amp n D c (center p a x j) α‖^2)^r) * hh

lemma coarse_avg {Ω : Type} [Fintype Ω] (V F : Ω → ℝ) (W : ℕ → Ω → ℝ)
    (bill' : ℕ → ℝ) (q B K : ℝ) (m : ℕ) (hF : ∀ α, 0 ≤ F α) (hq : 0 ≤ q)
    (hV : ∀ α, V α ≤ q * ((∑ j ∈ range m, W j α) / m))
    (hB : (∑ j ∈ range m, bill' j) / m = B)
    (hW : ∀ j, (∑ α, W j α * F α) ≤ K * bill' j) :
    (∑ α, V α * F α) ≤ q * K * B := by
  refine (sum_le_sum (s:=univ) (fun α _ => mul_le_mul_of_nonneg_right (hV α) (hF α))).trans ?_
  simp only [mul_assoc,div_mul_eq_mul_div, sum_mul, ← mul_sum, ← sum_div]
  rw [sum_comm]
  have hh := sum_le_sum (s:=range m) (fun j _ => hW j)
  rw [← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)) hq).trans_eq ?_
  rw [mul_div_assoc,hB]

lemma coarse_first {K : ℝ} (ha : 1 ≤ a) (hc : a ≤ c) (hcn : c ≤ n) (hl : 1 ≤ l)
    (h : Mixed p d n l c b K) :
    Mixed p d n l a b ((p:ℝ)^((c-a)*tri l)*K) := by
  intro R hR ι inst D hD x y hxy
  refine coarse_avg (fun α : Freq p R d => val n D a x α ^ tri l)
    (fun α => val n D b y α ^ (tri d-tri l))
    (fun j α => val n D c (center p a x j) α ^ tri l)
    (fun j => bill d l (mass p R n D c (center p a x j)) (mass p R n D b y))
    _ _ K (p^(c-a)) (fun α => pow_nonneg (val_nonneg _ _ _ _ _) _) (by positivity) ?_ ?_ ?_
  · intro α
    rw [Nat.cast_pow]
    exact coarse_at D x α (tri_pos hl) hc hcn
  · rw [Nat.cast_pow]
    exact mass_bill p R D x _ l hc hcn
  · intro j
    exact h R hR D hD _ y (by simpa [center, zero_pow (show a≠0 by omega)] using hxy)

lemma coarse_second {K : ℝ} (hb : 1 ≤ b) (hc : b ≤ c) (hcn : c ≤ n) (hl : l < d)
    (h : Mixed p d n l a c K) :
    Mixed p d n l a b ((p:ℝ)^((c-b)*(tri d-tri l))*K) := by
  intro R hR ι inst D hD x y hxy
  have hp := (Fact.out : p.Prime).pos
  unfold bil hmono
  simp_rw [mul_comm (val n D a x _ ^ tri l)]
  refine coarse_avg (fun α : Freq p R d => val n D b y α ^ (tri d-tri l))
    (fun α => val n D a x α ^ tri l)
    (fun j α => val n D c (center p b y j) α ^ (tri d-tri l))
    (fun j => bill d l (mass p R n D a x) (mass p R n D c (center p b y j)))
    _ _ K (p^(c-b)) (fun α => pow_nonneg (val_nonneg _ _ _ _ _) _) (by positivity) ?_ ?_ ?_
  · intro α
    rw [Nat.cast_pow]
    exact coarse_at D y α (Nat.sub_pos_of_lt (tri_strict hl)) hc hcn
  · unfold bill
    rw [Nat.cast_pow,sum_add_distrib, sum_const, ← mul_sum, card_range, nsmul_eq_mul,
      Nat.cast_pow, add_div, mul_div_assoc ((tri d-tri l:ℕ):ℝ),
      mass_mean p R D y hc hcn, mul_div_cancel_left₀ _ (by positivity)]
  · intro j
    have hne : (x:ZMod p) ≠ (center p b y j:ZMod p) := by
      simpa [center,zero_pow (show b ≠ 0 by omega)] using hxy
    simpa only [bil,hmono,mul_comm] using h R hR D hD _ _ hne

end PrimePowerVM
end
end PPCoarse

section PPDepth
namespace PrimePowerVM

private lemma depth_factor {d r b q : ℕ}
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hq : q ∣ d.factorial) :
    q * d.factorial ^ r ∣ b := by
  rw [pow_succ'] at hb
  exact (Nat.mul_dvd_mul hq (dvd_refl (d.factorial ^ r))).trans hb

lemma depth_initial {d l r b : ℕ}
    (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b) :
    ∃ a : ℕ, l * a = (d - l + 1) * b := by
  obtain ⟨m, hm⟩ :=
    depth_factor hb (Nat.dvd_factorial hl₀ hl.le)
  refine ⟨d.factorial ^ r * ((d - l + 1) * m), ?_⟩
  rw [hm]
  ring

lemma depth_cross_dvd {d l r a b : ℕ}
    (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b) :
    (d - l) * d.factorial ^ r ∣ a := by
  have hf : l * (d - l) ∣ d.factorial := by
    have h₁ : l ∣ l.factorial :=
      Nat.dvd_factorial hl₀ le_rfl
    have h₂ : d - l ∣ (d - l).factorial :=
      Nat.dvd_factorial (Nat.sub_pos_of_lt hl) le_rfl
    exact (Nat.mul_dvd_mul h₁ h₂).trans
      (Nat.factorial_mul_factorial_dvd_factorial hl.le)
  obtain ⟨m, hm⟩ := depth_factor hb hf
  refine ⟨(d - l + 1) * m, ?_⟩
  apply Nat.mul_left_cancel (show 0 < l from hl₀)
  rw [hab, hm]
  ring

lemma depth_bounds {d l r a b n : ℕ}
    (hd : 2 ≤ d) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb₀ : 1 ≤ b)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b)
    (hn : d ^ (r + 2) * b ≤ n) :
    1 ≤ a ∧
    d.factorial ^ r ∣ a ∧
    d.factorial ^ r ∣ b ∧
    a ≤ d * b ∧
    b ≤ d * a ∧
    d ^ (r + 1) * a ≤ n ∧
    d ^ (r + 1) * b ≤ n := by
  have ha' := depth_cross_dvd hl₀ hl hb hab
  have ha : d.factorial ^ r ∣ a :=
    (Nat.dvd_mul_left _ _).trans ha'
  have hb' : d.factorial ^ r ∣ b := by
    apply dvd_trans _ hb
    rw [pow_succ]
    exact Nat.dvd_mul_right _ _
  have hab' : a ≤ d * b := by
    calc
      a ≤ l * a := Nat.le_mul_of_pos_left _ hl₀
      _ = (d - l + 1) * b := hab
      _ ≤ d * b := Nat.mul_le_mul_right b (by omega)
  have hba' : b ≤ d * a := by
    calc
      b ≤ (d - l + 1) * b :=
        Nat.le_mul_of_pos_left _ (by omega)
      _ = l * a := hab.symm
      _ ≤ d * a := Nat.mul_le_mul_right a hl.le
  have ha₀ : 1 ≤ a := by
    by_contra h
    have hz : a = 0 := by omega
    rw [hz, mul_zero] at hba'
    omega
  have hbnd (x : ℕ) (hx : x ≤ d * b) :
      d ^ (r + 1) * x ≤ n := by
    calc
      d ^ (r + 1) * x ≤ d ^ (r + 1) * (d * b) :=
        Nat.mul_le_mul_left _ hx
      _ = d ^ (r + 2) * b := by
        rw [show r + 2 = (r + 1) + 1 by omega,
          pow_succ d (r + 1), mul_assoc]
      _ ≤ n := hn
  exact ⟨ha₀, ha, hb', hab', hba', hbnd a hab',
    hbnd b (Nat.le_mul_of_pos_left _ (by omega))⟩

lemma depth_small {d r x n : ℕ}
    (hd : 2 ≤ d) (hx : d ^ (r + 1) * x ≤ n) :
    d * x ≤ n := by
  calc
    d * x ≤ d ^ r * (d * x) :=
      Nat.le_mul_of_pos_left _ (pow_pos (show 0 < d by omega) r)
    _ = d ^ (r + 1) * x := by rw [pow_succ, mul_assoc]
    _ ≤ n := hx

lemma depth_shift {d n q t x y m : ℕ}
    (hq : 0 < q) (ht : t ≤ d)
    (hdiv : q * m ∣ x)
    (hlo : q * y ≤ t * x)
    (hx : d * x ≤ n) :
    ∃ z : ℕ, y ≤ z ∧ z ≤ n ∧ q * z = t * x ∧
      z ≤ d * x ∧ m ∣ z := by
  obtain ⟨w, hw⟩ := hdiv
  let z := m * (t * w)
  have hz : q * z = t * x := by
    unfold z
    rw [hw]
    ring
  have hlow : y ≤ z :=
    Nat.le_of_mul_le_mul_left (hlo.trans_eq hz.symm) hq
  have hu : z ≤ d * x := by
    calc
      z ≤ q * z := Nat.le_mul_of_pos_left _ hq
      _ = t * x := hz
      _ ≤ d * x := Nat.mul_le_mul_right x ht
  exact ⟨z, hlow, hu.trans hx, hz, hu, ⟨t * w, rfl⟩⟩

lemma depth_swap {d l r a b n : ℕ}
    (hd : 2 ≤ d) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b)
    (hna : d ^ (r + 1) * a ≤ n) :
    ∃ c : ℕ, b ≤ c ∧ c ≤ n ∧
      (d - l) * c = (l + 1) * a ∧ c ≤ d * a := by
  have hdiv := depth_cross_dvd hl₀ hl hb hab
  have hlo : (d - l) * b ≤ (l + 1) * a := by
    calc
      (d - l) * b ≤ (d - l + 1) * b :=
        Nat.mul_le_mul_right b (by omega)
      _ = l * a := hab.symm
      _ ≤ (l + 1) * a := Nat.mul_le_mul_right a (by omega)
  obtain ⟨c, hbc, hcn, hce, hcu, _⟩ :=
    depth_shift (Nat.sub_pos_of_lt hl)
      (show l + 1 ≤ d by omega)
      hdiv hlo (depth_small hd hna)
  exact ⟨c, hbc, hcn, hce, hcu⟩

lemma depth_lower {d l r a b n : ℕ}
    (hd : 2 ≤ d) (hl₁ : 1 < l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b)
    (hnb : d ^ (r + 1) * b ≤ n) :
    ∃ c' : ℕ, a ≤ c' ∧ c' ≤ n ∧
      (l - 1) * c' = (d - l + 2) * b ∧ c' ≤ d * b := by
  have hdiv : (l - 1) * d.factorial ^ r ∣ b :=
    depth_factor hb
      (Nat.dvd_factorial (show 0 < l - 1 by omega)
        (show l - 1 ≤ d by omega))
  have hlo : (l - 1) * a ≤ (d - l + 2) * b := by
    calc
      (l - 1) * a ≤ l * a :=
        Nat.mul_le_mul_right a (by omega)
      _ = (d - l + 1) * b := hab
      _ ≤ (d - l + 2) * b := Nat.mul_le_mul_right b (by omega)
  obtain ⟨c', hac, hcn, hce, hcu, _⟩ :=
    depth_shift (show 0 < l - 1 by omega)
      (show d - l + 2 ≤ d by omega)
      hdiv hlo (depth_small hd hnb)
  exact ⟨c', hac, hcn, hce, hcu⟩

end PrimePowerVM
end PPDepth

section PPAbsorb
open Finset Filter
open scoped Classical

noncomputable section
namespace PrimePowerVM

lemma linear_mono {p d n : ℕ} [Fact p.Prime] {K T : ℝ}
    (h : Linear p d n K) (hk : K ≤ T) :
    Linear p d n T := by
  intro R hR ι inst D hD
  exact (h R hR D hD).trans
    (mul_le_mul_of_nonneg_right hk (mass_nonneg p R n D 0 0))

lemma absorb_lower_dimensions {p d : ℕ} [Fact p.Prime]
    (hd : 2 ≤ d) {e : ℝ} (he : 0 < e)
    (hD : ∀ i : ℕ, 1 ≤ i → i < d → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Linear p i n (C * (p : ℝ)^(ε * (n : ℝ)))) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ b : ℕ, B ≤ b →
      ∀ i t : ℕ, 1 ≤ i → i < d → t ≤ d*d*b →
        Linear p i t ((p : ℝ)^(e / (2 * (d : ℝ)) * (b : ℝ))) := by
  have hp : 1 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hd0 : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  let a : ℝ := e / (2 * (d : ℝ))
  let δ : ℝ := (a / 2) / ((d : ℝ) * (d : ℝ))
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδmul : δ * ((d : ℝ) * (d : ℝ)) = a / 2 := by
    dsimp only [δ]
    exact div_mul_cancel₀ _ (by positivity)
  have hg : 1 < (p : ℝ)^(a / 2) :=
    Real.one_lt_rpow hp (half_pos ha)
  have hall :
      ∀ᶠ b : ℕ in atTop, ∀ i ∈ Finset.Ico 1 d,
        ∀ t : ℕ, t ≤ d*d*b →
          Linear p i t ((p : ℝ)^(a * (b : ℝ))) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨hi1, hid⟩ := Finset.mem_Ico.mp hi
    obtain ⟨C, _, hC⟩ := hD i hi1 hid δ hδ
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hg
    filter_upwards [eventually_ge_atTop m] with b hb
    intro t ht
    have hc : C ≤ (p : ℝ)^(a / 2 * (b : ℝ)) := by
      rw [Real.rpow_mul_natCast hp0.le]
      exact hm.le.trans (pow_le_pow_right₀ hg.le hb)
    have ht' : (t : ℝ) ≤ (d : ℝ) * (d : ℝ) * (b : ℝ) := by
      exact_mod_cast ht
    have hδt : δ * (t : ℝ) ≤ a / 2 * (b : ℝ) := by
      calc
        _ ≤ δ * ((d : ℝ) * (d : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left ht' hδ.le
        _ = _ := by rw [← mul_assoc, hδmul]
    apply linear_mono (hC t)
    calc
      C * (p : ℝ)^(δ * (t : ℝ)) ≤
          (p : ℝ)^(a / 2 * (b : ℝ)) * (p : ℝ)^(δ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (p : ℝ)^(a / 2 * (b : ℝ) + δ * (t : ℝ)) :=
        (Real.rpow_add hp0 _ _).symm
      _ ≤ (p : ℝ)^(a * (b : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hp.le
        linarith
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro b hb i t hi hid ht
  exact hB b ((le_max_right 1 B).trans hb) i
    (Finset.mem_Ico.mpr ⟨hi, hid⟩) t ht


end PrimePowerVM
end
end PPAbsorb

section PPIter
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p n d B : ℕ} [Fact p.Prime] {e C : ℝ}

def Lower (p d B : ℕ) [Fact p.Prime] (e : ℝ) : Prop :=
  ∀ b : ℕ, B ≤ b → ∀ i t : ℕ, 1 ≤ i → i < d → t ≤ d*d*b → Linear p i t (fee p d e b)

def Smaller (p d n : ℕ) [Fact p.Prime] (e C : ℝ) : Prop :=
  ∀ t < n, Linear p d t (C * (p:ℝ)^(e*t))

lemma smaller_le (hs : Smaller p d n e C) (he : 0 < e) (hC : 0 < C)
    {a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    Linear p d (n-a) (C * (p:ℝ)^(e*n)) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  apply linear_mono (hs _ (by omega : n-a < n))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le n a) he.le)) hC.le

lemma zero_bill (hs : Smaller p d n e C) (he : 0 < e) (hC : 0 < C)
    (hd : d < p) (hd₀ : 2 ≤ d) (r a : ℕ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    Mixed p d n 0 a b (fee p d e b * charge p d e C n r 0 b) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hf : 1 ≤ fee p d e b :=
    Real.one_le_rpow hp (by positivity)
  have hz : gain d e r 0 = e := by cases r <;> simp [gain]
  have heq : charge p d e C n r 0 b = C * (p:ℝ)^(e*((n-b:ℕ):ℝ)) := by
    rw [charge,hz,Nat.cast_sub hbn,mul_sub]
  rw [heq]
  have hpos : 0 ≤ C * (p:ℝ)^(e*((n-b:ℕ):ℝ)) := by positivity
  exact mixed_mono (mixed_zero hd (by omega) hb hbn hpos (hs _ (by omega)))
    (le_mul_of_one_le_left hpos hf)

theorem iterate (hd : d < p) (hd₀ : 2 ≤ d) (he : 0 < e) (hC : 0 < C)
    (hB : 1 ≤ B) (hlow : Lower p d B e) (hs : Smaller p d n e C)
    (r l a b : ℕ) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d^r * B ≤ b) (hdiv : d.factorial^r ∣ b)
    (hab : l*a=(d-l+1)*b) (hn : d^(r+1)*b ≤ n) :
    Mixed p d n l a b (charge p d e C n r l b) := by
  have hpos : 0 < d := by omega
  have hp := (Fact.out : p.Prime).pos
  induction r generalizing l a b with
  | zero =>
    have hb₀ : 1 ≤ b := by simpa using (Nat.mul_le_mul_left (d^0) hB).trans hb
    rw [pow_one] at hn
    have ha : 1 ≤ a := by
      by_contra h
      rw [show a = 0 by omega, mul_zero] at hab
      exact (Nat.mul_pos (by omega : 0 < d-l+1) hb₀).ne' hab.symm
    have han : a ≤ n := calc
      a ≤ l*a := Nat.le_mul_of_pos_left _ hl₀
      _ = (d-l+1)*b := hab
      _ ≤ d*b := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := hn
    have hbn := (Nat.le_mul_of_pos_left b hpos).trans hn
    rw [charge,gain,if_neg (by omega : l ≠ 0),zero_mul,sub_zero]
    exact mixed_start hd hl₀ hl ha han hb₀ hbn (by positivity)
      (smaller_le hs he hC ha han) (smaller_le hs he hC hb₀ hbn)
  | succ r ih =>
    have hBb : B ≤ b := (Nat.le_mul_of_pos_left B (pow_pos hpos _)).trans hb
    have hb₀ := hB.trans hBb
    obtain ⟨ha,hda,hdb,hab',hba',hna,hnb⟩ :=
      depth_bounds hd₀ hl₀ hl hb₀ hdiv hab hn
    have hb' : d^r*B ≤ b :=
      (Nat.mul_le_mul_right B (Nat.pow_le_pow_right hpos (Nat.le_succ r))).trans hb
    have ha' : d^r*B ≤ a := by
      apply Nat.le_of_mul_le_mul_left _ hpos
      rw [← mul_assoc, ← pow_succ']
      exact hb.trans hba'
    have hsmall (i t : ℕ) (hi : 1 ≤ i) (hid : i < d) (ht : t ≤ d*d*b) :=
      hlow b hBb i t hi hid ht
    have hfee : 0 < fee p d e b := fee_pos d e b
    refine mixed_combine hl₀ hl
      (mul_pos hfee (charge_pos d e hC n r (d-l) a))
      (mul_pos hfee (charge_pos d e hC n r (l-1) b))
      (charge_pos d e hC n (r+1) l b) (charge_step n r e C hl₀ hl hab) ?_ ?_
    · obtain ⟨c,hbc,hcn,hce,hcu⟩ := depth_swap hd₀ hl₀ hl hdiv hab hna
      rw [show l+1 = d-(d-l)+1 by omega] at hce
      have hc : c-b ≤ d*d*b :=
        (Nat.sub_le _ _).trans (hcu.trans ((Nat.mul_le_mul_left d hab').trans_eq (mul_assoc _ _ _).symm))
      refine lift_mixed hd (by omega) (by omega) hb₀ hbc hcn hce.le hfee.le
        (hsmall _ _ (by omega) (by omega) hc) ?_
      exact ih (d-l) c a (by omega) (by omega) ha' hda hce hna
    · by_cases h : 1 < l
      · obtain ⟨c,hac,hcn,hce,hcu⟩ := depth_lower hd₀ h hl hdiv hab hnb
        rw [show d-l+2 = d-(l-1)+1 by omega] at hce
        have hc : c-a ≤ d*d*b :=
          (Nat.sub_le _ _).trans (hcu.trans (Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left _ hpos)))
        refine lift_mixed hd (by omega) (by omega) ha hac hcn hce.le hfee.le
          (hsmall _ _ (by omega) (by omega) hc) ?_
        exact ih (l-1) c b (by omega) (by omega) hb' hdb hce hnb
      · rw [show l-1 = 0 by omega]
        exact zero_bill hs he hC hd hd₀ r a hb₀
          ((Nat.le_mul_of_pos_left _ (pow_pos hpos _)).trans hnb)

end PrimePowerVM
end
end PPIter

section PPAssemble
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p d l b n B r : ℕ} [Fact p.Prime] {K C e : ℝ}

lemma root_step (hp : 17 ≤ p) (hd : d < p) (hl₀ : 1 ≤ l) (hl : l < d)
    (hn : 1 ≤ n) (hb : 5*tri d+4 ≤ b) (hK : 0 < K)
    (hlin : Linear p d (n-1) K) (hmix : Mixed p d n l 1 1 (K/(p:ℝ)^b)) :
    Linear p d n K := by
  intro R hR ι _ D hD
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : 3 ≤ tri d := show tri 2 ≤ tri d from interp_tri_mono (by omega)
  let M := mass p R n D 0 0
  have hm : 0 ≤ M := mass_nonneg _ _ _ _ _ _
  have hsum : (∑ i ∈ range p, mass p R n D 1 (i:ℤ)) = M * (p:ℝ) := by
    apply (div_eq_iff hp₀.ne').mp
    simpa [center,M] using mass_mean (a:=0) (c:=1) p R D 0 (by decide) hn
  have hdiag := sum_le_sum (s:=range p) (fun i _ =>
    local_linear hlin hd (by omega) hR (by decide : 1 ≤ 1) hn D hD (i:ℤ))
  rw [← mul_sum, hsum] at hdiag
  have hoff := mixed_root_sum hn hl₀ hl (by positivity) hmix hR D hD
  refine (root_val_sum_split p R hp hn hl₀ hl D).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hdiag (by positivity))
    (mul_le_mul_of_nonneg_left hoff (by positivity))).trans ?_
  have ha := mul_le_mul_of_nonneg_right (scalar_four hp hs) (mul_nonneg hK.le hm)
  have hc := mul_le_mul_of_nonneg_right (scalar_tail hp (tri_strict hl) hb) (mul_nonneg hK.le hm)
  dsimp only [M] at *
  linear_combination ha + hc

lemma small_mixed (hp : 17 ≤ p) (hd : d < p) (hd₀ : 2 ≤ d)
    (he : 0 < e) (hC : 0 < C) (hB : 1 ≤ B)
    (hlow : Lower p d B e) (hs : Smaller p d n e C)
    (hl₀ : 1 ≤ l) (hl : l < d) (hg : (d:ℝ) * tri d + 1 < gain d e r l)
    (hb : d^r * B ≤ b) (hdiv : d.factorial^(r+1) ∣ b) (hn : d^(r+1)*b ≤ n) :
    Mixed p d n l 1 1 (C * (p:ℝ)^(e*n)/(p:ℝ)^b) := by
  obtain ⟨a,hab⟩ := depth_initial hl₀ hl hdiv
  have hpos : 0 < d := by omega
  have hb₀ : 1 ≤ b := hB.trans ((Nat.le_mul_of_pos_left B (pow_pos hpos _)).trans hb)
  have ha₀ : 1 ≤ a := by
    have ht : 0 < l*a := by rw [hab]; exact Nat.mul_pos (by omega) hb₀
    exact Nat.pos_of_mul_pos_left ht
  have had : a ≤ d*b :=
    calc
      a ≤ l*a := Nat.le_mul_of_pos_left _ hl₀
      _ = _ := hab
      _ ≤ d*b := Nat.mul_le_mul_right _ (by omega)
  have hbn := depth_small hd₀ hn
  have hdb := dvd_trans (pow_dvd_pow d.factorial (Nat.le_succ r)) hdiv
  have H := iterate hd hd₀ he hC hB hlow hs r l a b hl₀ hl hb hdb hab hn
  have H' := coarse_second le_rfl hb₀ ((Nat.le_mul_of_pos_left b hpos).trans hbn) hl H
  refine mixed_mono (coarse_first le_rfl ha₀ (had.trans hbn) hl₀ H') ?_
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc := mul_le_mul_of_nonneg_right
    (scalar_gain hp hd₀ had (interp_tri_mono hl.le) hg.le)
    (by positivity : 0 ≤ C*(p:ℝ)^(e*n))
  rw [charge, sub_eq_add_neg, ← neg_mul, Real.rpow_add hp₀]
  convert hc using 1 <;> ring

end PrimePowerVM
end
end PPAssemble

section PPCrude
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

lemma crude_linear {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (n : ℕ) :
    Linear p d n (((p : ℝ)^n)^tri d) := by
  intro R _ ι inst D _
  have ht : 1 ≤ tri d := by
    unfold tri
    have : 2 ≤ d * (d + 1) := by nlinarith
    omega
  have hp := (Fact.out : p.Prime).pos
  have hq : 0 < (p : ℝ)^n := by positivity
  have h (α : Freq p R d) :
      val n D 0 0 α ^ tri d ≤
        ((p : ℝ)^n)^tri d *
          ((∑ j ∈ range (p^n),
            val n D n (center p 0 0 j) α ^ tri d) / (p : ℝ)^n) := by
    have hs : amp n D 0 0 α =
        ∑ j ∈ range (p^n), amp n D n (center p 0 0 j) α := by
      simpa only [Nat.sub_zero] using amp_split n D (Nat.zero_le n) 0 α
    have hc := PrimePowerMoment.coarse_split (range (p^n))
      (fun j => amp n D n (center p 0 0 j) α) ht
    simp only [card_range, Nat.cast_pow, ← hs, pow_mul _ 2 (tri d)] at hc
    simp only [val, Nat.sub_zero, Nat.sub_self, pow_zero, div_one, div_pow]
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hq _) hq]
    refine (mul_le_mul_of_nonneg_right hc hq.le).trans_eq ?_
    rw [mul_right_comm, ← pow_succ,
      show 2 * tri d - 1 + 1 = 2 * tri d by omega, two_mul, pow_add]
    ring
  refine (sum_le_sum (s := univ) (fun α _ => h α)).trans_eq ?_
  rw [← mul_sum, ← sum_div, Finset.sum_comm]
  simp only [mass, L, Nat.sub_zero]


end PrimePowerVM
end
end PPCrude

section PPBase
open Finset Polynomial
open scoped Classical

noncomputable section

namespace PrimePowerVM

lemma regular_one_lift {p : ℕ} (hp : p.Prime)
    {φ : PolynomialFamily 1} (hφ : regular p φ) :
    ∃ (v : ℤ) (G : Polynomial ℤ), ¬ (p : ℤ) ∣ v ∧
      φ 0 = C v * X + C (p : ℤ) * G := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, hu, hmap⟩ := hφ
  let v : ℤ := (u.val : ℤ)
  have hv : (v : ZMod p) = u := by
    simp [v]
  have hv' : ¬ (p : ℤ) ∣ v := by
    intro hd
    exact hu (hv.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr hd))
  have hlin : (φ 0).map (Int.castRingHom (ZMod p)) = C u * X := by
    simpa using hmap 0
  have hzero :
      (φ 0 - C v * X).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, hlin]
    have hv'' : (Int.castRingHom (ZMod p)) v = u := hv
    rw [hv'', sub_self]
  have hd : C (p : ℤ) ∣ φ 0 - C v * X := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have he := congrArg (fun P : Polynomial (ZMod p) => P.coeff i) hzero
    change ((φ 0 - C v * X).map (Int.castRingHom (ZMod p))).coeff i =
      (0 : Polynomial (ZMod p)).coeff i at he
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at he
    exact he
  obtain ⟨G, hG⟩ := hd
  exact ⟨v, G, hv', (sub_eq_iff_eq_add.mp hG).trans (add_comm _ _)⟩

lemma regular_one_diff_dvd {p : ℕ} (hp : p.Prime)
    {φ : PolynomialFamily 1} (hφ : regular p φ) (n : ℕ) (t t' : ℤ) :
    (p : ℤ)^n ∣ (φ 0).eval t - (φ 0).eval t' ↔
      (p : ℤ)^n ∣ t - t' := by
  obtain ⟨v, G, hv, hG⟩ := regular_one_lift hp hφ
  obtain ⟨w, hw⟩ := Polynomial.sub_dvd_eval_sub t t' G
  have hc : IsCoprime (p : ℤ) (v + (p : ℤ)*w) := by
    apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    intro hd
    apply hv
    simpa using dvd_sub hd (dvd_mul_right (p : ℤ) w)
  have hcn : IsCoprime ((p : ℤ)^n) (v + (p : ℤ)*w) := hc.pow_left
  have he :
      (φ 0).eval t - (φ 0).eval t' =
        (t - t') * (v + (p : ℤ)*w) := by
    rw [hG]
    simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    calc
      _ = v * (t - t') + (p : ℤ) * (G.eval t - G.eval t') := by ring
      _ = _ := by rw [hw]; ring
  rw [he]
  exact ⟨hcn.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

lemma scaled_int_zero_iff {p R n : ℕ} (hp : p.Prime) (hn : n ≤ R)
    (z : ℤ) :
    (z : RingP p R) * (p : RingP p R)^(R-n) = 0 ↔
      (p : ℤ)^n ∣ z := by
  have he :
      ((z * (p : ℤ)^(R-n) : ℤ) : ZMod (p^R)) =
        (z : RingP p R) * (p : RingP p R)^(R-n) := by
    simp
  have hpow : (p : ℤ)^R = (p : ℤ)^n * (p : ℤ)^(R-n) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← he, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, hpow]
  exact mul_dvd_mul_iff_right (pow_ne_zero _ hp0)

lemma regular_one_scaled_iff {p R n : ℕ}
    (hp : p.Prime) (hn : n ≤ R)
    {φ : PolynomialFamily 1} (hφ : regular p φ) (t t' : ℤ) :
    ((↑((φ 0).eval t) : RingP p R) - (↑((φ 0).eval t') : RingP p R)) *
      (p : RingP p R)^(R-n) = 0 ↔ (p : ℤ)^n ∣ t - t' := by
  rw [← Int.cast_sub, scaled_int_zero_iff hp hn,
    regular_one_diff_dvd hp hφ n t t']

lemma regular_one_phase_iff {p R n : ℕ}
    (hp : p.Prime) (hn : n ≤ R)
    {φ : PolynomialFamily 1} (hφ : regular p φ) (t t' : ℤ) :
    (∀ α : Freq p R 1, phase n φ t α = phase n φ t' α) ↔
      (p : ℤ)^n ∣ t - t' := by
  have he (α : Freq p R 1) :
      phase n φ t α - phase n φ t' α =
        α 0 * (((↑((φ 0).eval t) : RingP p R) -
          (↑((φ 0).eval t') : RingP p R)) * (p : RingP p R)^(R-n)) := by
    simp only [phase, Fin.sum_univ_one, one_mul]
    ring
  constructor
  · intro h
    apply (regular_one_scaled_iff hp hn hφ t t').mp
    have hh := he (fun _ => 1)
    rw [h (fun _ => 1), sub_self, one_mul] at hh
    exact hh.symm
  · intro hd α
    apply sub_eq_zero.mp
    rw [he, (regular_one_scaled_iff hp hn hφ t t').mpr hd, mul_zero]

end PrimePowerVM

end
end PPBase

section PPOne
open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace PrimePowerVM

variable {p R n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma amp_one_shift (hn : n ≤ R) (D : Packet ι 1)
    (hD : regular p D.φ) (x : ℤ) (α β : Freq p R 1) :
    amp n D n x (α + β) =
      amp n D n x α * ZMod.stdAddChar (phase n D.φ x β) := by
  unfold amp
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : block p n x (D.t i)
  · have he := (regular_one_phase_iff (Fact.out : p.Prime) hn
      hD (D.t i) x).mpr hi β
    rw [if_pos hi, if_pos hi, phase_add, he,
      AddChar.map_add_eq_mul, mul_assoc]
  · simp [hi]

lemma amp_one_cross_zero (hn : n ≤ R) (D : Packet ι 1)
    (hD : regular p D.φ) {i j : ℕ}
    (hi : i ∈ range (p^n)) (hj : j ∈ range (p^n)) (hij : i ≠ j) :
    (∑ α : Freq p R 1,
      amp n D n (i : ℤ) α * conj (amp n D n (j : ℤ) α)) = 0 := by
  have hp : p.Prime := Fact.out
  have hsep : ¬ ∀ β : Freq p R 1,
      phase n D.φ (i : ℤ) β = phase n D.φ (j : ℤ) β := by
    intro he
    have hd : block p n (j : ℤ) (i : ℤ) :=
      (regular_one_phase_iff hp hn hD (i : ℤ) (j : ℤ)).mp he
    have hj' := (block_digit_iff hp.two_le (i : ℤ) hj).mp hd
    have hi' := (block_digit_iff hp.two_le (i : ℤ) hi).mp
      (by simp [block])
    exact hij (hi'.trans hj'.symm)
  obtain ⟨β, hβ⟩ := not_forall.mp hsep
  let u : ℂ := ZMod.stdAddChar (phase n D.φ (i : ℤ) β)
  let v : ℂ := ZMod.stdAddChar (phase n D.φ (j : ℤ) β)
  let f : Freq p R 1 → ℂ := fun α =>
    amp n D n (i : ℤ) α * conj (amp n D n (j : ℤ) α)
  have huv : u ≠ v := by
    intro h
    exact hβ (ZMod.injective_stdAddChar h)
  have hv : conj v * v = 1 := by
    have hv' : ‖v‖ = 1 :=
      phase_unit (phase n D.φ (j : ℤ) β)
    rw [Complex.conj_mul', hv']
    simp
  have hneq : u * conj v ≠ 1 := by
    intro h
    apply huv
    calc
      u = u * (conj v * v) := by rw [hv, mul_one]
      _ = (u * conj v) * v := by rw [mul_assoc]
      _ = v := by rw [h, one_mul]
  have hshift (α : Freq p R 1) :
      f (α + β) = f α * (u * conj v) := by
    dsimp only [f]
    rw [amp_one_shift hn D hD (i : ℤ) α β,
      amp_one_shift hn D hD (j : ℤ) α β, map_mul]
    dsimp only [u, v]
    ring
  have hsum : (∑ α, f α) * (u * conj v) = (∑ α, f α) * 1 := by
    rw [mul_one, sum_mul]
    calc
      _ = ∑ α, f (α + β) :=
        sum_congr rfl fun α _ => (hshift α).symm
      _ = ∑ α, f α :=
        Fintype.sum_equiv (Equiv.addRight β)
          (fun α => f (α + β)) f (fun _ => rfl)
  change (∑ α, f α) = 0
  by_contra hne
  exact hneq (mul_left_cancel₀ hne hsum)

lemma orthogonal_sum_sq {J K : Type*} [Fintype K]
    (T : Finset J) (f : J → K → ℂ)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      (∑ α, f i α * conj (f j α)) = 0) :
    (∑ α, ‖∑ i ∈ T, f i α‖^2) =
      ∑ i ∈ T, ∑ α, ‖f i α‖^2 := by
  have he (α : K) :
      ((‖∑ i ∈ T, f i α‖^2 : ℝ) : ℂ) =
        ∑ i ∈ T, ∑ j ∈ T, f i α * conj (f j α) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  suffices hc :
      ((∑ α, ‖∑ i ∈ T, f i α‖^2 : ℝ) : ℂ) =
        ((∑ i ∈ T, ∑ α, ‖f i α‖^2 : ℝ) : ℂ) by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hc
  simp only [Complex.ofReal_sum, he]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp only [Complex.ofReal_pow, ← Complex.mul_conj']
  · intro j hj hji
    exact h i hi j hj hji.symm

lemma amp_one_energy (hn : n ≤ R) (D : Packet ι 1)
    (hD : regular p D.φ) :
    (∑ α : Freq p R 1, ‖amp n D 0 0 α‖^2) =
      ∑ j ∈ range (p^n), ∑ α : Freq p R 1,
        ‖amp n D n (j : ℤ) α‖^2 := by
  have hsplit (α : Freq p R 1) :
      amp n D 0 0 α =
        ∑ j ∈ range (p^n), amp n D n (j : ℤ) α := by
    simpa [center] using amp_split n D (Nat.zero_le n) 0 α
  simp_rw [hsplit]
  exact orthogonal_sum_sq (range (p^n))
    (fun j (α : Freq p R 1) => amp n D n (j : ℤ) α)
    (fun _ hi _ hj hij => amp_one_cross_zero hn D hD hi hj hij)

lemma linear_one {p : ℕ} [Fact p.Prime] (n : ℕ) : Linear p 1 n 1 := by
  intro R hR ι inst D hD
  have hn : n ≤ R := by simpa using hR
  have he := amp_one_energy hn D hD
  have htri : tri 1 = 1 := by decide
  simp only [mass, L, val, htri, pow_one, Nat.sub_zero,
    Nat.sub_self, pow_zero, div_one, one_mul, center, zero_add]
  rw [← Finset.sum_div, he]


end PrimePowerVM
end
end PPOne

section PPSizes
open Filter Finset Real
open scoped Topology
noncomputable section
namespace PrimePowerShift

def primes (m : ℕ) : Finset ℕ := (Icc 1 m).filter Nat.Prime

def cut (a : ℝ) (n : ℕ) : ℕ := ⌊(Real.log n) ^ a⌋₊

theorem cut_tend {a : ℝ} (ha : 0 < a) : Tendsto (cut a) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))

theorem log_power_small (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (log n) ^ a ≤ c * n := by
  have h := (isLittleO_log_rpow_rpow_atTop a (show (0:ℝ) < 1 by norm_num)).bound hc
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h, eventually_ge_atTop 1] with n hn h1
  have hb : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  simpa only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hb) a),
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] using hn

theorem log_absorb (d : ℕ) {a b : ℝ} (_ha : 0 < a) (hb : 0 ≤ b)
    (he : a * b = (d:ℝ) + 1) {N : ℕ} (hn : 1 ≤ N) (hm : 1 ≤ cut a N) :
    (log N) ^ (d+1) ≤ (2 : ℝ)^b * (cut a N : ℝ)^b := by
  have hl : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast hn)
  have h : (log N) ^ a ≤ 2 * (cut a N : ℝ) := by
    have h₁ : (1:ℝ) ≤ cut a N := by exact_mod_cast hm
    have h₂ : (log N) ^ a < (cut a N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hl a) h hb
  rw [← Real.rpow_mul hl, he, ← Nat.cast_add_one, Real.rpow_natCast,
    Real.mul_rpow (by norm_num) (by positivity)] at h'
  exact h'

theorem prime_lower {u : ℝ} (hu : 0 < u) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ) ^ (1-u) ≤ ((primes m).card:ℝ) := by
  have h := (isLittleO_log_rpow_atTop hu).bound (show 0 < log 2 by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,
    eventually_ge_atTop 4] with m hm h4
  have ha : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hp := Real.log_pos ha
  have h0 : (0:ℝ) < m := by linarith
  have hlog : log m ≤ log 2 * (m:ℝ) ^ u := by
    simpa only [Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos h0 u)] using hm
  have heq : primes m = Nat.primesLE m := by
    ext p
    simp only [primes, mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩
  rw [heq, Nat.primesLE_card_eq_primeCounting]
  refine le_trans ?_ (Chebyshev.pi_ge_of_four_le h4)
  rw [le_div_iff₀ hp]
  calc
    _ ≤ (m:ℝ)^(1-u) * (log 2 * (m:ℝ)^u) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = m * log 2 := by
      rw [mul_left_comm, ← Real.rpow_add h0, sub_add_cancel, Real.rpow_one, mul_comm]

theorem scale_small (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ cut a N ∧ 2000 * 2 * (cut a N)^k ≤ N ∧
      (2:ℝ) * Real.sqrt (((cut a N)^k : ℕ) : ℝ) ≤ (N:ℝ) / (log N)^4 := by
  filter_upwards [eventually_ge_atTop 2, (cut_tend ha).eventually_ge_atTop 1,
    log_power_small (a*k) (1/4000) (by norm_num),
    log_power_small (a*k+4) (1/2) (by norm_num)] with N hN hm h1 h2
  have hp : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hk : (((cut a N)^k : ℕ) : ℝ) ≤ (log N) ^ (a*(k:ℝ)) := by
    rw [Nat.cast_pow, Real.rpow_mul_natCast hp.le]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
  refine ⟨hm, ?_, ?_⟩
  · have h₃ : (2000:ℝ) * 2 * (((cut a N)^k : ℕ) : ℝ) ≤ N := by linarith
    exact_mod_cast h₃
  · have hpos : (1:ℝ) ≤ (((cut a N)^k : ℕ) : ℝ) := by
      exact_mod_cast one_le_pow₀ hm
    have h₃ : Real.sqrt (((cut a N)^k : ℕ) : ℝ) ≤ (((cut a N)^k : ℕ) : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hpos (by decide)⟩
    have h₄ := mul_le_mul_of_nonneg_right (h₃.trans hk) (pow_nonneg hp.le 4)
    rw [Real.rpow_add hp, Real.rpow_ofNat] at h2
    rw [le_div_iff₀ (by positivity : 0 < (log N)^4)]
    linarith only [h₄,h2]

end PrimePowerShift
end
end PPSizes

section PPBudget
open Filter Finset Real
open scoped Topology
noncomputable section
namespace PrimePowerShift

theorem absorb_constants (C : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ) {e u : ℝ} (hu : 0 < u) (h : e < (1-u)*d) :
    ∀ᶠ m : ℕ in atTop, C * (m:ℝ)^e ≤ (δ * ((primes m).card:ℝ))^d := by
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlim.eventually_ge_atTop (C/δ^d), prime_lower hu,
    eventually_ge_atTop 1] with m hm hp h1
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast h1
  have hh : C ≤ (m:ℝ)^((1-u)*d-e)*δ^d := (div_le_iff₀ (by positivity)).mp hm
  calc
    _ ≤ (m:ℝ)^((1-u)*d-e)*δ^d * (m:ℝ)^e :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (δ * (m:ℝ)^(1-u))^d := by
      rw [mul_right_comm, ← Real.rpow_add hm0, sub_add_cancel,
        Real.rpow_mul_natCast hm0.le, mul_pow, mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hp hδ.le) _

theorem product_bound (k d m : ℕ) (b u C D L V : ℝ)
    (hm : 0 < m) (hL : 0 ≤ L) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (hl : L^(d+1) ≤ (2:ℝ)^b * (m:ℝ)^b)
    (hv : V ≤ D * (m:ℝ)^((d:ℝ)-k+u)) :
    C * L^(d+1) * √((m^k:ℕ):ℝ) * V ≤
      C * (2:ℝ)^b * D * (m:ℝ)^((d:ℝ) - k/2 + u + b) := by
  have h0 : (0:ℝ) < m := by exact_mod_cast hm
  have he : √((m^k:ℕ):ℝ) = (m:ℝ)^((k:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, ← Real.rpow_natCast_mul h0.le]
    congr 1
    ring
  rw [he]
  calc
    _ ≤ C * L^(d+1) * (m:ℝ)^((k:ℝ)/2) * (D * (m:ℝ)^((d:ℝ)-k+u)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ C * ((2:ℝ)^b * (m:ℝ)^b) * (m:ℝ)^((k:ℝ)/2) *
        (D * (m:ℝ)^((d:ℝ)-k+u)) := by gcongr
    _ = _ := by
      rw [show (d:ℝ)-k/2+u+b = b + (k:ℝ)/2 + ((d:ℝ)-k+u) by ring,
        Real.rpow_add h0 (b+(k:ℝ)/2) ((d:ℝ)-k+u), Real.rpow_add h0 b ((k:ℝ)/2)]
      ring

theorem budget {a δ : ℝ} {k d : ℕ} (ha : 0 < a) (hδ : 0 < δ)
    (hexp : ((d:ℝ)+1)/a < (k:ℝ)/2) :
    ∃ u : ℝ, 0 < u ∧ ∀ C D : ℝ, 0 < C → 0 < D →
      ∀ᶠ N : ℕ in atTop, ∀ V : ℝ,
        V ≤ D * (cut a N : ℝ)^((d:ℝ)-k+u) →
        C * (log N)^(d+1) * √(((cut a N)^k:ℕ):ℝ) * V ≤
          (δ * ((primes (cut a N)).card:ℝ))^d := by
  let b := ((d:ℝ)+1)/a
  let u := ((k:ℝ)/2-b)/((d:ℝ)+2)
  have hgap : 0 < (k:ℝ)/2-b := sub_pos.mpr hexp
  have hu : 0 < u := div_pos hgap (by positivity)
  have he : (d:ℝ)-k/2+u+b < (1-u)*d := by
    have hz : u*((d:ℝ)+2) = (k:ℝ)/2-b := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨u,hu,?_⟩
  intro C D hc hD
  filter_upwards [eventually_ge_atTop 1,(cut_tend ha).eventually_ge_atTop 1,
    (cut_tend ha).eventually (absorb_constants (C*(2:ℝ)^b*D) hδ d hu he)]
    with N hn hm hh V hv
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a*b = (d:ℝ)+1 := by unfold b; field_simp
  exact (product_bound k d _ b u C D (log N) V hm (log_nonneg (by exact_mod_cast hn))
    hc.le hD.le (log_absorb d ha hb hab hn hm) hv).trans hh

end PrimePowerShift
end
end PPBudget

section PPMain
open Finset Real Filter MeasureTheory
open scoped Topology Classical
noncomputable section
namespace PrimePowerShift

def Bad (N M k : ℕ) : Finset ℕ := (primes M).filter fun l =>
  ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ k

def shifts (A : Finset ℕ) (k : ℕ) : Finset ℤ :=
  A.image fun l => -((l^k:ℕ):ℤ)

def moment (A : Finset ℕ) (k d : ℕ) : ℝ :=
  ∫ α in (0:ℝ)..1, ‖∑ m ∈ shifts A k,
    Complex.exp (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I)‖ ^ d

def MomentBound (k d : ℕ) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Icc 1 m → moment A k d ≤ C * (m:ℝ)^((d:ℝ)-k+u)

lemma bad_sub (N M k : ℕ) : Bad N M k ⊆ Icc 1 M :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma shift_size (A : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    (shifts A k).card = A.card := by
  refine Finset.card_image_of_injective _ ?_
  intro x y h
  change -((x^k:ℕ):ℤ) = -((y^k:ℕ):ℤ) at h
  exact Nat.pow_left_injective hk.ne' (Int.ofNat_inj.mp (neg_inj.mp h))

def GRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ),
    0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2

lemma use_energy (hg : GRH) {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let m := cut a N
      ((Bad N m k).card : ℝ)^(2*s) ≤ C * (log N)^(2*s+1) *
        √(((m^k:ℕ):ℝ)) * moment (Bad N m k) k (2*s) := by
  obtain ⟨C,hC,X,hE⟩ := Conjectures.Goldbach.SingleNGeneral2sEnergyGrh
    hg (s:ℝ) (by exact_mod_cast hs)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop X, scale_small k ha] with N hn sc hEven
  let M := cut a N
  have box : ∀ x ∈ shifts (Bad N M k) k, -((M^k:ℕ):ℤ) ≤ x ∧ x ≤ ((M^k:ℕ):ℤ) := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    have hle := Nat.pow_le_pow_left (mem_Icc.mp (bad_sub N M k hl)).2 k
    omega
  have miss : ∀ x ∈ shifts (Bad N M k) k, ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (p:ℤ) + (q:ℤ) = (N:ℤ) + (2:ℕ) * x := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    rintro ⟨p,q,hp,hq,he⟩
    exact (mem_filter.mp hl).2 ⟨p,q,hp,hq,by
      change (p:ℤ) + q = (N:ℤ) + ((2:ℕ):ℤ) * -((l^k:ℕ):ℤ) at he
      push_cast at he
      have hcast : (N:ℤ) = (p:ℤ) + q + 2 * (l:ℤ)^k := by linarith only [he]
      exact_mod_cast hcast⟩
  have he := hE N N 2 (M^k) hn (by omega) le_rfl hEven le_rfl (by decide)
    (one_le_pow₀ sc.1) sc.2.1 sc.2.2 (shifts (Bad N M k) k) box miss
  rw [shift_size _ hk, show 2*(s:ℝ) = ((2*s:ℕ):ℝ) by push_cast; ring,
    ← Nat.cast_add_one] at he
  simp only [Real.rpow_natCast] at he
  exact he

theorem consequence (hg : GRH) {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (hb : MomentBound k (2*s)) {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (he : (((2*s:ℕ):ℝ)+1)/a < (k:ℝ)/2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ((Bad N (cut a N) k).card : ℝ) ≤ δ * ((primes (cut a N)).card : ℝ) := by
  obtain ⟨C,hC,hE⟩ := use_energy hg hk hs ha
  obtain ⟨u,hu,h⟩ := budget ha hd he
  obtain ⟨D,hD,hv⟩ := hb u hu
  have ha' := h C D hC hD
  apply eventually_atTop.1
  filter_upwards [ha',hE,(cut_tend ha).eventually hv] with N h₁ h₂ h₃ hN
  have hpow := (h₂ hN).trans (h₁ _ (h₃ _ (bad_sub N (cut a N) k)))
  exact le_of_pow_le_pow_left₀ (by omega : 2*s ≠ 0) (by positivity) hpow

def half (k : ℕ) := if k=3 then 4 else if k=4 then 8 else k*(k+1)/2

def exponent (k : ℕ) : ℝ :=
  if k=3 then 6 else if k=4 then (17:ℝ)/2 else 2*((k:ℝ)+1)+2/(k:ℝ)

lemma exponent_eq (k : ℕ) (hk : 3 ≤ k) :
    exponent k * ((k:ℝ)/2) = ((2*half k:ℕ):ℝ)+1 := by
  by_cases h3 : k=3
  · subst k; norm_num [exponent,half]
  by_cases h4 : k=4
  · subst k; norm_num [exponent,half]
  have hh : 2*half k = k*(k+1) := by
    simp only [half, if_neg h3, if_neg h4]
    exact Nat.mul_div_cancel' (by simpa using (Nat.even_mul_succ_self k).two_dvd)
  rw [hh, exponent, if_neg h3, if_neg h4]
  have h0 : (k:ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem reduce_all (hb : ∀ k : ℕ, 3 ≤ k → MomentBound k (2*half k))
    (hg : GRH) (k : ℕ) (hk : 3 ≤ k) (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ((Bad N (cut (exponent k + ε) N) k).card : ℝ) ≤
        δ * ((primes (cut (exponent k + ε) N)).card : ℝ) := by
  have hk0 : (0:ℝ) < k := by positivity
  have hs : 0 < half k := by
    unfold half
    split_ifs <;> first | decide | exact Nat.div_pos (by nlinarith) (by decide)
  have hx : 0 < exponent k := by unfold exponent; split_ifs <;> positivity
  have ha := add_pos hx he
  apply consequence hg (by omega : 0 < k) hs (hb k hk) ha hd
  rw [div_lt_iff₀ ha, ← exponent_eq k hk]
  nlinarith

end PrimePowerShift
end
end PPMain

section PPHua
open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace PrimePowerHua

def child (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  A.filter (fun x => x+h ∈ A)

def df (f : ℕ → ℤ) (h x : ℕ) : ℤ :=
  f (x+h) - f x

def wave (E : ℤ → ℂ) (A : Finset ℕ) (f : ℕ → ℤ) : ℂ :=
  ∑ x ∈ A, E (f x)

lemma child_sub (A : Finset ℕ) (h : ℕ) :
    child A h ⊆ A :=
  filter_subset _ _

lemma child_bounds {A : Finset ℕ} {f : ℕ → ℤ} {h M : ℕ}
    (hm : StrictMono f) (hh : 0 < h)
    (hf : ∀ x ∈ A, 0 ≤ f x ∧ f x ≤ (M : ℤ)) :
    ∀ x ∈ child A h, 0 < df f h x ∧ df f h x ≤ (M : ℤ) := by
  intro x hx
  obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
  have hlt := hm (show x < x+h by omega)
  have hlo := (hf x hx₀).1
  have hhi := (hf (x+h) hx₁).2
  unfold df
  omega

lemma upper_triangle (A : Finset ℕ) (M : ℕ)
    (hA : ∀ x ∈ A, x ≤ M) (W : ℕ → ℕ → ℝ) :
    (∑ x ∈ A, ∑ y ∈ A, if x < y then W x y else 0) =
      ∑ h ∈ Icc 1 M, ∑ x ∈ child A h, W x (x+h) := by
  classical
  have row (x : ℕ) :
      (∑ y ∈ A, if x < y then W x y else 0) =
      ∑ h ∈ Icc 1 M, if x+h ∈ A then W x (x+h) else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_bij (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyA,hxy⟩ := mem_filter.mp hy
      have hyM := hA y hyA
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rwa [show x+(y-x)=y by omega]
    · intro y hy z hz he
      have hy' := (mem_filter.mp hy).2
      have hz' := (mem_filter.mp hz).2
      omega
    · intro h hh
      obtain ⟨hhI,hhA⟩ := mem_filter.mp hh
      have hh1 := (mem_Icc.mp hhI).1
      exact ⟨x+h,mem_filter.mpr ⟨hhA,by omega⟩,by omega⟩
    · intro y hy
      have hy' := (mem_filter.mp hy).2
      rw [show x+(y-x)=y by omega]
  calc
    _ = ∑ x ∈ A, ∑ h ∈ Icc 1 M,
        if x+h ∈ A then W x (x+h) else 0 :=
      sum_congr rfl (fun x _ => row x)
    _ = ∑ h ∈ Icc 1 M, ∑ x ∈ A,
        if x+h ∈ A then W x (x+h) else 0 := sum_comm
    _ = _ := by simp only [child,sum_filter]

lemma square_expand (E : ℤ → ℂ)
    (hzero : E 0 = 1)
    (hsub : ∀ a b : ℤ, E (a-b) = E a * conj (E b))
    (A : Finset ℕ) (M : ℕ) (f : ℕ → ℤ)
    (hA : ∀ x ∈ A, x ≤ M) :
    ‖wave E A f‖^2 = (A.card : ℝ) +
      2 * ∑ h ∈ Icc 1 M, (wave E (child A h) (df f h)).re := by
  classical
  let W : ℕ → ℕ → ℝ := fun x y => (E (f y - f x)).re
  have symmW (x y : ℕ) : W x y = W y x := by
    simp only [W,hsub,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have pair :
      ‖wave E A f‖^2 = ∑ x ∈ A, ∑ y ∈ A, W x y := by
    calc
      _ = (conj (wave E A f) * wave E A f).re := by
        rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      _ = _ := by
        unfold wave
        rw [map_sum,sum_mul,Complex.re_sum]
        refine sum_congr rfl ?_
        intro x _
        rw [mul_sum,Complex.re_sum]
        refine sum_congr rfl ?_
        intro y _
        dsimp only [W]
        rw [hsub,mul_comm]
  have splitW (x y : ℕ) :
      W x y = (if x = y then (1:ℝ) else 0) +
        (if x < y then W x y else 0) +
        (if y < x then W y x else 0) := by
    by_cases h : x = y
    · subst y
      simp [W,hzero]
    rcases lt_or_gt_of_ne h with hl | hl
    · simp [h,hl,not_lt.mpr hl.le]
    · simpa [h,hl,not_lt.mpr hl.le] using symmW x y
  have diag :
      (∑ x ∈ A, ∑ y ∈ A, if x = y then (1:ℝ) else 0) =
        (A.card : ℝ) := by
    calc
      _ = ∑ _x ∈ A, (1:ℝ) := by
        refine sum_congr rfl ?_
        intro x hx
        simp [hx]
      _ = _ := by simp
  have swap :
      (∑ x ∈ A, ∑ y ∈ A, if y < x then W y x else 0) =
      ∑ x ∈ A, ∑ y ∈ A, if x < y then W x y else 0 :=
    sum_comm
  calc
    _ = ∑ x ∈ A, ∑ y ∈ A,
        ((if x=y then (1:ℝ) else 0) +
         (if x<y then W x y else 0) +
         (if y<x then W y x else 0)) := by
      rw [pair]
      exact sum_congr rfl
        (fun x _ => sum_congr rfl (fun y _ => splitW x y))
    _ = _ := by
      simp only [sum_add_distrib]
      rw [diag,swap,upper_triangle A M hA W,two_mul]
      simp only [wave,Complex.re_sum,df,W]
      ring

lemma flatCS {ι : Type*} (S : Finset ι) (Z : ι → ℂ) :
    (∑ i ∈ S, (Z i).re)^2 ≤
      (S.card : ℝ) * ∑ i ∈ S, ‖Z i‖^2 := by
  refine le_trans
    (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun i => (Z i).re)) ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro i _
  linarith [Complex.sq_norm_sub_sq_re (Z i),sq_nonneg (Z i).im]

/-- t is the square norm of the original wave.
    s₁, s₂, s₃ are sums of real parts of the positive differences. -/
lemma pointwise_hua {m t s₁ s₂ s₃ : ℝ}
    (hm : 1 ≤ m) (ht : 0 ≤ t)
    (h₀ : t ≤ m + 2*s₁)
    (h₁ : s₁^2 ≤ m * (m^2 + 2*s₂))
    (h₂ : s₂^2 ≤ m^2 * (m^3 + 2*s₃)) :
    t^2 ≤ 10*m^3 + 16*m*s₂ ∧
    t^4 ≤ 712*m^7 + 1024*m^4*s₃ := by
  have h4 : t^2 ≤ 10*m^3 + 16*m*s₂ := by
    calc
      _ ≤ (m + 2*s₁)^2 := pow_le_pow_left₀ ht h₀ 2
      _ ≤ 2*m^2 + 8*s₁^2 := by
        nlinarith only [sq_nonneg (m-2*s₁)]
      _ ≤ _ := by
        nlinarith only [h₁,mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)]
  refine ⟨h4,?_⟩
  calc
    t^4 = (t^2)^2 := by ring
    _ ≤ (10*m^3 + 16*m*s₂)^2 :=
      pow_le_pow_left₀ (sq_nonneg t) h4 2
    _ ≤ 200*m^6 + 512*m^2*s₂^2 := by
      nlinarith only [sq_nonneg (10*m^3-16*m*s₂)]
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg m),
        mul_nonneg (show 0 ≤ m^6 by positivity) (sub_nonneg.mpr hm)]

/-- For a fixed target frequency, at most one x per admissible shift tuple.
    B is the finite set of admissible tuples of divisors. -/
lemma fixed_hits {ι : Type*} (I B : Finset ι)
    (S : ι → Finset ℕ) (F : ι → ℕ → ℤ) (D : ℤ)
    (hmono : ∀ i ∈ I, StrictMono (F i))
    (hdiv : ∀ i ∈ I, ∀ x ∈ S i, F i x = D → i ∈ B) :
    (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) ≤
      (B.card : ℝ) := by
  classical
  calc
    _ ≤ ∑ i ∈ I, if i ∈ B then (1:ℝ) else 0 := by
      refine sum_le_sum ?_
      intro i hi
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      by_cases hb : i ∈ B
      · rw [if_pos hb]
        have hh : ((S i).filter (fun x => F i x = D)).card ≤ 1 := by
          refine card_le_one.mpr ?_
          intro x hx y hy
          exact (hmono i hi).injective
            ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
        exact_mod_cast hh
      · rw [if_neg hb]
        have he : (S i).filter (fun x => F i x = D) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr ?_
          intro x hx
          exact hb (hdiv i hi x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
        simp [he]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have hsub : I.filter (fun i => i ∈ B) ⊆ B :=
        fun i hi => (mem_filter.mp hi).2
      exact_mod_cast card_le_card hsub

def monomial (k x : ℕ) : ℤ := (x:ℤ)^k

lemma first_mono {k a : ℕ} (hk : k=3 ∨ k=4) (ha : 0<a) :
    StrictMono (df (monomial k) a) := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  rcases hk with rfl | rfl <;>
    apply strictMono_nat_of_lt_succ <;>
    intro x <;>
    apply sub_pos.mp <;>
    unfold df monomial <;>
    push_cast <;>
    ring_nf <;>
    positivity

lemma second_mono {k a b : ℕ} (hk : k=3 ∨ k=4)
    (ha : 0<a) (hb : 0<b) :
    StrictMono (df (df (monomial k) a) b) := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  rcases hk with rfl | rfl <;>
    apply strictMono_nat_of_lt_succ <;>
    intro x <;>
    apply sub_pos.mp <;>
    unfold df monomial <;>
    push_cast <;>
    ring_nf <;>
    positivity

lemma third_mono {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    StrictMono (df (df (df (monomial 4) a) b) c) := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hc' : (0:ℤ) < c := by exact_mod_cast hc
  apply strictMono_nat_of_lt_succ
  intro x
  apply sub_pos.mp
  unfold df monomial
  push_cast
  ring_nf
  positivity

lemma first_dvd (k a x : ℕ) : (a:ℤ) ∣ df (monomial k) a x := by
  unfold df monomial
  push_cast
  have hd : (a:ℤ) ∣ ((x:ℤ)+a) - x := by simp
  exact dvd_trans hd (sub_dvd_pow_sub_pow _ _ k)

lemma df_comm (f : ℕ → ℤ) (a b x : ℕ) :
    df (df f a) b x = df (df f b) a x := by
  unfold df
  rw [show x+b+a=x+a+b by omega]
  ring

lemma second_dvd (k a b x : ℕ) :
    (a:ℤ) ∣ df (df (monomial k) a) b x ∧
    (b:ℤ) ∣ df (df (monomial k) a) b x := by
  constructor
  · exact dvd_sub (first_dvd k a (x+b)) (first_dvd k a x)
  · rw [df_comm]
    exact dvd_sub (first_dvd k b (x+a)) (first_dvd k b x)

lemma third_dvd (k a b c x : ℕ) :
    (a:ℤ) ∣ df (df (df (monomial k) a) b) c x ∧
    (b:ℤ) ∣ df (df (df (monomial k) a) b) c x ∧
    (c:ℤ) ∣ df (df (df (monomial k) a) b) c x := by
  refine ⟨dvd_sub (second_dvd k a b (x+c)).1 (second_dvd k a b x).1,
    dvd_sub (second_dvd k a b (x+c)).2 (second_dvd k a b x).2,?_⟩
  rw [df_comm (df (monomial k) a) b c x]
  exact dvd_sub (second_dvd k a c (x+b)).2 (second_dvd k a c x).2

lemma divisor_mem {a : ℕ} {D : ℤ}
    (hd : (a:ℤ) ∣ D) (hD : 0 < D) :
    a ∈ D.natAbs.divisors := by
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hd,by omega⟩

/-- Particularly useful for the last step of the fourth-power bound. -/
lemma third_hits (M : ℕ) (A : Finset ℕ) (D : ℤ) (hD : 0 < D) :
    (∑ z ∈ Icc 1 M ×ˢ (Icc 1 M ×ˢ Icc 1 M),
      ∑ x ∈ child (child (child A z.1) z.2.1) z.2.2,
        if df (df (df (monomial 4) z.1) z.2.1) z.2.2 x = D
        then (1:ℝ) else 0) ≤ (D.natAbs.divisors.card : ℝ)^3 := by
  classical
  let B := D.natAbs.divisors
  let I := Icc 1 M ×ˢ (Icc 1 M ×ˢ Icc 1 M)
  let S := fun z : ℕ × ℕ × ℕ =>
    child (child (child A z.1) z.2.1) z.2.2
  let F := fun z : ℕ × ℕ × ℕ =>
    df (df (df (monomial 4) z.1) z.2.1) z.2.2
  refine le_trans (fixed_hits I (B ×ˢ (B ×ˢ B)) S F D ?_ ?_) ?_
  · intro z hz
    obtain ⟨ha,hbc⟩ := mem_product.mp hz
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    exact third_mono (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
      (mem_Icc.mp hc).1
  · intro z _ x _ he
    have hd := third_dvd 4 z.1 z.2.1 z.2.2 x
    change df (df (df (monomial 4) z.1) z.2.1) z.2.2 x = D at he
    rw [he] at hd
    exact mem_product.mpr ⟨divisor_mem hd.1 hD,
      mem_product.mpr ⟨divisor_mem hd.2.1 hD,divisor_mem hd.2.2 hD⟩⟩
  · simp only [B,card_product,Nat.cast_mul]
    exact le_of_eq (by ring)

lemma final_moments {m T I₂ I₄ I₈ I₁₆ : ℝ}
    (hm : 1 ≤ m) (hT : 1 ≤ T)
    (h₂ : I₂ ≤ m)
    (h₄ : I₄ ≤ m*I₂ + 2*T*m^2)
    (h₈ : I₈ ≤ 10*m^3*I₄ + 16*m*T^2*m^4)
    (h₁₆ : I₁₆ ≤ 712*m^7*I₈ + 1024*m^4*T^3*m^8) :
    I₄ ≤ 3*T*m^2 ∧ I₈ ≤ 46*T^2*m^5 ∧ I₁₆ ≤ 33776*T^3*m^12 := by
  have hm0 : 0 ≤ m := by linarith
  have hT0 : 0 ≤ T := by linarith
  have b4 : I₄ ≤ 3*T*m^2 := by
    nlinarith only [h₄,mul_le_mul_of_nonneg_left h₂ hm0,
      mul_nonneg (sub_nonneg.mpr hT) (sq_nonneg m)]
  have b8 : I₈ ≤ 46*T^2*m^5 := by
    nlinarith only [h₈,mul_le_mul_of_nonneg_left b4
      (show 0 ≤ 10*m^3 by positivity),
      mul_nonneg (sub_nonneg.mpr hT)
        (show 0 ≤ T*m^5 by positivity)]
  refine ⟨b4,b8,?_⟩
  nlinarith only [h₁₆,mul_le_mul_of_nonneg_left b8
    (show 0 ≤ 712*m^7 by positivity),
    mul_nonneg (sub_nonneg.mpr hT)
      (show 0 ≤ T^2*m^12 by positivity)]

end PrimePowerHua
end
end PPHua

section PPMixed
open Finset MeasureTheory
open scoped ComplexConjugate Classical
noncomputable section
namespace PrimePowerMoment

def E (t : ℝ) (m : ℤ) := wave (-m) t
lemma E_zero (t : ℝ) : E t 0 = 1 := by simp [E,wave]

lemma E_sub (t : ℝ) (a b : ℤ) : E t (a-b) = E t a * conj (E t b) := by
  unfold E wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma E_sum (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    PrimePowerHua.wave (E t) A (PrimePowerHua.monomial k) = powerSum A k t := by
  have hi : Function.Injective (fun n : ℕ => -((n^k : ℕ) : ℤ)) := by
    intro x y he
    exact Nat.pow_left_injective (show k ≠ 0 by omega)
      (Int.ofNat_inj.mp (neg_inj.mp he))
  unfold powerSum
  rw [sum_image hi.injOn]
  simp only [PrimePowerHua.wave, PrimePowerHua.monomial,E,Nat.cast_pow]

lemma orth_real (m : ℤ) :
    (∫ t in (0:ℝ)..1, (wave m t).re) = if m = 0 then 1 else 0 := by
  have hi := (wave_continuous m).intervalIntegrable (μ:=volume) 0 1
  have h := congrArg Complex.re (wave_orth m)
  rw [intervalIntegral.integral_of_le zero_le_one] at h ⊢
  have h' := Complex.reCLM.integral_comp_comm hi.1
  change (∫ x in Set.Ioc (0:ℝ) 1, (wave m x).re) =
    (∫ x in Set.Ioc (0:ℝ) 1, wave m x).re at h'
  rw [h', h]
  split <;> simp

lemma powerSum_cont (A : Finset ℕ) (k : ℕ) : Continuous (powerSum A k) := by
  unfold powerSum
  exact continuous_finsetSum _ (fun i _ => wave_continuous i)

def diff (A : Finset ℕ) (k s : ℕ) (z : Vec A s × Vec A s) : ℤ :=
  (score A k s z.2 : ℤ) - (score A k s z.1 : ℤ)

lemma weighted_re (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (m : ℤ) (t : ℝ) :
    (E t m).re * ‖powerSum A k t‖^(2*s) =
    ∑ z : Vec A s × Vec A s, (wave (diff A k s z - m) t).re := by
  have hu : ((‖powerSum A k t‖^(2*s):ℝ):ℂ) =
      ∑ z : Vec A s × Vec A s, wave (diff A k s z) t := by
    rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow, powerSum_pow A k s hk t]
    exact square_point (score A k s) t
  rw [mul_comm, ← Complex.re_ofReal_mul, hu, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  unfold E wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma separate {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ)
    (hc : ∀ i, Continuous (f i)) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ I, f i t) = ∑ i ∈ I, ∫ t in (0:ℝ)..1, f i t :=
  intervalIntegral.integral_finsetSum (f:=f) (fun i _ => (hc i).intervalIntegrable _ _)

lemma mixed_atom (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (m : ℤ) :
    (∫ t in (0:ℝ)..1, (E t m).re * ‖powerSum A k t‖^(2*s)) =
    ∑ z : Vec A s × Vec A s, if m = diff A k s z then (1:ℝ) else 0 := by
  simp_rw [weighted_re A hk]
  rw [separate univ (fun z t => (wave (diff A k s z - m) t).re)
    (fun z => Complex.continuous_re.comp (wave_continuous _))]
  exact sum_congr rfl (fun z _ => by
    rw [orth_real]
    by_cases h : m = diff A k s z
    · simp [h]
    · simp [h, sub_ne_zero.mpr (Ne.symm h)])

lemma mixed_bound {ι : Type*} (I : Finset ι) (S : ι → Finset ℕ) (F : ι → ℕ → ℤ)
    (A : Finset ℕ) {k M : ℕ} (hk : 1 ≤ k) (s : ℕ) (hA : A ⊆ Icc 1 M)
    {T : ℝ} (ht : 0 ≤ T)
    (hf : ∀ D : ℤ, (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) ≤ T) :
    (∫ t in (0:ℝ)..1, (∑ i ∈ I, (PrimePowerHua.wave (E t) (S i) (F i)).re)
      * ‖powerSum A k t‖^(2*s)) ≤ T * (M:ℝ)^(2*s) := by
  let atom (i : ι) (x : ℕ) (t : ℝ) := (E t (F i x)).re * ‖powerSum A k t‖^(2*s)
  have hc (i : ι) (x : ℕ) : Continuous (atom i x) :=
    (Complex.continuous_re.comp (wave_continuous (-(F i x)))).mul ((powerSum_cont A k).norm.pow _)
  simp only [PrimePowerHua.wave, Complex.re_sum, sum_mul]
  rw [separate I (fun i t => ∑ x ∈ S i, atom i x t)
    (fun i => continuous_finsetSum _ (fun x _ => hc i x))]
  have hrow (i : ι) : (∫ t in (0:ℝ)..1, ∑ x ∈ S i, atom i x t) =
      ∑ z : Vec A s × Vec A s, ∑ x ∈ S i, if F i x = diff A k s z then (1:ℝ) else 0 := by
    rw [separate (S i) (atom i) (hc i),sum_comm (s:=univ)]
    exact sum_congr rfl fun x _ => mixed_atom A hk s (F i x)
  simp_rw [hrow]
  rw [sum_comm]
  refine (sum_le_sum (fun z _ => hf (diff A k s z))).trans ?_
  have hcard : A.card ≤ M := by simpa using card_le_card hA
  rw [sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ ht
  simp only [Vec, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Nat.cast_mul, Nat.cast_pow, two_mul, pow_add]
  gcongr

end PrimePowerMoment
end
end PPMixed

section PPRec
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace PrimePowerMoment
open PrimePowerShift

lemma second_moment {A : Finset ℕ} {k M : ℕ} (hk : 1 ≤ k) (hA : A ⊆ Icc 1 M) :
    moment A k 2 ≤ M := by
  have he : solutions A k 1 = (univ : Finset (Vec A 1)).diag := by
    ext z
    simp only [solutions, mem_filter, mem_univ, true_and, mem_diag, score,
      Fin.sum_univ_one]
    constructor
    · intro h
      funext i
      fin_cases i
      exact Subtype.ext (Nat.pow_left_injective (by omega : k ≠ 0) h)
    · exact fun e => by rw [e]
  change moment A k (2*1) ≤ _
  unfold moment shifts
  rw [powerMoment_eq _ k 1 hk, he]
  have hc : A.card ≤ M := by simpa using card_le_card hA
  simpa [Vec] using hc

lemma moment_step {ι : Type*} (I : Finset ι) (S : ι → Finset ℕ) (F : ι → ℕ → ℤ)
    (A : Finset ℕ) {k M : ℕ} (hk : 1 ≤ k) (s : ℕ) (hA : A ⊆ Icc 1 M)
    {T c b : ℝ} (ht : 0 ≤ T) (hb : 0 ≤ b)
    (hf : ∀ D : ℤ, (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) ≤ T)
    (hpt : ∀ t : ℝ, ‖powerSum A k t‖^(2*s) ≤ c + b *
      ∑ i ∈ I, (PrimePowerHua.wave (E t) (S i) (F i)).re) :
    moment A k (2*s+2*s) ≤ c * moment A k (2*s) + b * (T * (M:ℝ)^(2*s)) := by
  let G (t : ℝ) := ∑ i ∈ I, (PrimePowerHua.wave (E t) (S i) (F i)).re
  let U (t : ℝ) := ‖powerSum A k t‖^(2*s)
  have hG : Continuous G := by
    unfold G PrimePowerHua.wave E wave
    fun_prop
  have hU : Continuous U := (powerSum_cont _ _).norm.pow _
  have hu : Continuous (fun t => c * U t) := continuous_const.mul hU
  have hv : Continuous (fun t => b * (G t * U t)) :=
    continuous_const.mul (hG.mul hU)
  have hw : Continuous (fun t => ‖powerSum A k t‖^(2*s+2*s)) :=
    (powerSum_cont _ _).norm.pow _
  change (∫ t in (0:ℝ)..1, ‖powerSum A k t‖^(2*s+2*s)) ≤
    c * (∫ t in (0:ℝ)..1, U t) + _
  calc
    _ ≤ ∫ t in (0:ℝ)..1, c * U t + b * (G t * U t) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hw.intervalIntegrable _ _) ((hu.add hv).intervalIntegrable _ _) ?_
      intro t _
      rw [pow_add, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (hpt t) (by positivity)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mixed_bound I S F A hk s hA ht hf) hb)

end PrimePowerMoment
end
end PPRec

section PPStep
open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace PrimePowerHua

def I1 (M : ℕ) : Finset ℕ :=
  Icc 1 M

def I2 (M : ℕ) : Finset (ℕ × ℕ) :=
  Icc 1 M ×ˢ Icc 1 M

def I3 (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 M ×ˢ (Icc 1 M ×ˢ Icc 1 M)

def S1 (A : Finset ℕ) (a : ℕ) : Finset ℕ :=
  child A a

def S2 (A : Finset ℕ) (z : ℕ × ℕ) : Finset ℕ :=
  child (child A z.1) z.2

def S3 (A : Finset ℕ) (z : ℕ × ℕ × ℕ) : Finset ℕ :=
  child (child (child A z.1) z.2.1) z.2.2

def F1 (k a : ℕ) : ℕ → ℤ :=
  df (monomial k) a

def F2 (k : ℕ) (z : ℕ × ℕ) : ℕ → ℤ :=
  df (df (monomial k) z.1) z.2

def F3 (k : ℕ) (z : ℕ × ℕ × ℕ) : ℕ → ℤ :=
  df (df (df (monomial k) z.1) z.2.1) z.2.2

def realWaves {ι : Type*} (E : ℤ → ℂ) (I : Finset ι)
    (S : ι → Finset ℕ) (F : ι → ℕ → ℤ) : ℝ :=
  ∑ i ∈ I, (wave E (S i) (F i)).re

lemma family_step {ι : Type*} (E : ℤ → ℂ)
    (hzero : E 0 = 1)
    (hsub : ∀ a b : ℤ, E (a-b) = E a * conj (E b))
    (I : Finset ι) (S : ι → Finset ℕ) (F : ι → ℕ → ℤ)
    (M : ℕ) (hS : ∀ i ∈ I, S i ⊆ Icc 1 M) :
    (realWaves E I S F)^2 ≤
      (I.card : ℝ) * ((I.card : ℝ) * M +
        2 * ∑ i ∈ I, ∑ h ∈ Icc 1 M,
          (wave E (child (S i) h) (df (F i) h)).re) := by
  refine le_trans (flatCS I (fun i => wave E (S i) (F i))) ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ I, ((M : ℝ) +
        2 * ∑ h ∈ Icc 1 M,
          (wave E (child (S i) h) (df (F i) h)).re) := by
      refine sum_le_sum ?_
      intro i hi
      rw [square_expand E hzero hsub (S i) M (F i)
        (fun x hx => (mem_Icc.mp (hS i hi hx)).2)]
      have hc : (S i).card ≤ M := by
        simpa [Nat.card_Icc] using card_le_card (hS i hi)
      exact add_le_add (by exact_mod_cast hc) le_rfl
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]

lemma wave_points (E : ℤ → ℂ)
    (hzero : E 0 = 1)
    (hsub : ∀ a b : ℤ, E (a-b) = E a * conj (E b))
    {M : ℕ} (hm : 1 ≤ M) {A : Finset ℕ} (hA : A ⊆ Icc 1 M)
    (k : ℕ) :
    ‖wave E A (monomial k)‖^2 ≤
        (M : ℝ) + 2 * realWaves E (I1 M) (S1 A) (F1 k) ∧
    ‖wave E A (monomial k)‖^4 ≤
        10*(M : ℝ)^3 +
          16*(M : ℝ)*realWaves E (I2 M) (S2 A) (F2 k) ∧
    ‖wave E A (monomial k)‖^8 ≤
        712*(M : ℝ)^7 +
          1024*(M : ℝ)^4*realWaves E (I3 M) (S3 A) (F3 k) := by
  have hc : (Icc 1 M).card = M := by simp [Nat.card_Icc]
  have h₀ : ‖wave E A (monomial k)‖^2 ≤
      (M : ℝ) + 2 * realWaves E (I1 M) (S1 A) (F1 k) := by
    rw [square_expand E hzero hsub A M (monomial k)
      (fun x hx => (mem_Icc.mp (hA hx)).2)]
    have ha : A.card ≤ M := (card_le_card hA).trans_eq hc
    exact add_le_add (by exact_mod_cast ha) le_rfl
  have cs₁ := family_step E hzero hsub (I1 M) (S1 A) (F1 k) M
    (fun a _ => (child_sub A a).trans hA)
  have h₁ : (realWaves E (I1 M) (S1 A) (F1 k))^2 ≤
      (M : ℝ) * ((M : ℝ)^2 +
        2 * realWaves E (I2 M) (S2 A) (F2 k)) := by
    simpa only [I1,I2,S1,S2,F1,F2,realWaves,
      Finset.sum_product,hc,sq] using cs₁
  have cs₂ := family_step E hzero hsub (I2 M) (S2 A) (F2 k) M
    (fun z _ =>
      (child_sub (child A z.1) z.2).trans ((child_sub A z.1).trans hA))
  have h₃pow : (M : ℝ)^3 = (M : ℝ)*(M : ℝ)*(M : ℝ) := by ring
  have h₂ : (realWaves E (I2 M) (S2 A) (F2 k))^2 ≤
      (M : ℝ)^2 * ((M : ℝ)^3 +
        2 * realWaves E (I3 M) (S3 A) (F3 k)) := by
    simpa only [I2,I3,S2,S3,F2,F3,realWaves,
      Finset.sum_product,card_product,hc,Nat.cast_mul,h₃pow,sq] using cs₂
  obtain ⟨h4,h8⟩ := pointwise_hua
    (show (1 : ℝ) ≤ M by exact_mod_cast hm)
    (sq_nonneg _) h₀ h₁ h₂
  rw [← pow_mul] at h4 h8
  exact ⟨h₀,h4,h8⟩

/-- The support bound is inherited by each positive difference.
    The exponent on the right is a natural-number power before casting. -/
lemma support_one {k M a : ℕ} {A : Finset ℕ}
    (hk : 0 < k) (hA : A ⊆ Icc 1 M) (ha : 0 < a) :
    ∀ x ∈ S1 A a, 0 < F1 k a x ∧ F1 k a x ≤ ((M^k : ℕ) : ℤ) := by
  have hmono : StrictMono (monomial k) := by
    intro x y hxy
    unfold monomial
    exact pow_lt_pow_left₀ (by exact_mod_cast hxy) (by positivity) hk.ne'
  refine child_bounds (A:=A) (f:=monomial k) (M:=M^k) (h:=a)
    hmono ha ?_
  intro x hx
  have hxM := (mem_Icc.mp (hA hx)).2
  unfold monomial
  refine ⟨by positivity,?_⟩
  exact_mod_cast Nat.pow_le_pow_left hxM k

lemma support_two {k M a b : ℕ} {A : Finset ℕ}
    (hk : k=3 ∨ k=4) (hA : A ⊆ Icc 1 M)
    (ha : 0 < a) (hb : 0 < b) :
    ∀ x ∈ S2 A (a,b),
      0 < F2 k (a,b) x ∧ F2 k (a,b) x ≤ ((M^k : ℕ) : ℤ) := by
  have h₁ := support_one (k:=k) (by omega) hA ha
  refine child_bounds (A:=child A a) (f:=df (monomial k) a)
    (M:=M^k) (h:=b) (first_mono hk ha) hb ?_
  intro x hx
  exact ⟨(h₁ x hx).1.le,(h₁ x hx).2⟩

lemma support_three {M a b c : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 M)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ x ∈ S3 A (a,b,c),
      0 < F3 4 (a,b,c) x ∧ F3 4 (a,b,c) x ≤ ((M^4 : ℕ) : ℤ) := by
  have h₂ := support_two (k:=4) (Or.inr rfl) hA ha hb
  refine child_bounds (A:=child (child A a) b)
    (f:=df (df (monomial 4) a) b) (M:=M^4) (h:=c)
    (second_mono (Or.inr rfl) ha hb) hc ?_
  intro x hx
  exact ⟨(h₂ x hx).1.le,(h₂ x hx).2⟩

/-- A hit forces the target into the genuine frequency support.
    In particular this handles D ≤ 0 and D > M^k with no divisor cost. -/
lemma bounded_hits {ι : Type*} (I : Finset ι)
    (S : ι → Finset ℕ) (F : ι → ℕ → ℤ)
    {M k j : ℕ} {T : ℝ}
    (hm : 1 ≤ M)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card : ℝ) ≤ T)
    (hbound : ∀ i ∈ I, ∀ x ∈ S i,
      0 < F i x ∧ F i x ≤ ((M^k : ℕ) : ℤ))
    (hfix : ∀ D : ℤ, 0 < D →
      (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0)
        ≤ (D.natAbs.divisors.card : ℝ)^j)
    (D : ℤ) :
    (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) ≤ T^j := by
  classical
  by_cases hex : ∃ i ∈ I, ∃ x ∈ S i, F i x = D
  · obtain ⟨i,hi,x,hx,he⟩ := hex
    have hb := hbound i hi x hx
    rw [he] at hb
    have hd : 0 < D.natAbs := by omega
    have hu : D.natAbs ≤ M^k := by omega
    exact (hfix D hb.1).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hT D.natAbs hd hu) j)
  · have hM : 0 < M := by omega
    have hMk : 1 ≤ M^k := Nat.succ_le_of_lt (pow_pos hM k)
    have ht : 0 ≤ T :=
      (Nat.cast_nonneg (α:=ℝ) _).trans (hT 1 (by decide) hMk)
    have hz :
        (∑ i ∈ I, ∑ x ∈ S i, if F i x = D then (1:ℝ) else 0) = 0 := by
      refine sum_eq_zero ?_
      intro i hi
      refine sum_eq_zero ?_
      intro x hx
      exact if_neg (fun he => hex ⟨i,hi,x,hx,he⟩)
    rw [hz]
    exact pow_nonneg ht j

lemma hits_one {M k : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hk : k=3 ∨ k=4) (hA : A ⊆ Icc 1 M)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card : ℝ) ≤ T)
    (D : ℤ) :
    (∑ a ∈ I1 M, ∑ x ∈ S1 A a,
      if F1 k a x = D then (1:ℝ) else 0) ≤ T^1 := by
  refine bounded_hits (I1 M) (S1 A) (F1 k) (j:=1) hm hT ?_ ?_ D
  · intro a ha
    exact support_one (k:=k) (by omega) hA (mem_Icc.mp ha).1
  · intro d hd
    rw [pow_one]
    refine fixed_hits (I1 M) d.natAbs.divisors (S1 A) (F1 k) d ?_ ?_
    · intro a ha
      exact first_mono hk (mem_Icc.mp ha).1
    · intro a _ x _ he
      have hp := first_dvd k a x
      change df (monomial k) a x = d at he
      rw [he] at hp
      exact divisor_mem hp hd

lemma hits_two {M k : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hk : k=3 ∨ k=4) (hA : A ⊆ Icc 1 M)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card : ℝ) ≤ T)
    (D : ℤ) :
    (∑ z ∈ I2 M, ∑ x ∈ S2 A z,
      if F2 k z x = D then (1:ℝ) else 0) ≤ T^2 := by
  refine bounded_hits (I2 M) (S2 A) (F2 k) (j:=2) hm hT ?_ ?_ D
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact support_two hk hA (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  · intro d hd
    let B := d.natAbs.divisors
    refine le_trans
      (fixed_hits (I2 M) (B ×ˢ B) (S2 A) (F2 k) d ?_ ?_) ?_
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_product.mp hz
      exact second_mono hk (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
    · intro z _ x _ he
      have hp := second_dvd k z.1 z.2 x
      change df (df (monomial k) z.1) z.2 x = d at he
      rw [he] at hp
      exact mem_product.mpr ⟨divisor_mem hp.1 hd,divisor_mem hp.2 hd⟩
    · simp [B,card_product,pow_two]

lemma hits_three {M : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hA : A ⊆ Icc 1 M)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^4 → (d.divisors.card : ℝ) ≤ T)
    (D : ℤ) :
    (∑ z ∈ I3 M, ∑ x ∈ S3 A z,
      if F3 4 z x = D then (1:ℝ) else 0) ≤ T^3 := by
  refine bounded_hits (I3 M) (S3 A) (F3 4) (j:=3) hm hT ?_ ?_ D
  · intro z hz
    obtain ⟨ha,hbc⟩ := mem_product.mp hz
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    exact support_three hA (mem_Icc.mp ha).1
      (mem_Icc.mp hb).1 (mem_Icc.mp hc).1
  · intro d hd
    exact third_hits M A d hd

end PrimePowerHua
end
end PPStep

section PPDiv
noncomputable section
namespace PrimePowerHua

/- Divisor estimate from GoldbachBurgessPrefix in the published
   Conjectures.Goldbach.FixedModulusZeroClassSquare, after enaslund,
   GradedNear/BurgessReduction.lean, revision ecdbe3e3e08ad499d2c749ff417cc461f57334c5. -/
private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr


lemma divisor_budget (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∃ T : ℝ, 1 ≤ T ∧
      (∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card:ℝ) ≤ T) ∧
      T^3 = C * (M:ℝ)^u := by
  have hk' : (0:ℝ) < k := by positivity
  let e := u / (3 * (k:ℝ))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨D,hD,h⟩ := card_divisors_le_rpow he
  refine ⟨D^3,by positivity,?_⟩
  intro M hM
  have hm : (0:ℝ) < M := by positivity
  let T := D * ((M:ℝ)^k)^e
  have ht (d : ℕ) (hd : 0 < d) (hdk : d ≤ M^k) : (d.divisors.card:ℝ) ≤ T := by
    refine (h d hd.ne').trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdk) he.le
  refine ⟨T,by simpa using ht 1 (by decide) (one_le_pow₀ hM),ht,?_⟩
  dsimp only [T]
  rw [mul_pow, ← Real.rpow_natCast_mul hm.le, ← Real.rpow_mul_natCast hm.le,
    show (k:ℝ)*e*((3:ℕ):ℝ) = u by unfold e; push_cast; field_simp]

end PrimePowerHua
end
end PPDiv

section PPLow
open Finset Real Filter
open scoped Classical
noncomputable section
namespace PrimePowerHua
open PrimePowerShift PrimePowerMoment

lemma low_eight {k M : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hk : k = 3 ∨ k = 4) (hA : A ⊆ Icc 1 M) (ht : 1 ≤ T)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^k → (d.divisors.card:ℝ) ≤ T) :
    moment A k 8 ≤ 46 * T^2 * (M:ℝ)^5 := by
  have hk1 : 1 ≤ k := by omega
  have hp (t : ℝ) := wave_points (E t) (E_zero t) (E_sub t) hm hA k
  simp_rw [E_sum A hk1] at hp
  have ht0 : 0 ≤ T := by linarith
  have h₄ := moment_step (I1 M) (S1 A) (F1 k) A hk1 1 hA
    (pow_nonneg ht0 1) (by norm_num : (0:ℝ) ≤ 2) (hits_one hm hk hA hT) (fun t => (hp t).1)
  have h₈ := moment_step (I2 M) (S2 A) (F2 k) A hk1 2 hA
    (pow_nonneg ht0 2) (by positivity : (0:ℝ) ≤ 16*M) (hits_two hm hk hA hT) (fun t => (hp t).2.1)
  have h₂ := second_moment hk1 hA
  have h₁ := (show (1:ℝ) ≤ M by exact_mod_cast hm)
  have hM : (0:ℝ) ≤ M := by positivity
  have hb : moment A k 4 ≤ 3*T*(M:ℝ)^2 := by
    norm_num at h₄
    nlinarith only [h₄,mul_le_mul_of_nonneg_left h₂ hM,
      mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (M:ℝ))]
  norm_num at h₈
  nlinarith only [h₈, mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 10*M^3),
    mul_nonneg (sub_nonneg.mpr ht) (by positivity : (0:ℝ) ≤ T*M^5)]

lemma low_sixteen {M : ℕ} {A : Finset ℕ} {T : ℝ}
    (hm : 1 ≤ M) (hA : A ⊆ Icc 1 M) (ht : 1 ≤ T)
    (hT : ∀ d : ℕ, 0 < d → d ≤ M^4 → (d.divisors.card:ℝ) ≤ T) :
    moment A 4 16 ≤ 33776 * T^3 * (M:ℝ)^12 := by
  have hp (t : ℝ) := wave_points (E t) (E_zero t) (E_sub t) hm hA 4
  simp_rw [E_sum A (by decide : 1 ≤ 4)] at hp
  have ht0 : 0 ≤ T := by linarith
  have h₁₆ := moment_step (I3 M) (S3 A) (F3 4) A (by decide) 4 hA
    (pow_nonneg ht0 3) (by positivity : (0:ℝ) ≤ 1024*M^4) (hits_three hm hA hT)
    (fun t => (hp t).2.2)
  have hb := low_eight hm (Or.inr rfl) hA ht hT
  norm_num at h₁₆
  nlinarith only [h₁₆, mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 712*M^7),
    mul_nonneg (sub_nonneg.mpr ht) (by positivity : (0:ℝ) ≤ T^2*M^12)]

theorem hua_bound {k : ℕ} (hk : k=3 ∨ k=4) : MomentBound k (2*half k) := by
  intro u hu
  obtain ⟨C,hc,h⟩ := divisor_budget k (by omega) hu
  refine ⟨33776*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with M hm A hA
  obtain ⟨T,ht,hT,he⟩ := h M hm
  have h0 : (0:ℝ) < M := by positivity
  rcases hk with rfl | rfl
  · have h8 := low_eight hm (Or.inl rfl) hA ht hT
    change moment A 3 8 ≤ 33776*C*(M:ℝ)^(((8:ℕ):ℝ)-((3:ℕ):ℝ)+u)
    rw [show ((8:ℕ):ℝ)-((3:ℕ):ℝ)+u = (5:ℝ)+u by norm_num,
      Real.rpow_add h0, Real.rpow_ofNat]
    refine h8.trans ?_
    calc
      _ ≤ 33776*T^3*(M:ℝ)^5 := by gcongr <;> norm_num
      _ = _ := by rw [he]; ring
  · have h16 := low_sixteen hm hA ht hT
    change moment A 4 16 ≤ 33776*C*(M:ℝ)^(((16:ℕ):ℝ)-((4:ℕ):ℝ)+u)
    rw [show ((16:ℕ):ℝ)-((4:ℕ):ℝ)+u = (12:ℝ)+u by norm_num,
      Real.rpow_add h0, Real.rpow_ofNat]
    exact h16.trans_eq (by rw [he]; ring)

end PrimePowerHua
end
end PPLow

section PPFinish
open Finset Filter Real
open scoped Classical

noncomputable section
namespace PrimePowerVM

open PrimePowerMoment PrimePowerShift

/-- The full-system estimate at the critical index. -/
def HighFull : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ u : ℝ, 0 < u →
    ∃ p : ℕ, 2 ≤ p ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n M : ℕ, 1 ≤ M → M ≤ p^n →
        ∀ A : Finset ℕ, A ⊆ Icc 1 M →
          ((fullSolutions A k (k*(k+1)/2)).card : ℝ) ≤
            C * ((p : ℝ)^n)^(((k*(k+1)/2 : ℕ) : ℝ)+u)

/-- The rounded power scale includes M and costs at most a factor p.
    The M=1 case has clog p M = 0. -/
lemma clog_window {p M : ℕ} (hp : 2 ≤ p) (hM : 1 ≤ M) :
    M ≤ p^(Nat.clog p M) ∧ p^(Nat.clog p M) ≤ p*M := by
  have hp1 : 1 < p := by omega
  refine ⟨Nat.le_pow_clog hp1 M,?_⟩
  by_cases hz : Nat.clog p M = 0
  · rw [hz,pow_zero]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hpred : Nat.clog p M - 1 < Nat.clog p M := by omega
  have hlt : p^(Nat.clog p M - 1) < M :=
    Nat.pow_lt_of_lt_clog hpred
  calc
    _ = p^(Nat.clog p M - 1 + 1) := by
      rw [Nat.sub_add_cancel (show 1 ≤ Nat.clog p M by omega)]
    _ = p * p^(Nat.clog p M - 1) := pow_succ' _ _
    _ ≤ p*M := Nat.mul_le_mul_left p hlt.le

/-- The loss for forgetting the first k-1 coordinates is exactly s-k. -/
lemma critical_index {k : ℕ} (hk : 1 ≤ k) :
    k*(k-1)/2 + k = k*(k+1)/2 := by
  have he : k*(k+1) = k*(k-1)+2*k := by
    rw [show k+1 = k-1+2 by omega,Nat.mul_add,Nat.mul_comm k 2]
  omega

lemma critical_exponent {k s b : ℕ} (he : b+k = s) (u : ℝ) :
    ((2*s : ℕ) : ℝ) - (k : ℝ) + u =
      (b : ℝ) + ((s : ℝ) + u) := by
  have hc : (b : ℝ) + (k : ℝ) = (s : ℝ) := by
    exact_mod_cast he
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hc]

/-- Transfer one full-system bound at a rounded scale to the actual
    one-dimensional moment on the original set A. -/
lemma transfer_full {k s b p n M : ℕ} {u C : ℝ}
    (hk : 1 ≤ k) (hindex : b+k=s)
    (hb : b = k*(k-1)/2)
    (hM : 1 ≤ M) (hu : 0 < u) (hC : 0 < C)
    (hscale : p^n ≤ p*M)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 M)
    (hfull : ((fullSolutions A k s).card : ℝ) ≤
      C * ((p : ℝ)^n)^((s : ℝ)+u)) :
    moment A k (2*s) ≤
      (((s : ℝ)+1)^(k-1) * C * (p : ℝ)^((s : ℝ)+u)) *
        (M : ℝ)^(((2*s : ℕ) : ℝ) - (k : ℝ) + u) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have heq : moment A k (2*s) = ((solutions A k s).card : ℝ) :=
    powerMoment_eq A k s hk
  have hcount :
      ((solutions A k s).card : ℝ) ≤
        ((s : ℝ)+1)^(k-1) * (M : ℝ)^b *
          ((fullSolutions A k s).card : ℝ) := by
    rw [hb]
    exact_mod_cast solutions_le_full_strong hA hM k s hk
  have hscale' : (p : ℝ)^n ≤ (p : ℝ)*(M : ℝ) := by
    exact_mod_cast hscale
  have hpw :
      ((p : ℝ)^n)^((s : ℝ)+u) ≤
        ((p : ℝ)*(M : ℝ))^((s : ℝ)+u) :=
    Real.rpow_le_rpow (by positivity) hscale' (by positivity)
  calc
    moment A k (2*s) = ((solutions A k s).card : ℝ) := heq
    _ ≤ ((s : ℝ)+1)^(k-1) * (M : ℝ)^b *
          ((fullSolutions A k s).card : ℝ) := hcount
    _ ≤ ((s : ℝ)+1)^(k-1) * (M : ℝ)^b *
          (C * ((p : ℝ)^n)^((s : ℝ)+u)) :=
      mul_le_mul_of_nonneg_left hfull (by positivity)
    _ ≤ ((s : ℝ)+1)^(k-1) * (M : ℝ)^b *
          (C * ((p : ℝ)*(M : ℝ))^((s : ℝ)+u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpw hC.le) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg M),
          critical_exponent hindex u,
          Real.rpow_add hM0 (b : ℝ) ((s : ℝ)+u),
          Real.rpow_natCast]
      ring

/-- The prime and constant may depend on k,u but are fixed before M,A. -/
theorem high_moment_bound (hfull : HighFull)
    {k : ℕ} (hk : 5 ≤ k) :
    MomentBound k (2*half k) := by
  let s := k*(k+1)/2
  let b := k*(k-1)/2
  have hk1 : 1 ≤ k := by omega
  have hs : half k = s := by
    unfold half
    rw [if_neg (show k ≠ 3 by omega),if_neg (show k ≠ 4 by omega)]
  have hindex : b+k=s := critical_index hk1
  rw [hs]
  intro u hu
  obtain ⟨p,hp,C,hC,hraw⟩ := hfull k hk u hu
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  refine ⟨((s : ℝ)+1)^(k-1) * C * (p : ℝ)^((s : ℝ)+u),
    by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM A hA
  obtain ⟨hlo,hhi⟩ := clog_window hp hM
  have hF : ((fullSolutions A k s).card : ℝ) ≤
      C * ((p : ℝ)^(Nat.clog p M))^((s : ℝ)+u) :=
    hraw (Nat.clog p M) M hM hlo A hA
  exact transfer_full (k:=k) (s:=s) (b:=b)
    (p:=p) (n:=Nat.clog p M) (M:=M)
    hk1 hindex rfl hM hu hC hhi hA hF

theorem all_moment_bounds (hfull : HighFull) :
    ∀ k : ℕ, 3 ≤ k → MomentBound k (2*half k) := by
  intro k hk
  by_cases h : k=3 ∨ k=4
  · exact PrimePowerHua.hua_bound h
  · exact high_moment_bound hfull (by omega)

/-- Reduction to the critical joint moment estimate proved below. -/
theorem close_from_full (hfull : HighFull) :
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ k : ℕ, 3 ≤ k → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      let γ : ℝ :=
        if k = 3 then 6 else
        if k = 4 then (17 : ℝ)/2 else 2*((k : ℝ)+1)+2/(k : ℝ)
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        let M : ℕ := ⌊(Real.log (N : ℝ))^(γ+ε)⌋₊
        let P := (Finset.Icc 1 M).filter Nat.Prime
        let Bad := P.filter (fun l =>
          ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
            N = p₁ + p₂ + 2*l^k)
        (Bad.card : ℝ) ≤ δ * (P.card : ℝ) := by
  intro hg k hk ε δ he hd
  exact PrimePowerShift.reduce_all
    (all_moment_bounds hfull) hg k hk ε δ he hd

end PrimePowerVM
end
end PPFinish

section PPMono
open Finset Polynomial
open scoped Classical

noncomputable section
namespace PrimePowerVM

open PrimePowerMoment

def LinearInput : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime], 1 ≤ d → d < p → 17 ≤ p →
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Linear p d n (C * (p : ℝ)^(e * (n : ℝ)))

def monoPacket (A : Finset ℕ) (d : ℕ) : Packet (↥A) d where
  φ i := Polynomial.X ^ (i.val + 1)
  t i := ((i : ℕ) : ℤ)
  w _ := 1

lemma mono_regular (p d : ℕ) [Fact p.Prime] (A : Finset ℕ) :
    regular p (monoPacket A d).φ := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro j
  simp [monoPacket]

variable {p n d R M : ℕ} [Fact p.Prime] {A : Finset ℕ}

lemma mono_root (A : Finset ℕ) (n : ℕ) (α : Freq p (d*n) d) :
    amp n (monoPacket A d) 0 0 α = residueSum A α := by
  simp [amp, monoPacket, block, phase, residueSum]

lemma mono_leaf_unique (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n)
    (y : ℤ) {i j : ↥A}
    (hi : block p n y ((i : ℕ) : ℤ))
    (hj : block p n y ((j : ℕ) : ℤ)) :
    i = j := by
  have h1 := mem_Icc.mp (hA i.property)
  have h2 := mem_Icc.mp (hA j.property)
  have hd : (p : ℤ)^n ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by
    unfold block at hi hj
    rw [show ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) =
        (((i : ℕ) : ℤ) - y) - (((j : ℕ) : ℤ) - y) by ring]
    exact dvd_sub hi hj
  have hd' : p^n ∣ (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)).natAbs := by
    apply Int.natCast_dvd.mp
    rw [Nat.cast_pow]
    exact hd
  apply Subtype.ext
  by_contra h
  have hpos : 0 < (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)).natAbs := by
    omega
  have hle := Nat.le_of_dvd hpos hd'
  omega

lemma mono_leaf_val (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n)
    (y : ℤ) (α : Freq p R d) :
    val n (monoPacket A d) n y α ≤ 1 := by
  classical
  let I := (univ : Finset ↥A).filter
    (fun i => block p n y ((monoPacket A d).t i))
  have hcard : I.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    exact mono_leaf_unique hA hM y
      (i := i) (j := j) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hnorm : ‖amp n (monoPacket A d) n y α‖ ≤ 1 := by
    unfold amp
    rw [← Finset.sum_filter]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ I, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [norm_mul, phase_unit]
        simp [monoPacket]
      _ ≤ (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hcard
  simpa only [val, Nat.sub_self, pow_zero, div_one, one_pow] using
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2

lemma mono_mass_le (R d : ℕ)
    (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n) :
    mass p R n (monoPacket A d) 0 0 ≤
      (Fintype.card (Freq p R d) : ℝ) := by
  have hp0 : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hleaf (y : ℤ) :
      (∑ α : Freq p R d, val n (monoPacket A d) n y α ^ tri d) ≤
        (Fintype.card (Freq p R d) : ℝ) := by
    calc
      _ ≤ ∑ _α : Freq p R d, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro α _
        simpa only [one_pow] using
          pow_le_pow_left₀ (val_nonneg n (monoPacket A d) n y α)
            (mono_leaf_val hA hM y α) (tri d)
      _ = _ := by simp
  unfold mass L
  simp only [Nat.sub_zero]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _j ∈ range (p^n), (Fintype.card (Freq p R d) : ℝ) :=
      Finset.sum_le_sum (fun j _ => hleaf (center p 0 0 j))
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, mul_comm]

lemma mono_full {K : ℝ} (hK : 0 ≤ K)
    (h : Linear p d n K) (hM : M ≤ p^n) (hA : A ⊆ Icc 1 M) :
    ((fullSolutions A d (tri d)).card : ℝ) ≤
      K * ((p : ℝ)^n)^tri d := by
  have hp0 : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlin :=
    h (d*n) le_rfl (monoPacket A d) (mono_regular p d A)
  have hz : 0 < (Fintype.card (Freq p (d*n) d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnorm :
      (∑ α : Freq p (d*n) d, ‖residueSum A α‖^(2*tri d)) /
          ((p : ℝ)^n)^tri d =
        ∑ α : Freq p (d*n) d, val n (monoPacket A d) 0 0 α ^ tri d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [val, Nat.sub_zero, div_pow, mono_root,
      pow_mul ‖residueSum A α‖ 2 (tri d)]
  have hm := hlin.trans
    (mul_le_mul_of_nonneg_left (mono_mass_le (d*n) d hA hM) hK)
  have hn := (div_le_iff₀
    (by positivity : 0 < ((p : ℝ)^n)^tri d)).mp (hnorm.trans_le hm)
  refine (fullSolutions_le_residueMoment A d (tri d) (p^(d*n))).trans ?_
  change
    (∑ α : Freq p (d*n) d, ‖residueSum A α‖^(2*tri d)) /
        (Fintype.card (Freq p (d*n) d) : ℝ) ≤ _
  apply (div_le_iff₀ hz).mpr
  exact hn.trans_eq (by ring)

theorem high_of_linear (h : LinearInput) : HighFull := by
  intro d hd e he
  obtain ⟨p, hpl, hp⟩ := Nat.exists_infinite_primes (d+17)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hC, hlin⟩ :=
    h d p (by omega) (by omega) (by omega) e he
  refine ⟨p, hp.two_le, C, hC, ?_⟩
  intro n M _ hM A hA
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hh := mono_full
    (by positivity : 0 ≤ C * (p : ℝ)^(e * (n : ℝ)))
    (hlin n) hM hA
  change ((fullSolutions A d (tri d)).card : ℝ) ≤
    C * ((p : ℝ)^n)^((tri d : ℝ) + e)
  have heq : ((p : ℝ)^n)^e = (p : ℝ)^(e * (n : ℝ)) := by
    rw [← Real.rpow_natCast_mul hp0.le, mul_comm (n : ℝ) e]
  refine hh.trans_eq ?_
  rw [Real.rpow_add (pow_pos hp0 n),
    Real.rpow_natCast ((p : ℝ)^n) (tri d), heq]
  ring

theorem moment_of_linear (h : LinearInput) :
    ∀ k : ℕ, 3 ≤ k →
      PrimePowerShift.MomentBound k (2 * PrimePowerShift.half k) :=
  all_moment_bounds (high_of_linear h)

end PrimePowerVM
end
end PPMono

section PPAll
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

theorem linear_all : LinearInput := by
  intro d p inst hd₁ hd hp
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro e he
    by_cases h : d = 1
    · subst d
      refine ⟨1,one_pos,fun n => linear_mono (linear_one n) ?_⟩
      rw [one_mul]
      exact Real.one_le_rpow hp₁ (by positivity)
    have hd₀ : 2 ≤ d := by omega
    obtain ⟨B,hB,hlow⟩ := absorb_lower_dimensions (p:=p) hd₀ he
      (fun i hi hid => ih i hid hi (hid.trans hd))
    obtain ⟨r,l,hl₀,hl,hg⟩ := gain_large hd₀ he ((d:ℝ)*tri d + 1)
    let b := d.factorial^(r+1) * max (d^r*B) (5*tri d+4)
    have hb : max (d^r*B) (5*tri d+4) ≤ b :=
      Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _)
    have hb₁ := (le_max_left _ _).trans hb
    have hb₂ := (le_max_right _ _).trans hb
    have hdiv : d.factorial^(r+1) ∣ b := dvd_mul_right _ _
    let m := d^(r+1)*b
    let C := ((p:ℝ)^m)^tri d
    have hC : 0 < C := by unfold C; positivity
    refine ⟨C,hC,?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih' =>
      by_cases hn : n < m
      · refine linear_mono (crude_linear hd₁ n) ?_
        refine le_trans ?_ (le_mul_of_one_le_right hC.le (Real.one_le_rpow hp₁ (by positivity)))
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp₁ hn.le) _
      have hn' : m ≤ n := le_of_not_gt hn
      have h1 : 1 ≤ n :=
        (show 1 ≤ b by omega).trans ((Nat.le_mul_of_pos_left b
          (pow_pos (show 0 < d by omega) _)).trans hn')
      have hs : Smaller p d n e C := ih'
      exact root_step hp hd hl₀ hl h1 hb₂ (by positivity)
        (smaller_le hs he hC le_rfl h1)
        (small_mixed hp hd hd₀ he hC hB hlow hs hl₀ hl hg hb₁ hdiv hn')

theorem critical_all : HighFull := high_of_linear linear_all
end PrimePowerVM
end
end PPAll

theorem Conjectures.Goldbach.SingleNPrimeKthPowerGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ k : ℕ, 3 ≤ k → ∀ ε δ : ℝ, 0 < ε → 0 < δ → let γ : ℝ := if k = 3 then 6 else if k = 4 then (17 : ℝ) / 2 else 2 * ((k : ℝ) + 1) + 2 / (k : ℝ); ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (γ + ε)⌋₊; let P := (Finset.Icc 1 M).filter Nat.Prime; let Bad := P.filter (fun l => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ k); (Bad.card : ℝ) ≤ δ * (P.card : ℝ)) :=
  PrimePowerVM.close_from_full PrimePowerVM.critical_all
