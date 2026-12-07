import Mathlib
import Main
import Conjectures.Cuts.Task880472fb0b5daadb04b588fa

/-! Cell energy of the prime sum off the major arcs, in two regimes: square-root cells
(`X ≤ 4 K^2`) and wide cells (`X^(3/10) ≤ K`, `X^(3/4) ≤ 64 h`). -/

namespace BCE

-- Carried block (MovingCenter up to cell_bound), unchanged from Conjectures.Cuts.Task0bc36a7fc0509e137a59c25d by kewang0622.
namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

namespace Cell

open BalancedGoldbach.MajorKernel (phase norm_phase)
open BalancedShortMajor (arithmeticAmplitude primeExp profile kernel)
open BalancedShiftedResidues (residueWindow)
open BalancedShiftedFixedSharp (polePrimitive)
open GoldbachBalancedLinear (primeWeight)

-- copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma root_at_rat
theorem root_at_rat {q : ℕ} (hq : 0<q) (a : ℕ) : (phase ((a:ℝ)/q))^q=1 := by
  have h : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  rw [←BalancedShortMajor.phase_nat,show (q:ℝ)*((a:ℝ)/q)=(a:ℝ) by field_simp]
  simpa only [Int.cast_natCast] using BalancedShortMajor.phase_integer (a:ℤ)

-- copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma ramanujan_positive
theorem ramanujan_positive {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) :
    (∑ v ∈ (univ : Finset (ZMod q)).filter IsUnit, (phase ((a:ℝ)/q))^v.val) =
      ((ArithmeticFunction.moebius q : ℤ):ℂ) := by
  let P := (univ : Finset (ZMod q)).filter IsUnit
  have hP : P.image ZMod.val=(range q).filter (fun j => j.Coprime q) := by
    ext j
    simp only [mem_image,mem_filter,mem_range,mem_univ,true_and,P]
    constructor
    · rintro ⟨v,hu,rfl⟩
      refine ⟨ZMod.val_lt v,?_⟩
      apply (ZMod.isUnit_iff_coprime _ _).mp
      rwa [ZMod.natCast_zmod_val]
    · rintro ⟨hj,hc⟩
      exact ⟨(j:ZMod q),(ZMod.isUnit_iff_coprime _ _).mpr hc,ZMod.val_natCast_of_lt hj⟩
  have hphase (v : ℕ) :
      (phase ((a:ℝ)/q))^v=(starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v) := by
    have he : (starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v)=
        Complex.exp (2*Real.pi*Complex.I*a*v/q) := by
      rw [GoldbachDensity.rationalPhase,←Complex.exp_conj]
      simp only [map_div₀,map_mul,map_neg,map_ofNat,map_natCast,Complex.conj_I,Complex.conj_ofReal]
      congr 1
      ring
    rw [←BalancedShortMajor.phase_nat]
    change phase ((v:ℝ)*((a:ℝ)/q))=(starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v)
    rw [he,phase]
    congr 1
    push_cast
    ring
  change (∑ v∈P,(phase ((a:ℝ)/q))^v.val)=_
  rw [←sum_image (f:=fun v => (phase ((a:ℝ)/q))^v) (ZMod.val_injective q).injOn,hP]
  simp_rw [hphase]
  rw [←map_sum,GoldbachDensity.coprime_ramanujan_eq_moebius (NeZero.pos q) ha]
  exact map_intCast (starRingEnd ℂ) _

/-- The twisted prime window minus its pole term. -/
def twWin (q a : ℕ) (T : ℝ) (y u : ℕ) : ℂ :=
  (∑ n ∈ Ioc y (y+u), (primeWeight n:ℂ) * (phase ((a:ℝ)/q))^n * (n:ℂ)^((T:ℂ)*Complex.I)) -
    arithmeticAmplitude q * (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)

-- the proof follows prime_prefix_at_rational of Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), with a general twist and in square norm
theorem twWin_sq_le {q a : ℕ} [NeZero q] (ha : a.Coprime q) (T : ℝ) {y u : ℕ} (hq : q ≤ y)
    (hu : u^2 ≤ 16*y) :
    ‖twWin q a T y u‖^2 ≤ 2*(q:ℝ)*(∑ v : ZMod q, ‖residueWindow q T y u v‖^2) +
      2*(((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u))^2 := by
  set w := phase ((a:ℝ)/q) with hwdef
  have hw : ‖w‖=1 := norm_phase _
  have hwq : w^q = 1 := root_at_rat (NeZero.pos q) a
  let P := (univ : Finset (ZMod q)).filter IsUnit
  let f := fun n : ℕ => if IsUnit (n:ZMod q) then w^n * (n:ℂ)^((T:ℂ)*Complex.I) else 0
  have hf (n : ℕ) (hn : n∈Ioc y (y+u)) : ‖f n‖≤1 := by
    have hnp : (0:ℝ)<n := by exact_mod_cast (Nat.zero_le y).trans_lt (mem_Ioc.mp hn).1
    unfold f
    split
    · rw [norm_mul,norm_pow,hw,one_pow,one_mul,
        show ‖(n:ℂ)^((T:ℂ)*Complex.I)‖=1 by
          simpa only [Complex.ofReal_natCast] using BalancedShiftedFixedSharp.norm_phase hnp T]
    · simp
  have hθ : (∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*w^n*(n:ℂ)^((T:ℂ)*Complex.I)) =
      ∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n := by
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hUnit : IsUnit (n:ZMod q) := by
        rw [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp]
        intro hDiv
        exact (not_le.mpr (hq.trans_lt (mem_Ioc.mp hn).1)) (Nat.le_of_dvd (NeZero.pos q) hDiv)
      simp only [f,hUnit,ite_true,mul_assoc]
    · simp only [primeWeight,hp,ite_false,Complex.ofReal_zero,zero_mul]
  set A := polePrimitive T ((y:ℝ)+u) - polePrimitive T y with hA
  have hΛ : (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n) =
      ∑ v∈P,(residueWindow q T y u v + A/(q.totient:ℂ))*w^v.val := by
    have h := BalancedGoldbach.mellin_rational_prefix_decompose y u T hwq
    change _ = ∑ v∈P,_
    rw [← h, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hu : IsUnit (n:ZMod q)
    · simp only [f,hu,ite_true]; ring
    · simp only [f,hu,ite_false,mul_zero]
  have hc : (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n) - arithmeticAmplitude q * A =
      ∑ v∈P, residueWindow q T y u v * w^v.val := by
    rw [hΛ]
    simp only [add_mul,sum_add_distrib,←mul_sum]
    rw [ramanujan_positive ha]
    unfold arithmeticAmplitude
    ring
  have hPow := BalancedLocalPowers.prime_weight_error y u hu f hf
  have hsplit : twWin q a T y u = ((∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n) -
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n)) +
      ∑ v∈P, residueWindow q T y u v * w^v.val := by
    rw [← hc, twWin, hθ]; ring
  have hLc : ‖(∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n) -
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n)‖ ≤
      ((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u) := by
    rw [norm_sub_rev]; exact hPow
  have hR : ‖∑ v∈P, residueWindow q T y u v * w^v.val‖ ≤ ∑ v∈P, ‖residueWindow q T y u v‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl
    intro v _
    rw [norm_mul,norm_pow,hw,one_pow,mul_one]
  have hCS : (∑ v∈P, ‖residueWindow q T y u v‖)^2 ≤
      (q:ℝ) * ∑ v : ZMod q, ‖residueWindow q T y u v‖^2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := P) (f := fun v => ‖residueWindow q T y u v‖)
    have hcard : (P.card:ℝ) ≤ q := by
      exact_mod_cast (card_filter_le _ _).trans_eq (ZMod.card q)
    have h2 : (∑ v∈P, ‖residueWindow q T y u v‖^2) ≤ ∑ v : ZMod q, ‖residueWindow q T y u v‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    calc _ ≤ (P.card:ℝ) * ∑ v∈P, ‖residueWindow q T y u v‖^2 := h1
      _ ≤ (q:ℝ) * ∑ v : ZMod q, ‖residueWindow q T y u v‖^2 :=
          mul_le_mul hcard h2 (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [hsplit]
  have hn := norm_add_le ((∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n) -
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n))
      (∑ v∈P, residueWindow q T y u v * w^v.val)
  have hLc0 := (norm_nonneg _).trans hLc
  have hR0 : 0 ≤ ∑ v∈P, ‖residueWindow q T y u v‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h3 := hn.trans (add_le_add hLc hR)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg ((((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u)) -
    ∑ v∈P, ‖residueWindow q T y u v‖), hCS, h4]

theorem twWin_variance (hGRH : Goldbach.GRH) : ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ) [NeZero q] (T : ℝ) (X u : ℕ),
    a.Coprime q → 3 ≤ X → q ≤ X → |T| ≤ (X:ℝ)^2 → 1 ≤ u → 3*u ≤ X → u^2 ≤ 16*X →
    (∑ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2) ≤
      2*(q:ℝ)*(2*(C*(u:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
        2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2 := by
  obtain ⟨C, hC, hmean⟩ := BalancedGoldbach.discrete_residue_mellin_mean hGRH
  refine ⟨C, hC, ?_⟩
  intro q a _ T X u ha hX hqX hT hu1 hu3 hu16
  have hu3' : (u:ℝ) ≤ (X:ℝ)/3 := by
    have : (3:ℝ)*(u:ℝ) ≤ X := by exact_mod_cast hu3
    linarith
  have hm := hmean q T X u (by omega) hqX hT hu1 hu3'
  have hpoint : ∀ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2 ≤
      2*(q:ℝ)*(∑ v : ZMod q, ‖residueWindow q T y u v‖^2) + 2*(70*(Real.log X)^2)^2 := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_Ico.mp hy
    have h1 := twWin_sq_le ha T (y := y) (u := u) (hqX.trans hy1) (hu16.trans (by omega))
    have hlog := BalancedGoldbach.log_power_cost X (y+u) hX (by omega)
    have hlog' : ((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u) ≤ 70*(Real.log X)^2 := by
      simpa only [Nat.cast_add] using hlog
    have h0 : 0 ≤ ((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u) := by
      have : (0:ℝ) ≤ Real.log ((y:ℝ)+(u:ℝ)) := by
        rw [← Nat.cast_add]; exact Real.log_natCast_nonneg _
      positivity
    have h2 := pow_le_pow_left₀ h0 hlog' 2
    linarith
  have hre : (∑ y ∈ Ico X (2*X), ∑ v : ZMod q, ‖residueWindow q T y u v‖^2) =
      ∑ v : ZMod q, ∑ j ∈ range X, ‖residueWindow q T ((X:ℝ)+j) u v‖^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [Finset.sum_Ico_eq_sum_range, show 2*X - X = X by omega]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_add]
  calc (∑ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2)
      ≤ ∑ y ∈ Ico X (2*X), (2*(q:ℝ)*(∑ v : ZMod q, ‖residueWindow q T y u v‖^2) +
          2*(70*(Real.log X)^2)^2) := sum_le_sum hpoint
    _ = 2*(q:ℝ)*(∑ v : ZMod q, ∑ j ∈ range X, ‖residueWindow q T ((X:ℝ)+j) u v‖^2) +
          2*(X:ℝ)*(70*(Real.log X)^2)^2 := by
        rw [sum_add_distrib, ← mul_sum, hre, sum_const, Nat.card_Ico, nsmul_eq_mul,
          show 2*X - X = X by omega]
        ring
    _ ≤ _ := by
        have hq0 : (0:ℝ) ≤ 2*(q:ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hm hq0]

theorem norm_expI_sub (A B : ℝ) :
    ‖Complex.exp ((A:ℂ)*Complex.I) - Complex.exp ((B:ℂ)*Complex.I)‖ ≤ |A - B| := by
  have h : Complex.exp ((A:ℂ)*Complex.I) - Complex.exp ((B:ℂ)*Complex.I) =
      Complex.exp ((B:ℂ)*Complex.I) * (Complex.exp (Complex.I * ((A - B : ℝ):ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem cpow_eq_exp {x : ℝ} (hx : 0 < x) (T : ℝ) :
    (x:ℂ)^((T:ℂ)*Complex.I) = Complex.exp (((T*Real.log x : ℝ):ℂ)*Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  congr 1
  push_cast; ring

theorem cpow_step {m : ℝ} (hm : 1 ≤ m) (T : ℝ) :
    ‖((m+1:ℝ):ℂ)^((T:ℂ)*Complex.I) - (polePrimitive T (m+1) - polePrimitive T m)‖ ≤ |T|/m := by
  rw [← BalancedShiftedFixedSharp.integral_phase_eq]
  have hconst : (((m+1:ℝ):ℂ)^((T:ℂ)*Complex.I)) =
      ∫ _t in m..(m+1), (((m+1:ℝ):ℂ)^((T:ℂ)*Complex.I)) := by
    rw [intervalIntegral.integral_const]; simp
  rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_cpow' (by simp))]
  have hb : ∀ t ∈ Set.uIoc m (m+1),
      ‖((m+1:ℝ):ℂ)^((T:ℂ)*Complex.I) - (t:ℂ)^((T:ℂ)*Complex.I)‖ ≤ |T|/m := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [cpow_eq_exp (by linarith) T, cpow_eq_exp ht0 T]
    refine (norm_expI_sub _ _).trans ?_
    rw [← mul_sub, abs_mul]
    have hlog : |Real.log (m+1) - Real.log t| ≤ 1/m := by
      have h1 : Real.log t ≤ Real.log (m+1) := Real.log_le_log ht0 ht.2
      rw [abs_of_nonneg (by linarith)]
      have h2 : Real.log (m+1) - Real.log t = Real.log ((m+1)/t) := by
        rw [Real.log_div (by linarith) ht0.ne']
      rw [h2]
      have h3 : Real.log ((m+1)/t) ≤ (m+1)/t - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h4 : (m+1)/t - 1 ≤ 1/m := by
        rw [div_sub_one ht0.ne', div_le_div_iff₀ ht0 (by linarith)]
        nlinarith [ht.1, ht.2]
      linarith
    calc |T| * |Real.log (m+1) - Real.log t| ≤ |T| * (1/m) :=
          mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      _ = |T|/m := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using h

theorem pole_sum_error (T : ℝ) (y u : ℕ) (hy : 1 ≤ y) :
    ‖(∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
      (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)‖ ≤ (u:ℝ)*(|T|/y) := by
  have hy0 : (0:ℝ) < y := by exact_mod_cast hy
  induction u with
  | zero =>
    rw [Nat.add_zero, Finset.Ioc_self, Finset.sum_empty]
    simp
  | succ u ih =>
    rw [show y + (u+1) = (y+u)+1 by ring, Finset.sum_Ioc_succ_top (by omega)]
    have hstep := cpow_step (m := (y:ℝ)+u) (by
      have : (1:ℝ) ≤ y := by exact_mod_cast hy
      have : (0:ℝ) ≤ u := Nat.cast_nonneg _
      linarith) T
    have hle : |T|/((y:ℝ)+u) ≤ |T|/y :=
      div_le_div_of_nonneg_left (abs_nonneg _) hy0 (by
        have : (0:ℝ) ≤ u := Nat.cast_nonneg _
        linarith)
    have hcast : (((y+u+1:ℕ)):ℂ) = (((y:ℝ)+u+1:ℝ):ℂ) := by push_cast; ring
    have hcast2 : ((y:ℝ)+((u+1:ℕ):ℝ)) = (y:ℝ)+u+1 := by push_cast; ring
    rw [hcast, hcast2]
    have e : (∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) + (((y:ℝ)+u+1:ℝ):ℂ)^((T:ℂ)*Complex.I) -
        (polePrimitive T ((y:ℝ)+u+1) - polePrimitive T y) =
        ((∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
          (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)) +
        ((((y:ℝ)+u+1:ℝ):ℂ)^((T:ℂ)*Complex.I) -
          (polePrimitive T ((y:ℝ)+u+1) - polePrimitive T ((y:ℝ)+u))) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ih (hstep.trans hle)).trans (le_of_eq ?_))
    push_cast
    ring

-- copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma sum_window_range
theorem sum_window_range' (x t : ℕ) (f : ℕ→ℂ) :
    (∑ n∈Ioc x (x+t),f n)=∑ i∈range t,f (x+1+i) := by
  rw [show Ioc x (x+t)=Ico (x+1) (x+t+1) by ext j; simp only [mem_Ioc,mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range]
  simp only [show x+t+1-(x+1)=t by omega,add_comm]

-- the summation-by-parts identity inside follows abel_translated of Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran)
/-- Summation by parts in square norm. -/
theorem abel_sq (c g : ℕ → ℂ) (y h : ℕ) {d : ℝ}
    (hg1 : ‖g (y+1+h)‖ ≤ 1)
    (hgd : ∀ j < h, ‖g (y+1+j) - g (y+1+(j+1))‖ ≤ d) :
    ‖∑ n ∈ Ioc y (y+h), c n * g n‖^2 ≤
      2*‖∑ n ∈ Ioc y (y+h), c n‖^2 +
        2*d^2*(h:ℝ)*∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), c n‖^2 := by
  let a := fun i : ℕ => c (y+1+i)
  let v := fun i : ℕ => g (y+1+i)
  let b := fun u => ∑ j∈range u,a j
  have hb (u : ℕ) : b u = ∑ n ∈ Ioc y (y+u), c n := by
    dsimp only [b,a]; rw [←sum_window_range']
  have hId (u : ℕ) : (∑ j∈range u,a j*v j)=b u*v u+∑ j∈range u,b (j+1)*(v j-v (j+1)) := by
    induction u with
    | zero => simp [b]
    | succ u ih =>
      rw [sum_range_succ,ih,sum_range_succ]
      have h : b (u+1)=b u+a u := sum_range_succ _ _
      rw [h]
      ring
  rw [sum_window_range']
  change ‖∑ j∈range h,a j*v j‖^2 ≤ _
  rw [hId]
  have hFirst : ‖b h*v h‖≤‖b h‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hg1
  have hSecond : ‖∑ j∈range h,b (j+1)*(v j-v (j+1))‖ ≤ d*∑ j∈range h,‖b (j+1)‖ := by
    refine (norm_sum_le ..).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgd j (mem_range.mp hj)) (norm_nonneg _)
  have hCS : (∑ j∈range h,‖b (j+1)‖)^2 ≤ (h:ℝ)*∑ j∈range h,‖b (j+1)‖^2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range h) (f := fun j => ‖b (j+1)‖)
    simpa only [card_range] using this
  have hB0 : 0 ≤ ∑ j∈range h,‖b (j+1)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h1 := (norm_add_le (b h*v h) (∑ j∈range h,b (j+1)*(v j-v (j+1)))).trans
    (add_le_add hFirst hSecond)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖b h‖ + d*∑ j∈range h,‖b (j+1)‖)^2 ≤
      2*‖b h‖^2 + 2*d^2*(∑ j∈range h,‖b (j+1)‖)^2 := by
    nlinarith [sq_nonneg (‖b h‖ - d*∑ j∈range h,‖b (j+1)‖)]
  have h4 : 2*d^2*(∑ j∈range h,‖b (j+1)‖)^2 ≤ 2*d^2*((h:ℝ)*∑ j∈range h,‖b (j+1)‖^2) :=
    mul_le_mul_of_nonneg_left hCS (by positivity)
  have e : (∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), c n‖^2) = ∑ j∈range h,‖b (j+1)‖^2 := by
    apply sum_congr rfl
    intro j _
    rw [hb]
  rw [← hb h, e]
  linarith

/-- The slowly varying phase that remains after the Mellin twist is removed. -/
def gph (η T : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2*Real.pi*η*(n:ℝ) - T*Real.log (n:ℝ) : ℝ):ℂ)*Complex.I)

theorem norm_gph (η T : ℝ) (n : ℕ) : ‖gph η T n‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_pow_eq (η T : ℝ) {n : ℕ} (hn : 0 < n) :
    (phase η)^n = (n:ℂ)^((T:ℂ)*Complex.I) * gph η T n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [← BalancedShortMajor.phase_nat, ← Complex.ofReal_natCast n, cpow_eq_exp hn0 T, gph,
    ← Complex.exp_add]
  unfold phase
  congr 1
  push_cast; ring

theorem gph_step (η : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {n : ℕ} (hn : x₀ ≤ n) :
    ‖gph η (2*Real.pi*η*x₀) n - gph η (2*Real.pi*η*x₀) (n+1)‖ ≤
      2*Real.pi*|η| *(((n:ℝ)+1-x₀)/x₀) := by
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le hx₀ hn
  unfold gph
  refine (norm_expI_sub _ _).trans ?_
  have hL1 : Real.log ((n:ℝ)+1) - Real.log n ≤ 1/(n:ℝ) := by
    rw [← Real.log_div (by positivity) hn0.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    have e : ((n:ℝ)+1)/n - 1 = 1/(n:ℝ) := by field_simp; ring
    linarith
  have hL2 : 1/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) - Real.log n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    have e : 1 - (((n:ℝ)+1)/n)⁻¹ = 1/((n:ℝ)+1) := by field_simp; ring
    linarith
  have hcast : ((n+1:ℕ):ℝ) = (n:ℝ)+1 := by push_cast; ring
  rw [hcast]
  set L := Real.log ((n:ℝ)+1) - Real.log n with hL
  have e : (2*Real.pi*η*(n:ℝ) - 2*Real.pi*η*x₀*Real.log (n:ℝ)) -
      (2*Real.pi*η*((n:ℝ)+1) - 2*Real.pi*η*x₀*Real.log ((n:ℝ)+1)) = -(2*Real.pi*η*(1 - x₀*L)) := by
    rw [hL]; ring
  rw [e, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos Real.pi_pos]
  have h1 : 0 ≤ 1 - x₀*L := by
    have h2 : x₀*L ≤ x₀*(1/(n:ℝ)) := mul_le_mul_of_nonneg_left hL1 hx₀.le
    have h3 : x₀*(1/(n:ℝ)) ≤ 1 := by rw [mul_one_div, div_le_one hn0]; exact hn
    linarith
  have h2 : 1 - x₀*L ≤ ((n:ℝ)+1-x₀)/x₀ := by
    have h3 : x₀*(1/((n:ℝ)+1)) ≤ x₀*L := mul_le_mul_of_nonneg_left hL2 hx₀.le
    have h4 : 1 - x₀*(1/((n:ℝ)+1)) = ((n:ℝ)+1-x₀)/((n:ℝ)+1) := by field_simp
    have h5 : ((n:ℝ)+1-x₀)/((n:ℝ)+1) ≤ ((n:ℝ)+1-x₀)/x₀ :=
      div_le_div_of_nonneg_left (by linarith) hx₀ (by linarith)
    linarith
  rw [abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The coefficient sequence on the fixed interval after the model is removed. -/
def coef (q a : ℕ) (n : ℕ) : ℂ :=
  (primeWeight n:ℂ) * (phase ((a:ℝ)/q))^n - arithmeticAmplitude q

def cTw (q a : ℕ) (T : ℝ) (n : ℕ) : ℂ := coef q a n * (n:ℂ)^((T:ℂ)*Complex.I)

theorem cTw_sum (q a : ℕ) (T : ℝ) (y u : ℕ) :
    (∑ n ∈ Ioc y (y+u), cTw q a T n) = twWin q a T y u -
      arithmeticAmplitude q * ((∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
        (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)) := by
  unfold cTw coef twWin
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

theorem cTw_sum_sq {q a : ℕ} [NeZero q] (T : ℝ) {y u : ℕ} (hy : 1 ≤ y) :
    ‖∑ n ∈ Ioc y (y+u), cTw q a T n‖^2 ≤ 2*‖twWin q a T y u‖^2 + 2*((u:ℝ)*(|T|/y))^2 := by
  rw [cTw_sum]
  have h1 := pole_sum_error T y u hy
  have h2 : ‖arithmeticAmplitude q * ((∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
      (polePrimitive T ((y:ℝ)+u) - polePrimitive T y))‖ ≤ (u:ℝ)*(|T|/y) := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖(∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
          (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)‖ :=
          mul_le_mul_of_nonneg_right BalancedShortMajor.norm_amplitude_le_one (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1
  have h3 := norm_sub_le (twWin q a T y u) (arithmeticAmplitude q *
      ((∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
        (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)))
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (h3.trans (add_le_add le_rfl h2)) 2
  nlinarith [sq_nonneg (‖twWin q a T y u‖ - (u:ℝ)*(|T|/y))]

def bseq (q a x H : ℕ) (η : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ioc x (x+H) then coef q a n * (phase η)^n else 0

theorem window_inside {q a : ℕ} {x H h y : ℕ} (η : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hyh : y + h ≤ x + H) :
    ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖^2 ≤
      2*‖∑ n ∈ Ioc y (y+h), cTw q a (2*Real.pi*η*x) n‖^2 +
      2*(2*Real.pi*|η| *(((H:ℝ)+1)/x))^2*(h:ℝ)*
        ∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), cTw q a (2*Real.pi*η*x) n‖^2 := by
  set T := 2*Real.pi*η*(x:ℝ) with hT
  have hx0 : (0:ℝ) < x := by exact_mod_cast hx
  have e : (∑ n ∈ Ioc y (y+h), bseq q a x H η n) =
      ∑ n ∈ Ioc y (y+h), cTw q a T n * gph η T n := by
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    have hmem : n ∈ Ioc x (x+H) := mem_Ioc.mpr ⟨by omega, by omega⟩
    rw [bseq, if_pos hmem, cTw, phase_pow_eq η T (by omega : 0 < n)]
    ring
  rw [e]
  apply abel_sq
  · rw [norm_gph]
  · intro j hj
    have hn : (x:ℝ) ≤ ((y+1+j:ℕ):ℝ) := by exact_mod_cast (by omega : x ≤ y+1+j)
    have hs := gph_step η hx0 hn
    rw [show y+1+(j+1) = (y+1+j)+1 by ring]
    refine hs.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ hx0.le
    have h5 : ((y+1+j:ℕ):ℝ) ≤ (x:ℝ) + H := by exact_mod_cast (by omega : y+1+j ≤ x+H)
    linarith

theorem moving_energy (hGRH : Goldbach.GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q a : ℕ) [NeZero q] (X x H h : ℕ) (η : ℝ),
    a.Coprime q → 3 ≤ X → q ≤ X → 1 ≤ h → 3*h ≤ X → h^2 ≤ 16*X → X + h ≤ x → x + H < 2*X →
    2*Real.pi*|η| * (x:ℝ) ≤ (X:ℝ)^2 →
    (∑ y ∈ Ico X (2*X), ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖^2) ≤
      (2 + 2*((2*Real.pi*|η| * (((H:ℝ)+1)/x))*(h:ℝ))^2) *
        (2*(2*(q:ℝ)*(2*(C*(h:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
          2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2)) +
      ((H:ℝ)+1)*((4 + 4*((2*Real.pi*|η| * (((H:ℝ)+1)/x))*(h:ℝ))^2) *
        ((h:ℝ)*(2*Real.pi*|η|))^2) +
      2*(h:ℝ)*((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 := by
  obtain ⟨C, hC, hvar⟩ := twWin_variance hGRH
  refine ⟨C, hC, ?_⟩
  intro q a _ X x H h η ha hX hqX hh1 hh3 hh16 hXx hxH hTX
  set T := 2*Real.pi*η*(x:ℝ) with hT
  have hTabs : |T| = 2*Real.pi*|η| * (x:ℝ) := by
    rw [hT, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos Real.pi_pos,
      abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ (x:ℝ))]
  have hTX' : |T| ≤ (X:ℝ)^2 := by rw [hTabs]; exact hTX
  set d := 2*Real.pi*|η| * (((H:ℝ)+1)/x) with hd
  set ε := (h:ℝ)*(2*Real.pi*|η|) with hε
  set Vb := 2*(q:ℝ)*(2*(C*(h:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
          2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2 with hVb
  have hXpos : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hx1 : 1 ≤ x := by omega
  have hx0 : (0:ℝ) < x := by exact_mod_cast hx1
  have hV : ∀ u, 1 ≤ u → u ≤ h → (∑ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2) ≤ Vb := by
    intro u hu1 huh
    have h1 := hvar q a T X u ha hX hqX hTX' hu1 (by omega) ((Nat.pow_le_pow_left huh 2).trans hh16)
    refine h1.trans ?_
    rw [hVb]
    have hu' : (u:ℝ) ≤ h := by exact_mod_cast huh
    gcongr
  have hlogX : 0 ≤ Real.log (3*(X:ℝ)) + 1 := by
    have h3 : (3:ℝ) ≤ X := by exact_mod_cast hX
    have : 0 ≤ Real.log (3*(X:ℝ)) := Real.log_nonneg (by linarith)
    linarith
  let F₁ : ℕ → ℝ := fun y => 2*(2*‖twWin q a T y h‖^2) +
    2*d^2*(h:ℝ)*∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2)
  let F₂ : ℕ → ℝ := fun y => if (y < x ∧ x < y + h) ∨ (y < x + H ∧ x + H < y + h) then
    ((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 else 0
  let F₃ : ℕ → ℝ := fun y => if x ≤ y ∧ y + h ≤ x + H then (4 + 4*(d*(h:ℝ))^2)*ε^2 else 0
  have hF₁ : ∀ y, 0 ≤ F₁ y := fun y => by dsimp only [F₁]; positivity
  have hF₂ : ∀ y, 0 ≤ F₂ y := fun y => by dsimp only [F₂]; split_ifs <;> positivity
  have hF₃ : ∀ y, 0 ≤ F₃ y := fun y => by dsimp only [F₃]; split_ifs <;> positivity
  have hpt : ∀ y ∈ Ico X (2*X),
      ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖^2 ≤ F₁ y + F₃ y + F₂ y := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_Ico.mp hy
    by_cases hin : x ≤ y ∧ y + h ≤ x + H
    · have hw := window_inside (q := q) (a := a) η hx1 hin.1 hin.2
      have hpre : ∀ u, u ≤ h → ‖∑ n ∈ Ioc y (y+u), cTw q a T n‖^2 ≤
          2*‖twWin q a T y u‖^2 + 2*ε^2 := by
        intro u hu
        have h1 := cTw_sum_sq (q := q) (a := a) T (y := y) (u := u) (by omega)
        refine h1.trans ?_
        have hy0 : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
        have hxy : (x:ℝ) ≤ y := by exact_mod_cast hin.1
        have h2 : (u:ℝ)*(|T|/y) ≤ ε := by
          rw [hε]
          apply mul_le_mul (by exact_mod_cast hu) _ (by positivity) (Nat.cast_nonneg _)
          rw [hTabs, div_le_iff₀ hy0]
          exact mul_le_mul_of_nonneg_left hxy (by positivity)
        have h3 : 0 ≤ (u:ℝ)*(|T|/y) := by positivity
        nlinarith [pow_le_pow_left₀ h3 h2 2]
      refine hw.trans ?_
      have e1 := hpre h le_rfl
      have e2 : (∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), cTw q a T n‖^2) ≤
          ∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2 + 2*ε^2) :=
        sum_le_sum fun j hj => hpre (j+1) (by have := mem_range.mp hj; omega)
      have e3 : 2*d^2*(h:ℝ)*(∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), cTw q a T n‖^2) ≤
          2*d^2*(h:ℝ)*∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2 + 2*ε^2) :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      have e4 : (∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2 + 2*ε^2)) =
          (∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2)) + (h:ℝ)*(2*ε^2) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have e5 : F₃ y = (4 + 4*(d*(h:ℝ))^2)*ε^2 := by
        dsimp only [F₃]; rw [if_pos hin]
      have := hF₂ y
      rw [e4] at e3
      rw [e5]
      dsimp only [F₁]
      nlinarith [e1, e3]
    · by_cases hout : y + h ≤ x ∨ x + H ≤ y
      · have hz : (∑ n ∈ Ioc y (y+h), bseq q a x H η n) = 0 := by
          apply sum_eq_zero
          intro n hn
          obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
          have hno : n ∉ Ioc x (x+H) := by
            intro hm
            obtain ⟨h3, h4⟩ := mem_Ioc.mp hm
            omega
          simp only [bseq, hno, if_false]
        rw [hz, norm_zero]
        have h1 := hF₁ y
        have h2 := hF₂ y
        have h4 := hF₃ y
        have h3 : (0:ℝ)^2 = 0 := by norm_num
        linarith
      · have hstr : (y < x ∧ x < y + h) ∨ (y < x + H ∧ x + H < y + h) := by omega
        have hb : ∀ n ∈ Ioc y (y+h), ‖bseq q a x H η n‖ ≤ Real.log (3*(X:ℝ)) + 1 := by
          intro n hn
          obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
          unfold bseq
          split_ifs
          · rw [norm_mul, norm_pow, norm_phase, one_pow, mul_one, coef]
            refine (norm_sub_le _ _).trans
              (add_le_add ?_ BalancedShortMajor.norm_amplitude_le_one)
            rw [norm_mul, norm_pow, norm_phase, one_pow, mul_one]
            refine (BalancedLocalPowers.norm_prime_weight n).trans ?_
            apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
            exact_mod_cast (by omega : n ≤ 3*X)
          · rw [norm_zero]; exact hlogX
        have hs : ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖ ≤ (h:ℝ)*(Real.log (3*(X:ℝ))+1) := by
          refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans (le_of_eq ?_))
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
          simp
        have h1 := hF₁ y
        have h4 := hF₃ y
        have h5 := pow_le_pow_left₀ (norm_nonneg _) hs 2
        have h6 : F₂ y = ((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 := by
          dsimp only [F₂]; rw [if_pos hstr]
        linarith
  have hcol : ∀ u, 1 ≤ u → u ≤ h →
      (∑ y ∈ Ico X (2*X), (2*‖twWin q a T y u‖^2)) ≤ 2*Vb := by
    intro u hu1 huh
    rw [← mul_sum]
    have := hV u hu1 huh
    linarith
  have hsum1 : (∑ y ∈ Ico X (2*X), F₁ y) ≤ (2 + 2*(d*(h:ℝ))^2)*(2*Vb) := by
    have hA : (∑ y ∈ Ico X (2*X), 2*(2*‖twWin q a T y h‖^2)) ≤ 2*(2*Vb) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol h hh1 le_rfl) (by norm_num)
    have hB : (∑ y ∈ Ico X (2*X), 2*d^2*(h:ℝ)*∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2)) ≤
        2*d^2*(h:ℝ)*((h:ℝ)*(2*Vb)) := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (∑ j ∈ range h, ∑ y ∈ Ico X (2*X), (2*‖twWin q a T y (j+1)‖^2))
          ≤ ∑ _j ∈ range h, (2*Vb) :=
            sum_le_sum fun j hj => hcol (j+1) (by omega) (by have := mem_range.mp hj; omega)
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    dsimp only [F₁]
    rw [sum_add_distrib]
    calc _ ≤ 2*(2*Vb) + 2*d^2*(h:ℝ)*((h:ℝ)*(2*Vb)) := add_le_add hA hB
      _ = _ := by ring
  have hsum2 : (∑ y ∈ Ico X (2*X), F₂ y) ≤ 2*(h:ℝ)*((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 := by
    dsimp only [F₂]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hsub : (Ico X (2*X)).filter (fun y => (y < x ∧ x < y + h) ∨ (y < x + H ∧ x + H < y + h)) ⊆
        Ico (x - h) x ∪ Ico (x + H - h) (x + H) := by
      intro y hy
      obtain ⟨_, hy'⟩ := mem_filter.mp hy
      rcases hy' with h1 | h1
      · exact mem_union_left _ (mem_Ico.mpr ⟨by omega, h1.1⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, h1.1⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ico, Nat.card_Ico] at hc
    have hc2 : ((Ico X (2*X)).filter
        (fun y => (y < x ∧ x < y + h) ∨ (y < x + H ∧ x + H < y + h))).card ≤ 2*h := by omega
    exact_mod_cast hc2
  have hsum3 : (∑ y ∈ Ico X (2*X), F₃ y) ≤ ((H:ℝ)+1)*((4 + 4*(d*(h:ℝ))^2)*ε^2) := by
    dsimp only [F₃]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hsub : (Ico X (2*X)).filter (fun y => x ≤ y ∧ y + h ≤ x + H) ⊆ Icc x (x + H) := by
      intro y hy
      obtain ⟨_, hy'⟩ := mem_filter.mp hy
      exact mem_Icc.mpr ⟨hy'.1, by omega⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hc2 : ((Ico X (2*X)).filter (fun y => x ≤ y ∧ y + h ≤ x + H)).card ≤ H + 1 := by omega
    exact_mod_cast hc2
  calc (∑ y ∈ Ico X (2*X), ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖^2)
      ≤ ∑ y ∈ Ico X (2*X), (F₁ y + F₃ y + F₂ y) := sum_le_sum hpt
    _ = (∑ y ∈ Ico X (2*X), F₁ y) + (∑ y ∈ Ico X (2*X), F₃ y) + ∑ y ∈ Ico X (2*X), F₂ y := by
        rw [sum_add_distrib, sum_add_distrib]
    _ ≤ _ := add_le_add (add_le_add hsum1 hsum3) hsum2

-- copied from Conjectures.Goldbach.WindowPowerException (zhu-chen), lemma WindowGrhArc.interior_energy
theorem interior_energy (X h : ℕ) (b : ℕ → ℂ) (hsmall : h≤X)
    (supp : ∀ n, n≤X+h ∨ 2*X≤n → b n=0) :
    (∑ m∈range (4*X+1+h), ‖Vcr.moving (4*X+1) h b m‖^2) =
      ∑ y∈Ico X (2*X), ‖∑ n∈Ioc y (y+h), b n‖^2 := by
  let S := (Ico X (2*X)).image (fun y => y+h)
  have sub : S ⊆ range (4*X+1+h) := by
    intro m hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    have := (mem_Ico.mp hy).2
    exact mem_range.mpr (by omega)
  have z (m : ℕ) (hm : m ∉ S) : Vcr.moving (4*X+1) h b m=0 := by
    rw [Vcr.V21l]; apply sum_eq_zero
    intro n hn
    obtain ⟨_,nl,nu⟩ := mem_filter.mp hn
    apply supp
    by_contra! out
    apply hm
    apply mem_image.mpr ⟨m-h,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [←sum_subset sub (by intro m _ hm; simp [z m hm])]
  unfold S
  rw [sum_image (by intro i _ j _ e; dsimp at e; omega)]
  apply sum_congr rfl
  intro y hy
  rw [Vcr.V21l]
  have e : (range (4*X+1)).filter (fun n => y+h+1-h≤n ∧ n≤y+h) = Ioc y (y+h) := by
    ext n; simp only [mem_filter,mem_range,mem_Ioc]; have t := (mem_Ico.mp hy).2; omega
  rw [e]

theorem poly_eq (q a x H X : ℕ) (η s : ℝ) (hX : x + H < 4*X + 1) :
    Vcr.poly (4*X+1) (bseq q a x H η) s =
      primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s) := by
  unfold Vcr.poly
  rw [primeExp, profile, BalancedShortMajor.kernel_eq_sum, mul_sum, ← sum_sub_distrib]
  have hsub : Ioc x (x+H) ⊆ range (4*X+1) := by
    intro n hn; exact mem_range.mpr (by have := (mem_Ioc.mp hn).2; omega)
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro n hn
    rw [bseq, if_pos hn, coef]
    have h1 : V31.phase ((n:ℝ)*s) = (phase s)^n := BalancedShortMajor.phase_nat n s
    rw [h1, BalancedShortMajor.phase_additive (η+s), BalancedShortMajor.phase_additive η s,
      mul_pow, mul_pow]
    ring
  · intro n _ hn
    rw [bseq, if_neg hn, zero_mul]

/-- The difference between the prime sum and its model, integrated over a short arc around a/q+η. -/
theorem cellA (hGRH : Goldbach.GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q a : ℕ) [NeZero q] (X x H h : ℕ) (η δ : ℝ),
    a.Coprime q → 3 ≤ X → q ≤ X → 1 ≤ h → 3*h ≤ X → h^2 ≤ 16*X → X + h ≤ x → x + H < 2*X →
    2*Real.pi*|η| * (x:ℝ) ≤ (X:ℝ)^2 → 0 ≤ δ → 6*(h:ℝ)*δ ≤ 1 →
    (h:ℝ)^2/4*(∫ s in (-δ)..δ, ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖^2) ≤
      (2 + 2*((2*Real.pi*|η| * (((H:ℝ)+1)/x))*(h:ℝ))^2) *
        (2*(2*(q:ℝ)*(2*(C*(h:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
          2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2)) +
      ((H:ℝ)+1)*((4 + 4*((2*Real.pi*|η| * (((H:ℝ)+1)/x))*(h:ℝ))^2) *
        ((h:ℝ)*(2*Real.pi*|η|))^2) +
      2*(h:ℝ)*((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 := by
  obtain ⟨C, hC, hen⟩ := moving_energy hGRH
  refine ⟨C, hC, ?_⟩
  intro q a _ X x H h η δ ha hX hqX hh1 hh3 hh16 hXx hxH hTX hδ hw
  have g := Vcr.V1zo (4*X+1) h (bseq q a x H η) δ hh1 hδ hw
  have supp : ∀ n, n≤X+h ∨ 2*X≤n → bseq q a x H η n = 0 := by
    intro n hn
    have hno : n ∉ Ioc x (x+H) := by
      intro hm
      obtain ⟨h3, h4⟩ := mem_Ioc.mp hm
      omega
    simp only [bseq, hno, if_false]
  rw [interior_energy X h _ (by omega) supp] at g
  have e : (fun s => ‖Vcr.poly (4*X+1) (bseq q a x H η) s‖^2) =
      fun s => ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖^2 := by
    funext s
    rw [poly_eq q a x H X η s (by omega)]
  rw [e] at g
  exact g.trans (hen q a X x H h η ha hX hqX hh1 hh3 hh16 hXx hxH hTX)

end Cell

end

end MovingCenter

namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

namespace Cell

open BalancedGoldbach.MajorKernel (phase norm_phase window)
open BalancedShortMajor (arithmeticAmplitude primeExp profile kernel majorSet)
open MeasureTheory

theorem norm_window_neg (lo hi : ℕ) (β : ℝ) : ‖window lo hi (-β)‖ = ‖window lo hi β‖ := by
  have hp : phase (-β) = (starRingEnd ℂ) (phase β) := by
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hw : window lo hi (-β) = (starRingEnd ℂ) (window lo hi β) := by
    unfold window
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [hp, map_pow]
  rw [hw, Complex.norm_conj]

theorem tail_integral (lo hi : ℕ) {ω b₁ b₂ : ℝ} (hω : 0 < ω) (hω2 : ω ≤ 1/2)
    (hb₁ : -(1/2) ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ 1/2) :
    (∫ β in b₁..b₂, (if ω < |β| then ‖window lo hi β‖^2 else 0)) ≤ 1/(2*ω) := by
  set G : ℝ → ℝ := fun β => if ω < |β| then ‖window lo hi β‖^2 else 0 with hG
  have hC : Continuous (fun β => ‖window lo hi β‖^2) := by
    have hc : Continuous (window lo hi) := by unfold window phase; fun_prop
    exact (hc.norm.pow 2)
  have hS : MeasurableSet {β : ℝ | ω < |β|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hGi : G = Set.indicator {β : ℝ | ω < |β|} (fun β => ‖window lo hi β‖^2) := by
    funext β
    simp only [hG, Set.indicator, Set.mem_setOf_eq]
  have hint : ∀ a b : ℝ, IntervalIntegrable G volume a b := by
    intro a b
    rw [hGi]
    exact ⟨(hC.intervalIntegrable a b).1.indicator hS, (hC.intervalIntegrable a b).2.indicator hS⟩
  have hG0 : ∀ β, 0 ≤ G β := by
    intro β
    simp only [hG]
    split_ifs
    · positivity
    · exact le_rfl
  have hGle : ∀ β, G β ≤ ‖window lo hi β‖^2 := by
    intro β
    simp only [hG]
    split_ifs
    · exact le_rfl
    · positivity
  have h1 : (∫ β in b₁..b₂, G β) ≤ ∫ β in (-(1/2:ℝ))..(1/2), G β :=
    intervalIntegral.integral_mono_interval hb₁ hb hb₂ (Filter.Eventually.of_forall hG0) (hint _ _)
  have h2 : (∫ β in (-(1/2:ℝ))..(1/2), G β) =
      (∫ β in (-(1/2:ℝ))..0, G β) + ∫ β in (0:ℝ)..(1/2), G β :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hpos : (∫ β in (0:ℝ)..(1/2), G β) ≤ 1/(4*ω) := by
    have h3 : (∫ β in (0:ℝ)..(1/2), G β) = (∫ β in (0:ℝ)..ω, G β) + ∫ β in ω..(1/2), G β :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    have h4 : (∫ β in (0:ℝ)..ω, G β) = 0 := by
      have hz : ∀ β ∈ Set.uIcc (0:ℝ) ω, G β = (fun _ => (0:ℝ)) β := by
        intro β hβ
        rw [Set.uIcc_of_le hω.le] at hβ
        simp only [hG]
        rw [if_neg]
        rw [abs_of_nonneg hβ.1]; exact not_lt.mpr hβ.2
      rw [intervalIntegral.integral_congr hz]
      simp
    have h5 : (∫ β in ω..(1/2), G β) ≤ ∫ β in ω..(1/2), ‖window lo hi β‖^2 :=
      intervalIntegral.integral_mono_on hω2 (hint _ _) (hC.intervalIntegrable _ _)
        (fun β _ => hGle β)
    have h6 := BalancedGoldbach.MajorKernel.positive_tail_square lo hi hω hω2
    linarith
  have hneg : (∫ β in (-(1/2:ℝ))..0, G β) ≤ 1/(4*ω) := by
    have h3 : (∫ β in (-(1/2:ℝ))..0, G β) = ∫ β in (0:ℝ)..(1/2), G (-β) := by
      rw [intervalIntegral.integral_comp_neg (fun β => G β)]
      simp
    have h4 : ∀ β, G (-β) = G β := by
      intro β
      simp only [hG, abs_neg, norm_window_neg]
    rw [h3]
    simp only [h4]
    exact hpos
  have e : 1/(2*ω) = 1/(4*ω) + 1/(4*ω) := by field_simp; ring
  linarith

theorem kernel_parseval (x H : ℕ) : (∫ β in (-(1/2:ℝ))..(1/2), ‖kernel x H β‖^2) = H := by
  have h := ShortAPAdditive.parseval (Ioc x (x+H)) (fun _ => (1:ℂ)) (-(1/2:ℝ))
  have e : ∀ β : ℝ, kernel x H β = ∑ k ∈ Ioc x (x+H), (1:ℂ) * ShortAPAdditive.Ex ((k:ℝ)*β) := by
    intro β
    rw [BalancedShortMajor.kernel_eq_sum]
    apply sum_congr rfl
    intro k _
    rw [one_mul]
    exact (BalancedShortMajor.phase_nat k β).symm
  simp only [e]
  have e2 : (-(1/2:ℝ)+1) = 1/2 := by norm_num
  rw [e2] at h
  rw [h]
  simp

theorem amp_sq_le (q : ℕ) (hq : 0 < q) : ‖arithmeticAmplitude q‖^2 ≤ 4/(q:ℝ) := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : ‖arithmeticAmplitude q‖ ≤ 1/(q.totient:ℝ) := by
    unfold arithmeticAmplitude
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (GoldbachDensity.norm_moebius_le q) hφ.le
  have h2 := ThinRamanujan.sqrt_le_twice_totient q
  have h3 : (q:ℝ) ≤ 4*(q.totient:ℝ)^2 := by
    have h5 := Real.sq_sqrt hq0.le
    nlinarith [Real.sqrt_nonneg (q:ℝ)]
  have h4 : ‖arithmeticAmplitude q‖^2 ≤ (1/(q.totient:ℝ))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h4.trans ?_
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hq0]
  linarith

theorem indicator_shift_integrable (W : Set ℝ) (hW : MeasurableSet W) (F : ℝ → ℝ)
    (hF : Continuous F) (c a b : ℝ) :
    IntervalIntegrable (fun s => W.indicator F (c + s)) volume a b := by
  have hm : Measurable (fun s : ℝ => c + s) := (continuous_const.add continuous_id).measurable
  have hpre : MeasurableSet ((fun s : ℝ => c + s) ⁻¹' W) := hW.preimage hm
  have e : (fun s => W.indicator F (c + s)) =
      ((fun s : ℝ => c + s) ⁻¹' W).indicator (fun s => F (c + s)) := by
    funext s
    by_cases h : c + s ∈ W
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show s ∈ (fun s : ℝ => c + s) ⁻¹' W from h)]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show s ∉ (fun s : ℝ => c + s) ⁻¹' W from h)]
  rw [e]
  have hc : Continuous (fun s => F (c + s)) := hF.comp (continuous_const.add continuous_id)
  exact ⟨(hc.intervalIntegrable a b).1.indicator hpre, (hc.intervalIntegrable a b).2.indicator hpre⟩

/-- A short arc around a/q+η: the minor part of the prime sum is controlled by the difference to
the model and by the tail of the model. -/
theorem cell_model_bound (x H Q : ℕ) (hH : 0 < H) (hQ : 0 < Q) (hsmall : 2*(Q:ℝ)*Q < H)
    (q a : ℕ) (hq : 0 < q) (η δ : ℝ) (hδ : 0 ≤ δ) (hrange : |η| + δ ≤ 1/2) :
    (∫ t in ((a:ℝ)/q + η - δ)..((a:ℝ)/q + η + δ),
        (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) t) ≤
      2*(∫ s in (-δ)..δ, ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖^2) +
        8*(H:ℝ)/Q := by
  have hWm : MeasurableSet (majorSet H Q)ᶜ := (BalancedShortMajor.majorSet_measurable H Q).compl
  set c := (a:ℝ)/q + η with hc
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hPE : Continuous (fun u => primeExp x H u) := by unfold primeExp phase; fun_prop
  have hwin : Continuous (window (x+1) (x+H)) := by unfold window phase; fun_prop
  have hker : Continuous (fun β => kernel x H β) := hwin
  have hprof : Continuous (fun β => profile x H q β) := by
    unfold profile; exact continuous_const.mul hker
  have hF : Continuous (fun u => ‖primeExp x H u‖^2) := hPE.norm.pow 2
  set Dn : ℝ → ℝ := fun s => ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖^2
    with hDn
  have hDc : Continuous Dn := by
    have h1 : Continuous (fun s : ℝ => primeExp x H ((η + s) + (a:ℝ)/q)) :=
      hPE.comp ((continuous_const.add continuous_id).add continuous_const)
    have h2 : Continuous (fun s : ℝ => profile x H q (η + s)) :=
      hprof.comp (continuous_const.add continuous_id)
    exact ((h1.sub h2).norm.pow 2)
  set ω := (Q:ℝ)/((q:ℝ)*H) with hω
  have hG : Continuous (fun β => ‖window (x+1) (x+H) β‖^2) := hwin.norm.pow 2
  set M : ℝ → ℝ := fun β => if q ≤ Q then (if ω < |β| then ‖window (x+1) (x+H) β‖^2 else 0)
    else ‖window (x+1) (x+H) β‖^2 with hM
  have hM0 : ∀ β, 0 ≤ M β := by
    intro β
    simp only [hM]
    split_ifs
    · positivity
    · exact le_rfl
    · positivity
  have hMshift : IntervalIntegrable (fun s => M (η + s)) volume (-δ) δ := by
    by_cases h1 : q ≤ Q
    · have hS : MeasurableSet {β : ℝ | ω < |β|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hMi : M = Set.indicator {β : ℝ | ω < |β|} (fun β => ‖window (x+1) (x+H) β‖^2) := by
        funext β
        simp only [hM, h1, if_true, Set.indicator, Set.mem_setOf_eq]
      rw [hMi]
      exact indicator_shift_integrable _ hS _ hG η _ _
    · have hMi : M = fun β => ‖window (x+1) (x+H) β‖^2 := by
        funext β
        simp only [hM, h1, if_false]
      rw [hMi]
      exact (hG.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hsub : (∫ t in (c - δ)..(c + δ), (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) t) =
      ∫ s in (-δ)..δ, (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) (c + s) := by
    rw [intervalIntegral.integral_comp_add_left
      (fun t => (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) t) c, ← sub_eq_add_neg]
  have hpt : ∀ s : ℝ, (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) (c + s) ≤
      2*Dn s + 2*(‖arithmeticAmplitude q‖^2 * M (η + s)) := by
    intro s
    have hDn0 : 0 ≤ Dn s := by simp only [hDn]; positivity
    have hAM : 0 ≤ ‖arithmeticAmplitude q‖^2 * M (η + s) := mul_nonneg (sq_nonneg _) (hM0 _)
    by_cases ht : c + s ∈ majorSet H Q
    · rw [Set.indicator_of_notMem (show c + s ∉ (majorSet H Q)ᶜ from fun h => h ht)]
      linarith
    · rw [Set.indicator_of_mem (show c + s ∈ (majorSet H Q)ᶜ from ht)]
      have hcs : c + s = (η + s) + (a:ℝ)/q := by rw [hc]; ring
      have hn : ‖primeExp x H (c + s)‖ ≤
          ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖ + ‖profile x H q (η + s)‖ := by
        rw [hcs]
        have e : primeExp x H ((η + s) + (a:ℝ)/q) =
            (primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)) + profile x H q (η + s) := by
          ring
        calc ‖primeExp x H ((η + s) + (a:ℝ)/q)‖
            = ‖(primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)) +
                profile x H q (η + s)‖ := by rw [← e]
          _ ≤ _ := norm_add_le _ _
      have hprofn : ‖profile x H q (η + s)‖^2 ≤ ‖arithmeticAmplitude q‖^2 * M (η + s) := by
        unfold profile kernel
        rw [norm_mul, mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simp only [hM]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply ht
          apply BalancedShortMajor.onMajor_subset hH hQ hsmall
          refine ⟨(a:ℤ), q, hq, by exact_mod_cast h1, ?_⟩
          have e : (q:ℝ)*(c+s) - ((a:ℤ):ℝ) = (q:ℝ)*(η+s) := by
            rw [hc]; push_cast; field_simp; ring
          rw [e, abs_mul, abs_of_pos hqr]
          have h3 : |η + s| ≤ ω := not_lt.mp h2
          calc (q:ℝ) * |η+s| ≤ (q:ℝ)*ω := mul_le_mul_of_nonneg_left h3 hqr.le
            _ = (Q:ℝ)/H := by rw [hω]; field_simp
        · exact le_rfl
      have h5 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      simp only [hDn]
      nlinarith [sq_nonneg (‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖ -
        ‖profile x H q (η + s)‖)]
  have hMbound : ‖arithmeticAmplitude q‖^2 * (∫ β in (η - δ)..(η + δ), M β) ≤ 4*(H:ℝ)/Q := by
    have hamp := amp_sq_le q hq
    have habs := abs_le.mp (show |η| ≤ 1/2 - δ by linarith)
    by_cases h1 : q ≤ Q
    · have hω0 : 0 < ω := by rw [hω]; positivity
      have hω2 : ω ≤ 1/2 := by
        rw [hω, div_le_iff₀ (by positivity)]
        have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
        have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
        nlinarith
      have ht := tail_integral (x+1) (x+H) hω0 hω2 (show -(1/2) ≤ η - δ by linarith [habs.1])
        (show η - δ ≤ η + δ by linarith) (show η + δ ≤ 1/2 by linarith [habs.2])
      have hMe : (∫ β in (η - δ)..(η + δ), M β) = ∫ β in (η - δ)..(η + δ),
          (if ω < |β| then ‖window (x+1) (x+H) β‖^2 else 0) := by
        apply intervalIntegral.integral_congr
        intro β _
        simp only [hM, h1, if_true]
      rw [hMe]
      have h0 : 0 ≤ ∫ β in (η - δ)..(η + δ),
          (if ω < |β| then ‖window (x+1) (x+H) β‖^2 else 0) := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro β _
        split_ifs
        · positivity
        · exact le_rfl
      calc _ ≤ (4/(q:ℝ)) * (1/(2*ω)) := mul_le_mul hamp ht h0 (by positivity)
        _ = 2*(H:ℝ)/Q := by rw [hω]; field_simp; ring
        _ ≤ 4*(H:ℝ)/Q := by
            apply div_le_div_of_nonneg_right _ hQr.le
            linarith
    · have hMe : (∫ β in (η - δ)..(η + δ), M β) = ∫ β in (η - δ)..(η + δ), ‖kernel x H β‖^2 := by
        apply intervalIntegral.integral_congr
        intro β _
        simp only [hM, h1, if_false, kernel]
      rw [hMe]
      have hkc : Continuous (fun β => ‖kernel x H β‖^2) := hker.norm.pow 2
      have hmono : (∫ β in (η - δ)..(η + δ), ‖kernel x H β‖^2) ≤
          ∫ β in (-(1/2:ℝ))..(1/2), ‖kernel x H β‖^2 :=
        intervalIntegral.integral_mono_interval (by linarith [habs.1]) (by linarith)
          (by linarith [habs.2]) (Filter.Eventually.of_forall fun β => sq_nonneg _)
          (hkc.intervalIntegrable _ _)
      rw [kernel_parseval] at hmono
      have h0 : 0 ≤ ∫ β in (η - δ)..(η + δ), ‖kernel x H β‖^2 :=
        intervalIntegral.integral_nonneg (by linarith) (fun β _ => sq_nonneg _)
      have hqQ : (Q:ℝ) < q := by exact_mod_cast (not_le.mp h1)
      calc _ ≤ (4/(q:ℝ)) * (H:ℝ) := mul_le_mul hamp hmono h0 (by positivity)
        _ ≤ 4*(H:ℝ)/Q := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hqr hQr]
            nlinarith
  rw [hsub]
  have hint1 := indicator_shift_integrable _ hWm _ hF c (-δ) δ
  have hint2 : IntervalIntegrable (fun s => 2*Dn s + 2*(‖arithmeticAmplitude q‖^2 * M (η + s)))
      volume (-δ) δ :=
    ((hDc.intervalIntegrable _ _).const_mul 2).add ((hMshift.const_mul _).const_mul 2)
  have hmono := intervalIntegral.integral_mono_on (by linarith : -δ ≤ δ) hint1 hint2
    (fun s _ => hpt s)
  have hsplit : (∫ s in (-δ)..δ, (2*Dn s + 2*(‖arithmeticAmplitude q‖^2 * M (η + s)))) =
      2*(∫ s in (-δ)..δ, Dn s) + 2*(‖arithmeticAmplitude q‖^2 * ∫ β in (η - δ)..(η + δ), M β) := by
    rw [intervalIntegral.integral_add ((hDc.intervalIntegrable _ _).const_mul 2)
      ((hMshift.const_mul _).const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun β => M β) η, ← sub_eq_add_neg]
  rw [hsplit] at hmono
  have e8 : 8*(H:ℝ)/Q = 2*(4*(H:ℝ)/Q) := by ring
  rw [e8]
  linarith

/-- The arithmetic behind the cell bound, with the powers of N kept abstract. -/
theorem num_final {Nr s P τ R hr qr gr xr Hr ηa Vb lg ID p : ℝ}
    (hs : 0 < s) (hss : s*s = Nr) (hP : 1 ≤ P) (hτ : 0 < τ) (hR : 1 ≤ R)
    (hh0 : 0 < hr) (hq1 : 1 ≤ qr) (hg0 : 0 < gr) (hg1 : gr ≤ 2*s/3) (hg2 : s ≤ 7*gr)
    (hx : 3*Nr/8 ≤ xr) (hH1 : Hr + 1 ≤ 9*hr) (hH0 : 0 ≤ Hr)
    (hη0 : 0 ≤ ηa) (hηq : ηa*qr ≤ τ)
    (hVb : Vb ≤ qr*gr*Nr*P) (hlg : lg ≤ P)
    (h32 : 32*hr*τ ≤ s*R) (hp0 : 0 < p) (hp2 : p^2 ≤ 10)
    (hB : gr^2/4*ID ≤ (2 + 2*((2*p*ηa*((Hr+1)/xr))*gr)^2)*(2*Vb) +
      (Hr+1)*((4 + 4*((2*p*ηa*((Hr+1)/xr))*gr)^2)*(gr*(2*p*ηa))^2) + 2*gr*(gr^2*lg)) :
    2*ID ≤ 224*s*P*qr + 71680*(P*τ*R)*hr + 126720*hr*(R*R*τ*τ) + 11*s*P := by
  have hN : 0 < Nr := by rw [← hss]; positivity
  have hx0 : 0 < xr := by linarith
  have hfr0 : 0 ≤ (Hr+1)/xr := div_nonneg (by linarith) hx0.le
  set dg := (2*p*ηa*((Hr+1)/xr))*gr with hdg
  have hdg0 : 0 ≤ dg := by
    rw [hdg]
    exact mul_nonneg (mul_nonneg (by positivity) hfr0) hg0.le
  set E := 32*p*τ*hr/s with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hfrac : (Hr+1)/xr ≤ 24*hr/Nr := by
    rw [div_le_div_iff₀ hx0 hN]
    have h1 := mul_le_mul_of_nonneg_right hH1 hN.le
    have h2 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 24*hr)
    linarith
  have hdgq : dg*qr ≤ E := by
    have h1 : dg*qr = 2*p*(ηa*qr)*((Hr+1)/xr)*gr := by rw [hdg]; ring
    rw [h1]
    have h2 : 2*p*(ηa*qr)*((Hr+1)/xr)*gr ≤ 2*p*τ*(24*hr/Nr)*(2*s/3) := by
      apply mul_le_mul _ hg1 hg0.le (by positivity)
      apply mul_le_mul _ hfrac hfr0 (by positivity)
      exact mul_le_mul_of_nonneg_left hηq (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hE, ← hss]
    field_simp
    ring
  have hEp : E ≤ p*R := by
    rw [hE, div_le_iff₀ hs]
    have h1 := mul_le_mul_of_nonneg_left h32 hp0.le
    linarith
  have hdgE : dg ≤ E := by
    have h0 := mul_nonneg hdg0 (sub_nonneg.mpr hq1)
    linarith
  have hdg2 : dg^2 ≤ E^2 := pow_le_pow_left₀ hdg0 hdgE 2
  have hdg2q : dg^2*qr ≤ E^2 := by
    have h1 : dg^2*qr ≤ (dg*qr)^2 := by
      have h0 := mul_nonneg (mul_nonneg (sq_nonneg dg) (by linarith : (0:ℝ) ≤ qr))
        (sub_nonneg.mpr hq1)
      linarith
    have h2 : (dg*qr)^2 ≤ E^2 := pow_le_pow_left₀ (by positivity) hdgq 2
    linarith
  have hA1 : (2 + 2*dg^2)*(2*Vb) ≤ 4*gr*Nr*P*(qr + E^2) := by
    have h1 : (2 + 2*dg^2)*(2*Vb) ≤ (2 + 2*dg^2)*(2*(qr*gr*Nr*P)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 + 2*dg^2)*(2*(qr*gr*Nr*P)) = 4*gr*Nr*P*(qr + dg^2*qr) := by ring
    have h3 : 4*gr*Nr*P*(qr + dg^2*qr) ≤ 4*gr*Nr*P*(qr + E^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hηaτ : ηa ≤ τ := by
    have h0 := mul_nonneg hη0 (sub_nonneg.mpr hq1)
    linarith
  have hA2 : (Hr+1)*((4 + 4*dg^2)*(gr*(2*p*ηa))^2) ≤ 9*hr*((4 + 4*E^2)*(gr^2*(40*τ^2))) := by
    apply mul_le_mul hH1 _ (by positivity) (by positivity)
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    have h1 : (gr*(2*p*ηa))^2 = gr^2*(4*p^2*ηa^2) := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 : ηa^2 ≤ τ^2 := pow_le_pow_left₀ hη0 hηaτ 2
    have h3 : p^2*ηa^2 ≤ 10*τ^2 := mul_le_mul hp2 h2 (sq_nonneg ηa) (by norm_num)
    linarith
  have hB2 : gr^2/4*ID ≤ 4*gr*Nr*P*(qr + E^2) + 9*hr*((4 + 4*E^2)*(gr^2*(40*τ^2))) +
      2*gr*(gr^2*P) := by
    have h3 : 2*gr*(gr^2*lg) ≤ 2*gr*(gr^2*P) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlg (by positivity)
    linarith
  have hID2 : 2*ID ≤ 32*Nr*P*(qr + E^2)/gr + 11520*hr*(1 + E^2)*τ^2 + 16*gr*P := by
    have hg2pos : 0 < gr^2/4 := by positivity
    have h5 : gr^2/4*(2*ID) ≤
        gr^2/4*(32*Nr*P*(qr + E^2)/gr + 11520*hr*(1 + E^2)*τ^2 + 16*gr*P) := by
      have e : gr^2/4*(32*Nr*P*(qr + E^2)/gr + 11520*hr*(1 + E^2)*τ^2 + 16*gr*P) =
          2*(4*gr*Nr*P*(qr + E^2) + 9*hr*((4 + 4*E^2)*(gr^2*(40*τ^2))) + 2*gr*(gr^2*P)) := by
        field_simp
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left h5 hg2pos
  have hNg : 32*Nr*P*(qr + E^2)/gr ≤ 224*s*P*(qr + E^2) := by
    rw [div_le_iff₀ hg0]
    have h1 : Nr ≤ 7*s*gr := by
      rw [← hss]
      have h0 := mul_le_mul_of_nonneg_left hg2 hs.le
      linarith
    have h2 : 0 ≤ P*(qr + E^2) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    linarith
  have hE2a : E^2 ≤ 320*τ*hr*R/s := by
    have h1 : E^2 ≤ E*(p*R) := by
      have h0 := mul_le_mul_of_nonneg_left hEp hE0
      linarith
    have h2 : E*(p*R) = 32*p^2*τ*hr*R/s := by rw [hE]; field_simp
    have h3 : 32*p^2*τ*hr*R/s ≤ 320*τ*hr*R/s := by
      apply div_le_div_of_nonneg_right _ hs.le
      have h0 := mul_le_mul_of_nonneg_right hp2 (by positivity : 0 ≤ τ*hr*R)
      linarith
    linarith
  have hE2b : E^2 ≤ 10*R^2 := by
    have h1 : E^2 ≤ (p*R)^2 := pow_le_pow_left₀ hE0 hEp 2
    have h0 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg R)
    linarith
  have hT2 : 224*s*P*E^2 ≤ 71680*(P*τ*R)*hr := by
    have h1 : 224*s*P*E^2 ≤ 224*s*P*(320*τ*hr*R/s) :=
      mul_le_mul_of_nonneg_left hE2a (by positivity)
    have h2 : 224*s*P*(320*τ*hr*R/s) = 71680*(P*τ*R)*hr := by field_simp; ring
    linarith
  have hT3 : 11520*hr*(1 + E^2)*τ^2 ≤ 126720*hr*(R*R*τ*τ) := by
    have h1 : 1 + E^2 ≤ 11*R^2 := by
      have h0 : 1 ≤ R^2 := one_le_pow₀ hR
      linarith
    have h2 : 11520*hr*(1 + E^2)*τ^2 ≤ 11520*hr*(11*R^2)*τ^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg τ)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hT4 : 16*gr*P ≤ 11*s*P := by
    have h0 := mul_le_mul_of_nonneg_right hg1 (by linarith : (0:ℝ) ≤ P)
    have h1 : 0 ≤ s*P := by positivity
    linarith
  have e1 : 224*s*P*(qr + E^2) = 224*s*P*qr + 224*s*P*E^2 := by ring
  linarith

end Cell

set_option maxHeartbeats 4000000 in
/-- Interface 1: cell bound for the prime sum over the fixed interval, near and far regime at once. -/
theorem cell_bound (hGRH : Goldbach.GRH) : ∀ᶠ N : ℕ in atTop, ∀ x h K Q : ℕ,
    K^2 ≤ 4*N → N ≤ 4*K^2 → 3*N ≤ 8*x → 8*(x+8*h) ≤ 5*N →
    (N:ℝ)^(7/10:ℝ) ≤ h → 32*(h:ℝ) ≤ (N:ℝ)^(3/4:ℝ) →
    (N:ℝ)^(1/40:ℝ) ≤ Q → (Q:ℝ) ≤ (N:ℝ)^(1/32:ℝ) →
    ∀ j < K, (∫ t in ((j:ℝ)/K)..(((j:ℝ)+1)/K),
      (BalancedShortMajor.majorSet (8*h) Q)ᶜ.indicator
        (fun u => ‖BalancedShortMajor.primeExp x (8*h) u‖^2) t) ≤ (h:ℝ)*(N:ℝ)^(-(1/50:ℝ)) := by
  obtain ⟨C, hC, hA⟩ := Cell.cellA hGRH
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (10^6:ℕ),
    hn.eventually (ThinBoundary.eventual_log_power 4 (1/100) (36*C+9944) (by norm_num)),
    BalancedGoldbach.const_mul_rpow_eventual (3/20) (1/2) 7 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (1/2) 1 32 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (66/100) (68/100) 1120 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (-(4/100)) (-(1/50)) 358400 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (-(1/10)) (-(1/50)) 633600 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (51/100) (68/100) 55 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (-(1/40)) (-(1/50)) 320 (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).comp hn).eventually_ge_atTop 4]
    with N hN hlogP h7 h32s f1 f2 f3 f4 f5 hQ4
  intro x h K Q hK1 hK2 hx1 hx2 hh_ge hh_le hQ_ge hQ_le j hj
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN6 : (10^6:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.rpow_one] at h32s
  change (4:ℝ) ≤ (N:ℝ)^(3/20:ℝ) at hQ4
  set s : ℝ := (N:ℝ)^(1/2:ℝ) with hs
  set P : ℝ := (N:ℝ)^(1/100:ℝ) with hP
  set τ : ℝ := (N:ℝ)^(-(3/20:ℝ)) with hτ
  set R : ℝ := (N:ℝ)^(1/10:ℝ) with hR
  have hspos : 0 < s := Real.rpow_pos_of_pos hNpos _
  have hss : s*s = N := by rw [hs, ← Real.rpow_add hNpos]; norm_num
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 (by norm_num)
  have hτpos : 0 < τ := Real.rpow_pos_of_pos hNpos _
  have hR1 : 1 ≤ R := Real.one_le_rpow hN1 (by norm_num)
  have hs1000 : 1000 ≤ s := by nlinarith [hss, hspos]
  have i7 : τ * (N:ℝ)^(3/20:ℝ) = 1 := by rw [hτ, ← Real.rpow_add hNpos]; norm_num
  have hτ4 : τ ≤ 1/4 := by nlinarith [i7, hQ4, hτpos]
  -- the block length and the Gallagher window
  have hKs : (K:ℝ) ≤ 2*s := by
    have hK' : (K:ℝ)^2 ≤ 4*(N:ℝ) := by exact_mod_cast hK1
    have h2 : (K:ℝ)^2 ≤ (2*s)^2 := by nlinarith [hss]
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg K) (by positivity) two_ne_zero).mp h2
  have hsK : s ≤ 2*(K:ℝ) := by
    have hK' : (N:ℝ) ≤ 4*(K:ℝ)^2 := by exact_mod_cast hK2
    have h2 : s^2 ≤ (2*(K:ℝ))^2 := by nlinarith [hss]
    exact (pow_le_pow_iff_left₀ hspos.le (by positivity) two_ne_zero).mp h2
  have hK16 : 16*K ≤ N := by
    have h1 : 16*(K:ℝ) ≤ N := by linarith
    exact_mod_cast h1
  have hK500 : 500 ≤ K := by
    have h1 : (500:ℝ) ≤ K := by linarith
    exact_mod_cast h1
  have hKpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = K/3 := ⟨_, rfl⟩
  have hg3 : 3*g ≤ K := by omega
  have hg3' : K ≤ 3*g + 2 := by omega
  have hg1 : 1 ≤ g := by omega
  have hgr0 : (0:ℝ) < g := by exact_mod_cast hg1
  have hg4 : (4:ℝ) ≤ g := by exact_mod_cast (by omega : 4 ≤ g)
  have hgr1 : (g:ℝ) ≤ 2*s/3 := by
    have h1 : (3:ℝ)*(g:ℝ) ≤ K := by exact_mod_cast hg3
    linarith
  have hgr2 : s ≤ 7*(g:ℝ) := by
    have h1 : (K:ℝ) ≤ 3*(g:ℝ) + 2 := by exact_mod_cast hg3'
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = N/3 := ⟨_, rfl⟩
  have hX3 : 3*X ≤ N := by omega
  have hX3' : N ≤ 3*X + 2 := by omega
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0:ℝ) < X := by exact_mod_cast hX1
  have hXr1 : (X:ℝ) ≤ N := by
    have h1 : (3:ℝ)*(X:ℝ) ≤ N := by exact_mod_cast hX3
    linarith
  have hXr2 : (N:ℝ)/4 ≤ X := by
    have h1 : (N:ℝ) ≤ 3*(X:ℝ) + 2 := by exact_mod_cast hX3'
    linarith
  -- Dirichlet approximation of the cell centre
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : ℕ, Q₀ = ⌊(N:ℝ)^(3/20:ℝ)⌋₊ := ⟨_, rfl⟩
  have hQ₀le : (Q₀:ℝ) ≤ (N:ℝ)^(3/20:ℝ) := by rw [hQ₀]; exact Nat.floor_le (by positivity)
  have hQ₀gt : (N:ℝ)^(3/20:ℝ) < (Q₀:ℝ) + 1 := by rw [hQ₀]; exact Nat.lt_floor_add_one _
  have hQ₀3 : 3 ≤ Q₀ := by
    have h1 : (2:ℝ) < Q₀ := by linarith
    have h2 : 2 < Q₀ := by exact_mod_cast h1
    omega
  set c : ℝ := ((j:ℝ) + 1/2)/K with hc
  obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le c (n := Q₀) (by omega)
  have hden : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrcast : (r:ℝ) = (r.num:ℝ)/(r.den:ℝ) := by rw [Rat.cast_def]
  have hcpos : 0 < c := by rw [hc]; positivity
  have hQ₀pos : (0:ℝ) < Q₀ := by exact_mod_cast (by omega : 0 < Q₀)
  have hnum : 0 ≤ r.num := by
    by_contra hneg
    push Not at hneg
    have h1 : (r.num:ℝ) ≤ -1 := by exact_mod_cast (by omega : r.num ≤ -1)
    have h2 : (r:ℝ) ≤ -1/(r.den:ℝ) := by
      rw [hrcast]; exact div_le_div_of_nonneg_right h1 hden.le
    have h3 : 1/(((Q₀:ℝ)+1)*(r.den:ℝ)) < 1/(r.den:ℝ) := by
      apply one_div_lt_one_div_of_lt hden
      nlinarith
    have h4 := (le_abs_self (c - r)).trans hr1
    have h5 : -1/(r.den:ℝ) = -(1/(r.den:ℝ)) := by ring
    linarith
  set q : ℕ := r.den with hq
  set a : ℕ := r.num.toNat with ha
  have hqpos : 0 < q := r.den_pos
  have hacast : (a:ℝ) = (r.num:ℝ) := by
    have h1 : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum
    exact_mod_cast h1
  have hcop : a.Coprime q := by
    have h1 := r.reduced
    have h2 : r.num.natAbs = r.num.toNat := by omega
    rw [h2] at h1
    exact h1
  have hrq : (r:ℝ) = (a:ℝ)/(q:ℝ) := by rw [hrcast, hacast]
  set η : ℝ := c - (a:ℝ)/q with hη
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hqpos
  have hqpos' : (0:ℝ) < q := by linarith
  have hηabs : |η| ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)) := by rw [hη, ← hrq]; exact hr1
  have hqQ₀ : (q:ℝ) ≤ Q₀ := by exact_mod_cast hr2
  have hηq : |η| * q ≤ τ := by
    have h1 : |η| * q ≤ 1/((Q₀:ℝ)+1) := by
      calc |η| * q ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)) * q := mul_le_mul_of_nonneg_right hηabs hqpos'.le
        _ = 1/((Q₀:ℝ)+1) := by field_simp
    have h2 : 1/((Q₀:ℝ)+1) ≤ τ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [i7, hτpos, hQ₀gt]
    linarith
  have hητ : |η| ≤ τ := by
    have h0 := mul_nonneg (abs_nonneg η) (sub_nonneg.mpr hq1)
    linarith
  haveI : NeZero q := ⟨hqpos.ne'⟩
  have hq' : (q:ℝ) ≤ (N:ℝ)^(3/20:ℝ) := hqQ₀.trans hQ₀le
  have hqX : q ≤ X := by
    have h1 : 32*(q:ℝ) ≤ N := by linarith
    have h2 : 32*q ≤ N := by exact_mod_cast h1
    omega
  have hqg : (q:ℝ) ≤ g := by linarith
  have hg3X : 3*g ≤ X := by omega
  have hg16 : g^2 ≤ 16*X := by
    have h9 : (3*g)^2 ≤ K^2 := Nat.pow_le_pow_left hg3 2
    have h9' : 9*g^2 ≤ K^2 := by
      calc 9*g^2 = (3*g)^2 := by ring
        _ ≤ K^2 := h9
    linarith
  have hXgx : X + g ≤ x := by omega
  have hxH2X : x + 8*h < 2*X := by omega
  have hxN : (x:ℝ) ≤ N := by exact_mod_cast (by omega : x ≤ N)
  have hTX : 2*Real.pi*|η| * (x:ℝ) ≤ (X:ℝ)^2 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have h1 : 2*Real.pi*|η| * (x:ℝ) ≤ 2*4*(1/4)*(N:ℝ) := by
      apply mul_le_mul _ hxN (Nat.cast_nonneg _) (by norm_num)
      apply mul_le_mul _ (hητ.trans hτ4) (abs_nonneg _) (by norm_num)
      linarith [Real.pi_pos]
    have h2 : 2*4*(1/4)*(N:ℝ) ≤ (X:ℝ)^2 := by nlinarith [hXr2, hN6]
    linarith
  set δ : ℝ := 1/(2*(K:ℝ)) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have h6 : 6*(g:ℝ)*δ ≤ 1 := by
    rw [hδ]
    have h1 : (3:ℝ)*(g:ℝ) ≤ K := by exact_mod_cast hg3
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hδ4 : δ ≤ 1/4 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (500:ℝ) ≤ K := by exact_mod_cast hK500
    linarith
  have hrange : |η| + δ ≤ 1/2 := by linarith [hητ.trans hτ4]
  have hhpos : (0:ℝ) < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hh_ge
  have hh1 : (1:ℝ) ≤ h := (Real.one_le_rpow hN1 (by norm_num)).trans hh_ge
  have hH : 0 < 8*h := by
    have h0 : 0 < h := by exact_mod_cast hhpos
    omega
  have hQ1 : (1:ℝ) ≤ Q := (Real.one_le_rpow hN1 (by norm_num)).trans hQ_ge
  have hQpos : 0 < Q := by exact_mod_cast (lt_of_lt_of_le one_pos hQ1)
  have hQpos' : (0:ℝ) < Q := by linarith
  have hsmall : 2*(Q:ℝ)*Q < ((8*h:ℕ):ℝ) := by
    have h1 : (Q:ℝ)*Q ≤ (N:ℝ)^(1/32:ℝ)*(N:ℝ)^(1/32:ℝ) :=
      mul_le_mul hQ_le hQ_le (by positivity) (by positivity)
    have h2 : (N:ℝ)^(1/32:ℝ)*(N:ℝ)^(1/32:ℝ) ≤ (N:ℝ)^(7/10:ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    push_cast
    linarith
  have hmodel := Cell.cell_model_bound x (8*h) Q hH hQpos hsmall q a hqpos η δ hδ0 hrange
  have hAq := hA q a X x (8*h) g η δ hcop (by omega) hqX hg1 hg3X hg16 hXgx hxH2X hTX hδ0 h6
  have e1 : (j:ℝ)/K = (a:ℝ)/q + η - δ := by rw [hη, hc, hδ]; field_simp; ring
  have e2 : ((j:ℝ)+1)/K = (a:ℝ)/q + η + δ := by rw [hη, hc, hδ]; field_simp; ring
  rw [e1, e2]
  refine hmodel.trans ?_
  set ID : ℝ := ∫ u in (-δ)..δ, ‖BalancedShortMajor.primeExp x (8*h) ((η + u) + (a:ℝ)/q) -
    BalancedShortMajor.profile x (8*h) q (η + u)‖^2 with hID
  -- logarithms
  set ℓ : ℝ := Real.log (N:ℝ) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hNpos]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hℓ24 : ℓ^2 ≤ ℓ^4 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hqN : (q:ℝ) ≤ N := by linarith
  have hXone : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hqX1 : (1:ℝ) ≤ (q:ℝ)*(X:ℝ) := by
    have h0 := mul_le_mul hq1 hXone (by norm_num) hqpos'.le
    linarith only [h0]
  have hL1a : 0 ≤ Real.log (24*(q:ℝ)*(X:ℝ)) := by
    apply Real.log_nonneg
    linarith only [hqX1]
  have hL1b : Real.log (24*(q:ℝ)*(X:ℝ)) ≤ 3*ℓ := by
    have h1 : 24*(q:ℝ)*(X:ℝ) ≤ (N:ℝ)^3 := by
      have h2 : (q:ℝ)*(X:ℝ) ≤ (N:ℝ)*(N:ℝ) := mul_le_mul hqN hXr1 hXpos.le hNpos.le
      have h4 : 24*((N:ℝ)*(N:ℝ)) ≤ (N:ℝ)*((N:ℝ)*(N:ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hN6]) (by positivity)
      calc 24*(q:ℝ)*(X:ℝ) = 24*((q:ℝ)*(X:ℝ)) := by ring
        _ ≤ 24*((N:ℝ)*(N:ℝ)) := by linarith only [h2]
        _ ≤ (N:ℝ)*((N:ℝ)*(N:ℝ)) := h4
        _ = (N:ℝ)^3 := by ring
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h3
    exact_mod_cast h3
  have hL2a : 0 ≤ Real.log (4*(X:ℝ)) := by
    apply Real.log_nonneg
    linarith only [hXone]
  have hL2b : Real.log (4*(X:ℝ)) ≤ 2*ℓ := by
    have h1 : 4*(X:ℝ) ≤ (N:ℝ)^2 := by
      have h0 := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ N by linarith only [hN6]) hNpos.le
      have h5 : (N:ℝ)^2 = (N:ℝ)*(N:ℝ) := by ring
      linarith only [h0, h5, hXr1]
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h3
    exact_mod_cast h3
  have hL3a : 0 ≤ Real.log (X:ℝ) := Real.log_natCast_nonneg _
  have hL3b : Real.log (X:ℝ) ≤ ℓ := Real.log_le_log hXpos hXr1
  have hL1sq : Real.log (24*(q:ℝ)*(X:ℝ))^2 ≤ 9*ℓ^4 := by
    have h1 := pow_le_pow_left₀ hL1a hL1b 2
    have h5 : (3*ℓ)^2 = 9*ℓ^2 := by ring
    linarith only [h1, h5, hℓ24]
  have hL2sq : (2*Real.log (4*(X:ℝ))+2)^2 ≤ 36*ℓ^4 := by
    have h0 : 2*Real.log (4*(X:ℝ))+2 ≤ 6*ℓ := by linarith only [hL2b, hℓ1]
    have h1 := pow_le_pow_left₀ (by linarith only [hL2a]) h0 2
    have h5 : (6*ℓ)^2 = 36*ℓ^2 := by ring
    linarith only [h1, h5, hℓ24]
  have hL3sq : (70*(Real.log X)^2)^2 ≤ 4900*ℓ^4 := by
    have h1 : (Real.log X)^2 ≤ ℓ^2 := pow_le_pow_left₀ hL3a hL3b 2
    have h2 : ((Real.log X)^2)^2 ≤ (ℓ^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h5 : (70*(Real.log X)^2)^2 = 4900*((Real.log X)^2)^2 := by ring
    have h6 : (ℓ^2)^2 = ℓ^4 := by ring
    linarith only [h2, h5, h6]
  have hlg : (Real.log (3*(X:ℝ))+1)^2 ≤ P := by
    have h1 : Real.log (3*(X:ℝ)) ≤ ℓ := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hX3
    have h2 : 0 ≤ Real.log (3*(X:ℝ)) := by
      apply Real.log_nonneg
      linarith only [hXone]
    have h3 := pow_le_pow_left₀ (by linarith only [h2])
      (show Real.log (3*(X:ℝ))+1 ≤ 2*ℓ by linarith only [h1, hℓ1]) 2
    have h4 : 0 ≤ C*ℓ^4 := by positivity
    have h5 : (2*ℓ)^2 = 4*ℓ^2 := by ring
    have h6 : 0 ≤ ℓ^4 := by positivity
    linarith only [h3, h4, h5, h6, hℓ24, hlogP]
  have hVb : 2*(q:ℝ)*(2*(C*(g:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
      2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2 ≤
      (q:ℝ)*(g:ℝ)*(N:ℝ)*P := by
    have hℓ4 : 0 ≤ ℓ^4 := by positivity
    have a1 : C*(g:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2 ≤ C*(g:ℝ)*(N:ℝ)*(9*ℓ^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hXr1 (by positivity)) hL1sq (sq_nonneg _)
        (by positivity)
    have a2 : (q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2 ≤ (q:ℝ)*(N:ℝ)*(36*ℓ^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hXr1 (by positivity)) hL2sq (sq_nonneg _)
        (by positivity)
    have a3 : (X:ℝ)*(70*(Real.log X)^2)^2 ≤ (N:ℝ)*(4900*ℓ^4) :=
      mul_le_mul hXr1 hL3sq (sq_nonneg _) hNpos.le
    have a4 : (q:ℝ)*((q:ℝ)*(N:ℝ)*(36*ℓ^4)) ≤ (q:ℝ)*((g:ℝ)*(N:ℝ)*(36*ℓ^4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqg hNpos.le) (by positivity)
    have a5 : (N:ℝ)*(4900*ℓ^4) ≤ (q:ℝ)*(g:ℝ)*((N:ℝ)*(4900*ℓ^4)) := by
      have h0 := mul_le_mul hq1 (show (1:ℝ) ≤ g by linarith only [hg4]) (by norm_num) hqpos'.le
      have h1 : (1:ℝ) ≤ (q:ℝ)*(g:ℝ) := by linarith only [h0]
      have h2 : 0 ≤ (N:ℝ)*(4900*ℓ^4) := by positivity
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      linarith only [h3]
    have a6 : (q:ℝ)*(g:ℝ)*(N:ℝ)*((36*C+9944)*ℓ^4) ≤ (q:ℝ)*(g:ℝ)*(N:ℝ)*P :=
      mul_le_mul_of_nonneg_left hlogP (by positivity)
    have b1 := mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 4*(q:ℝ) by positivity)
    have b2 := mul_le_mul_of_nonneg_left a2 (show (0:ℝ) ≤ 4*(q:ℝ) by positivity)
    linarith only [b1, b2, a3, a4, a5, a6]
  have hpi2 : Real.pi^2 ≤ 10 := by
    have h1 : Real.pi*Real.pi ≤ 3.15*3.15 :=
      mul_le_mul Real.pi_lt_d2.le Real.pi_lt_d2.le Real.pi_pos.le (by norm_num)
    have h2 : Real.pi^2 = Real.pi*Real.pi := by ring
    have h3 : (3.15:ℝ)*3.15 ≤ 10 := by norm_num
    linarith only [h1, h2, h3]
  have i6 : (N:ℝ)^(3/4:ℝ)*τ = s*R := by
    rw [hτ, hs, hR, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have h32 : 32*(h:ℝ)*τ ≤ s*R := by
    rw [← i6]
    exact mul_le_mul_of_nonneg_right hh_le hτpos.le
  have hH1 : ((8*h:ℕ):ℝ) + 1 ≤ 9*(h:ℝ) := by push_cast; linarith
  have hxr : 3*(N:ℝ)/8 ≤ x := by
    have h1 : (3:ℝ)*(N:ℝ) ≤ 8*(x:ℝ) := by exact_mod_cast hx1
    linarith
  have hB : (g:ℝ)^2/4*ID ≤ (2 + 2*((2*Real.pi*|η| * ((((8*h:ℕ):ℝ)+1)/x))*(g:ℝ))^2)*
      (2*(2*(q:ℝ)*(2*(C*(g:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
      2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2)) +
      (((8*h:ℕ):ℝ)+1)*((4 + 4*((2*Real.pi*|η| * ((((8*h:ℕ):ℝ)+1)/x))*(g:ℝ))^2)*
        ((g:ℝ)*(2*Real.pi*|η|))^2) + 2*(g:ℝ)*((g:ℝ)^2*(Real.log (3*(X:ℝ))+1)^2) := by
    refine hAq.trans (le_of_eq ?_)
    ring
  have hfin := Cell.num_final hspos hss hP1 hτpos hR1 hhpos hq1 hgr0 hgr1 hgr2 hxr hH1
    (Nat.cast_nonneg _) (abs_nonneg η) hηq hVb hlg h32 Real.pi_pos hpi2 hB
  clear hB hAq hmodel hA hVb
  -- the final comparison of powers
  have hW : (0:ℝ) < (N:ℝ)^(-(1/50:ℝ)) := Real.rpow_pos_of_pos hNpos _
  set W2 : ℝ := (N:ℝ)^(-(1/50:ℝ)) with hW2
  have h68 : (N:ℝ)^(68/100:ℝ) = (N:ℝ)^(7/10:ℝ)*W2 := by
    rw [hW2, ← Real.rpow_add hNpos]; norm_num
  have h68' : (N:ℝ)^(68/100:ℝ) ≤ (h:ℝ)*W2 := by
    rw [h68]; exact mul_le_mul_of_nonneg_right hh_ge hW.le
  have t1 : 224*s*P*(q:ℝ) ≤ (h:ℝ)*W2/5 := by
    have h1 : s*P*(q:ℝ) ≤ s*P*(N:ℝ)^(3/20:ℝ) := mul_le_mul_of_nonneg_left hq' (by positivity)
    have h2 : s*P*(N:ℝ)^(3/20:ℝ) = (N:ℝ)^(66/100:ℝ) := by
      rw [hs, hP, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    linarith only [h1, h2, f1, h68']
  have t2 : 71680*(P*τ*R)*(h:ℝ) ≤ (h:ℝ)*W2/5 := by
    have h2 : P*τ*R = (N:ℝ)^(-(4/100):ℝ) := by
      rw [hP, hτ, hR, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right f2 hhpos.le
    linarith only [h3]
  have t3 : 126720*(h:ℝ)*(R*R*τ*τ) ≤ (h:ℝ)*W2/5 := by
    have h2 : R*R*τ*τ = (N:ℝ)^(-(1/10):ℝ) := by
      rw [hτ, hR, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right f3 hhpos.le
    linarith only [h3]
  have t4 : 11*s*P ≤ (h:ℝ)*W2/5 := by
    have h2 : s*P = (N:ℝ)^(51/100:ℝ) := by
      rw [hs, hP, ← Real.rpow_add hNpos]; norm_num
    have h3 : 11*s*P = 11*(s*P) := by ring
    rw [h3, h2]
    linarith only [f4, h68']
  have t5 : 8*((8*h:ℕ):ℝ)/Q ≤ (h:ℝ)*W2/5 := by
    have h1 : (N:ℝ)^(-(1/40):ℝ) = ((N:ℝ)^(1/40:ℝ))⁻¹ := Real.rpow_neg hNpos.le _
    have h2 : (1:ℝ)/Q ≤ (N:ℝ)^(-(1/40):ℝ) := by
      rw [h1, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hQ_ge
    have h3 : 8*((8*h:ℕ):ℝ)/Q = 64*(h:ℝ)*(1/Q) := by push_cast; ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 64*(h:ℝ) by positivity)
    have h5 := mul_le_mul_of_nonneg_right f5 hhpos.le
    linarith only [h4, h5]
  linarith only [hfin, t1, t2, t3, t4, t5]

end

end MovingCenter

-- End of the carried block.

-- New part: the wide regime (K ≥ N^(3/10), 64 h ≥ N^(3/4)). Same two lemmas `Cell.cellA` and
-- `Cell.cell_model_bound`, Dirichlet limit ⌊N^(1/40)⌋ and Gallagher window ⌊q N^(11/40)/10⌋.
namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

namespace Cell

/-- The arithmetic behind the wide cell bound, with the powers of N kept abstract:
`w` is the scale of the Gallagher window (`q w/20 ≤ g ≤ q w/10`) and `τ` bounds `q |η|`. -/
theorem num_wide {Nr w P τ hr qr gr xr Hr ηa Vb lg ID p : ℝ}
    (hN : 0 < Nr) (hw : 0 < w) (hP : 1 ≤ P)
    (hh0 : 0 < hr) (hq1 : 1 ≤ qr) (hg0 : 0 < gr) (hg1 : gr ≤ qr*w/10) (hg2 : qr*w/20 ≤ gr)
    (hx : 3*Nr/8 ≤ xr) (hH1 : Hr + 1 ≤ 9*hr) (hH0 : 0 ≤ Hr)
    (hη0 : 0 ≤ ηa) (hηq : ηa*qr ≤ τ)
    (hVb : Vb ≤ qr*gr*Nr*P) (hlg : lg ≤ P)
    (h32 : 32*hr*τ*w ≤ Nr) (hp0 : 0 < p) (hp2 : p^2 ≤ 10)
    (hB : gr^2/4*ID ≤ (2 + 2*((2*p*ηa*((Hr+1)/xr))*gr)^2)*(2*Vb) +
      (Hr+1)*((4 + 4*((2*p*ηa*((Hr+1)/xr))*gr)^2)*(gr*(2*p*ηa))^2) + 2*gr*(gr^2*lg)) :
    2*ID ≤ 800*Nr*P/w + 14400*hr*(τ*τ) + 2*qr*w*P := by
  have hx0 : 0 < xr := by linarith
  have hfr0 : 0 ≤ (Hr+1)/xr := div_nonneg (by linarith) hx0.le
  set dg := (2*p*ηa*((Hr+1)/xr))*gr with hdg
  have hdg0 : 0 ≤ dg := by
    rw [hdg]
    exact mul_nonneg (mul_nonneg (by positivity) hfr0) hg0.le
  have hfrac : (Hr+1)/xr ≤ 24*hr/Nr := by
    rw [div_le_div_iff₀ hx0 hN]
    have h1 := mul_le_mul_of_nonneg_right hH1 hN.le
    have h2 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 24*hr)
    linarith
  have hT : τ*(hr*w/Nr) ≤ 1/32 := by
    have e : τ*(hr*w/Nr) = (hr*τ*w)/Nr := by ring
    rw [e, div_le_iff₀ hN]
    linarith
  -- the phase drift over the window stays bounded: this is where the short window is used
  have hdgp : dg ≤ 3/20*p := by
    have h2 : 2*p*ηa*((Hr+1)/xr)*gr ≤ 2*p*ηa*(24*hr/Nr)*(qr*w/10) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) hg1 hg0.le (by positivity)
    have h3 : 2*p*ηa*(24*hr/Nr)*(qr*w/10) = 24/5*p*((ηa*qr)*(hr*w/Nr)) := by ring
    have h4 : (ηa*qr)*(hr*w/Nr) ≤ τ*(hr*w/Nr) := mul_le_mul_of_nonneg_right hηq (by positivity)
    have h5 : 24/5*p*((ηa*qr)*(hr*w/Nr)) ≤ 24/5*p*(1/32) :=
      mul_le_mul_of_nonneg_left (h4.trans hT) (by positivity)
    rw [hdg]
    linarith
  have hdg2 : dg^2 ≤ 1/4 := by
    have h1 : dg^2 ≤ (3/20*p)^2 := pow_le_pow_left₀ hdg0 hdgp 2
    have h2 : (3/20*p)^2 = 9/400*p^2 := by ring
    linarith
  have hηaτ : ηa ≤ τ := by
    have h0 := mul_nonneg hη0 (sub_nonneg.mpr hq1)
    linarith
  have hA1 : (2 + 2*dg^2)*(2*Vb) ≤ 5*(qr*gr*Nr*P) := by
    have h0 : 0 ≤ qr*gr*Nr*P := by positivity
    have h1 : (2 + 2*dg^2)*(2*Vb) ≤ (2 + 2*dg^2)*(2*(qr*gr*Nr*P)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 + 2*dg^2)*(2*(qr*gr*Nr*P)) ≤ (5/2)*(2*(qr*gr*Nr*P)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hA2 : (Hr+1)*((4 + 4*dg^2)*(gr*(2*p*ηa))^2) ≤ 9*hr*(5*(gr^2*(40*τ^2))) := by
    apply mul_le_mul hH1 _ (by positivity) (by positivity)
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    have h1 : (gr*(2*p*ηa))^2 = gr^2*(4*p^2*ηa^2) := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 : ηa^2 ≤ τ^2 := pow_le_pow_left₀ hη0 hηaτ 2
    have h3 : p^2*ηa^2 ≤ 10*τ^2 := mul_le_mul hp2 h2 (sq_nonneg ηa) (by norm_num)
    linarith
  have hB2 : gr^2/4*ID ≤ 5*(qr*gr*Nr*P) + 9*hr*(5*(gr^2*(40*τ^2))) + 2*gr*(gr^2*P) := by
    have h3 : 2*gr*(gr^2*lg) ≤ 2*gr*(gr^2*P) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlg (by positivity)
    linarith
  have hID2 : 2*ID ≤ 40*qr*Nr*P/gr + 14400*hr*τ^2 + 16*gr*P := by
    have hg2pos : 0 < gr^2/4 := by positivity
    have h5 : gr^2/4*(2*ID) ≤ gr^2/4*(40*qr*Nr*P/gr + 14400*hr*τ^2 + 16*gr*P) := by
      have e : gr^2/4*(40*qr*Nr*P/gr + 14400*hr*τ^2 + 16*gr*P) =
          2*(5*(qr*gr*Nr*P) + 9*hr*(5*(gr^2*(40*τ^2))) + 2*gr*(gr^2*P)) := by
        field_simp
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left h5 hg2pos
  have hNg : 40*qr*Nr*P/gr ≤ 800*Nr*P/w := by
    rw [div_le_div_iff₀ hg0 hw]
    have h1 : 0 ≤ 40*Nr*P := by positivity
    have h3 := mul_le_mul_of_nonneg_left hg2 h1
    linarith
  have hT4 : 16*gr*P ≤ 2*qr*w*P := by
    have h0 := mul_le_mul_of_nonneg_right hg1 (by linarith : (0:ℝ) ≤ P)
    have h1 : 0 ≤ qr*w*P := by positivity
    linarith
  have e1 : τ^2 = τ*τ := by ring
  rw [e1] at hID2
  linarith

end Cell

set_option maxHeartbeats 4000000 in
/-- Cell bound for the prime sum over the fixed interval in the wide regime: the cell length 1/K is at
most N^(-3/10) and the interval length is at least N^(3/4)/64. The proof follows `cell_bound`, with a
Gallagher window that depends on the denominator of the Dirichlet approximation. -/
theorem cell_bound_wide (hGRH : Goldbach.GRH) : ∀ᶠ N : ℕ in atTop, ∀ x h K Q : ℕ,
    K^2 ≤ 4*N → (N:ℝ)^(3/10:ℝ) ≤ K → (N:ℝ)^(3/4:ℝ) ≤ 64*(h:ℝ) → 3*N ≤ 8*x → 8*(x+8*h) ≤ 5*N →
    (N:ℝ)^(7/10:ℝ) ≤ h → 32*(h:ℝ) ≤ (N:ℝ)^(3/4:ℝ) →
    (N:ℝ)^(1/40:ℝ) ≤ Q → (Q:ℝ) ≤ (N:ℝ)^(1/32:ℝ) →
    ∀ j < K, (∫ t in ((j:ℝ)/K)..(((j:ℝ)+1)/K),
      (BalancedShortMajor.majorSet (8*h) Q)ᶜ.indicator
        (fun u => ‖BalancedShortMajor.primeExp x (8*h) u‖^2) t) ≤ (h:ℝ)*(N:ℝ)^(-(1/50:ℝ)) := by
  obtain ⟨C, hC, hA⟩ := Cell.cellA hGRH
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (10^6:ℕ),
    hn.eventually (ThinBoundary.eventual_log_power 4 (1/400) (36*C+9944) (by norm_num)),
    BalancedGoldbach.const_mul_rpow_eventual (1/2) 1 32 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (-(9/400)) (-(1/50)) 256000 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (-(1/20)) (-(1/50)) 72000 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (121/400) (68/100) 10 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (-(1/40)) (-(1/50)) 320 (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40)).comp hn).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 11/40)).comp hn).eventually_ge_atTop 20]
    with N hN hlogP h32s f1 f2 f3 f5 hQ4 hw20
  intro x h K Q hK1 hK2 hh64 hx1 hx2 hh_ge hh_le hQ_ge hQ_le j hj
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN6 : (10^6:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.rpow_one] at h32s
  change (4:ℝ) ≤ (N:ℝ)^(1/40:ℝ) at hQ4
  change (20:ℝ) ≤ (N:ℝ)^(11/40:ℝ) at hw20
  set s : ℝ := (N:ℝ)^(1/2:ℝ) with hs
  set P : ℝ := (N:ℝ)^(1/400:ℝ) with hP
  set τ : ℝ := (N:ℝ)^(-(1/40:ℝ)) with hτ
  set w : ℝ := (N:ℝ)^(11/40:ℝ) with hw
  have hspos : 0 < s := Real.rpow_pos_of_pos hNpos _
  have hss : s*s = N := by rw [hs, ← Real.rpow_add hNpos]; norm_num
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 (by norm_num)
  have hτpos : 0 < τ := Real.rpow_pos_of_pos hNpos _
  have hwpos : 0 < w := Real.rpow_pos_of_pos hNpos _
  have i7 : τ * (N:ℝ)^(1/40:ℝ) = 1 := by rw [hτ, ← Real.rpow_add hNpos]; norm_num
  have hτ4 : τ ≤ 1/4 := by nlinarith [i7, hQ4, hτpos]
  have i8 : τ*w = (N:ℝ)^(1/4:ℝ) := by rw [hτ, hw, ← Real.rpow_add hNpos]; norm_num
  have i9 : (N:ℝ)^(3/4:ℝ)*(N:ℝ)^(1/4:ℝ) = N := by rw [← Real.rpow_add hNpos]; norm_num
  have i10 : (N:ℝ)^(1/40:ℝ)*w = (N:ℝ)^(3/10:ℝ) := by rw [hw, ← Real.rpow_add hNpos]; norm_num
  have i11 : (N:ℝ)^(1/40:ℝ) ≤ s := by
    rw [hs]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  -- the cells
  have hKs : (K:ℝ) ≤ 2*s := by
    have hK' : (K:ℝ)^2 ≤ 4*(N:ℝ) := by exact_mod_cast hK1
    have h2 : (K:ℝ)^2 ≤ (2*s)^2 := by nlinarith [hss]
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg K) (by positivity) two_ne_zero).mp h2
  have hK16 : 16*K ≤ N := by
    have h1 : 16*(K:ℝ) ≤ N := by linarith
    exact_mod_cast h1
  have hK4 : (4:ℝ) ≤ K := by
    have h1 : (N:ℝ)^(1/40:ℝ) ≤ (N:ℝ)^(3/10:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    linarith
  have hKpos : (0:ℝ) < K := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = N/3 := ⟨_, rfl⟩
  have hX3 : 3*X ≤ N := by omega
  have hX3' : N ≤ 3*X + 2 := by omega
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0:ℝ) < X := by exact_mod_cast hX1
  have hXr1 : (X:ℝ) ≤ N := by
    have h1 : (3:ℝ)*(X:ℝ) ≤ N := by exact_mod_cast hX3
    linarith
  have hXr2 : (N:ℝ)/4 ≤ X := by
    have h1 : (N:ℝ) ≤ 3*(X:ℝ) + 2 := by exact_mod_cast hX3'
    linarith
  -- Dirichlet approximation of the cell centre, with the small limit N^(1/40)
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : ℕ, Q₀ = ⌊(N:ℝ)^(1/40:ℝ)⌋₊ := ⟨_, rfl⟩
  have hQ₀le : (Q₀:ℝ) ≤ (N:ℝ)^(1/40:ℝ) := by rw [hQ₀]; exact Nat.floor_le (by positivity)
  have hQ₀gt : (N:ℝ)^(1/40:ℝ) < (Q₀:ℝ) + 1 := by rw [hQ₀]; exact Nat.lt_floor_add_one _
  have hQ₀3 : 3 ≤ Q₀ := by
    have h1 : (2:ℝ) < Q₀ := by linarith
    have h2 : 2 < Q₀ := by exact_mod_cast h1
    omega
  set c : ℝ := ((j:ℝ) + 1/2)/K with hc
  obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le c (n := Q₀) (by omega)
  have hden : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrcast : (r:ℝ) = (r.num:ℝ)/(r.den:ℝ) := by rw [Rat.cast_def]
  have hcpos : 0 < c := by rw [hc]; positivity
  have hQ₀pos : (0:ℝ) < Q₀ := by exact_mod_cast (by omega : 0 < Q₀)
  have hnum : 0 ≤ r.num := by
    by_contra hneg
    push Not at hneg
    have h1 : (r.num:ℝ) ≤ -1 := by exact_mod_cast (by omega : r.num ≤ -1)
    have h2 : (r:ℝ) ≤ -1/(r.den:ℝ) := by
      rw [hrcast]; exact div_le_div_of_nonneg_right h1 hden.le
    have h3 : 1/(((Q₀:ℝ)+1)*(r.den:ℝ)) < 1/(r.den:ℝ) := by
      apply one_div_lt_one_div_of_lt hden
      nlinarith
    have h4 := (le_abs_self (c - r)).trans hr1
    have h5 : -1/(r.den:ℝ) = -(1/(r.den:ℝ)) := by ring
    linarith
  set q : ℕ := r.den with hq
  set a : ℕ := r.num.toNat with ha
  have hqpos : 0 < q := r.den_pos
  have hacast : (a:ℝ) = (r.num:ℝ) := by
    have h1 : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum
    exact_mod_cast h1
  have hcop : a.Coprime q := by
    have h1 := r.reduced
    have h2 : r.num.natAbs = r.num.toNat := by omega
    rw [h2] at h1
    exact h1
  have hrq : (r:ℝ) = (a:ℝ)/(q:ℝ) := by rw [hrcast, hacast]
  set η : ℝ := c - (a:ℝ)/q with hη
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hqpos
  have hqpos' : (0:ℝ) < q := by linarith
  have hηabs : |η| ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)) := by rw [hη, ← hrq]; exact hr1
  have hqQ₀ : (q:ℝ) ≤ Q₀ := by exact_mod_cast hr2
  have hηq : |η| * q ≤ τ := by
    have h1 : |η| * q ≤ 1/((Q₀:ℝ)+1) := by
      calc |η| * q ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)) * q := mul_le_mul_of_nonneg_right hηabs hqpos'.le
        _ = 1/((Q₀:ℝ)+1) := by field_simp
    have h2 : 1/((Q₀:ℝ)+1) ≤ τ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [i7, hτpos, hQ₀gt]
    linarith
  have hητ : |η| ≤ τ := by
    have h0 := mul_nonneg (abs_nonneg η) (sub_nonneg.mpr hq1)
    linarith
  have : NeZero q := ⟨hqpos.ne'⟩
  have hq' : (q:ℝ) ≤ (N:ℝ)^(1/40:ℝ) := hqQ₀.trans hQ₀le
  have hqX : q ≤ X := by
    have h1 : 32*(q:ℝ) ≤ N := by linarith
    have h2 : 32*q ≤ N := by exact_mod_cast h1
    omega
  -- the Gallagher window: about q N^(11/40)/10, between q and K/3
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌊(q:ℝ)*w/10⌋₊ := ⟨_, rfl⟩
  have hqw0 : 0 ≤ (q:ℝ)*w/10 := div_nonneg (mul_nonneg hqpos'.le hwpos.le) (by norm_num)
  have hgle : (g:ℝ) ≤ (q:ℝ)*w/10 := by rw [hg]; exact Nat.floor_le hqw0
  have hggt : (q:ℝ)*w/10 < (g:ℝ) + 1 := by rw [hg]; exact Nat.lt_floor_add_one _
  have hqw20 : 20*(q:ℝ) ≤ (q:ℝ)*w := by
    have h0 := mul_le_mul_of_nonneg_left hw20 hqpos'.le
    linarith only [h0]
  have hgge : (q:ℝ)*w/20 ≤ g := by linarith
  have hqg : (q:ℝ) ≤ g := by linarith
  have hgr0 : (0:ℝ) < g := by linarith
  have hg1r : (1:ℝ) ≤ g := by linarith
  have hg1 : 1 ≤ g := by exact_mod_cast hg1r
  have hqwK : (q:ℝ)*w ≤ K := by
    have h1 : (q:ℝ)*w ≤ (N:ℝ)^(1/40:ℝ)*w := mul_le_mul_of_nonneg_right hq' hwpos.le
    linarith
  have hg3 : 3*g ≤ K := by
    have h1 : 3*(g:ℝ) ≤ K := by linarith
    exact_mod_cast h1
  have hg3X : 3*g ≤ X := by omega
  have hg16 : g^2 ≤ 16*X := by
    have h9 : (3*g)^2 ≤ K^2 := Nat.pow_le_pow_left hg3 2
    have h9' : 9*g^2 ≤ K^2 := by
      calc 9*g^2 = (3*g)^2 := by ring
        _ ≤ K^2 := h9
    linarith
  have hXgx : X + g ≤ x := by omega
  have hxH2X : x + 8*h < 2*X := by omega
  have hxN : (x:ℝ) ≤ N := by exact_mod_cast (by omega : x ≤ N)
  have hTX : 2*Real.pi*|η| * (x:ℝ) ≤ (X:ℝ)^2 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have h1 : 2*Real.pi*|η| * (x:ℝ) ≤ 2*4*(1/4)*(N:ℝ) := by
      apply mul_le_mul _ hxN (Nat.cast_nonneg _) (by norm_num)
      apply mul_le_mul _ (hητ.trans hτ4) (abs_nonneg _) (by norm_num)
      linarith [Real.pi_pos]
    have h2 : 2*4*(1/4)*(N:ℝ) ≤ (X:ℝ)^2 := by nlinarith [hXr2, hN6]
    linarith
  set δ : ℝ := 1/(2*(K:ℝ)) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have h6 : 6*(g:ℝ)*δ ≤ 1 := by
    rw [hδ]
    have h1 : (3:ℝ)*(g:ℝ) ≤ K := by exact_mod_cast hg3
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hδ4 : δ ≤ 1/4 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hrange : |η| + δ ≤ 1/2 := by linarith [hητ.trans hτ4]
  have hhpos : (0:ℝ) < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hh_ge
  have hh1 : (1:ℝ) ≤ h := (Real.one_le_rpow hN1 (by norm_num)).trans hh_ge
  have hH : 0 < 8*h := by
    have h0 : 0 < h := by exact_mod_cast hhpos
    omega
  have hQ1 : (1:ℝ) ≤ Q := (Real.one_le_rpow hN1 (by norm_num)).trans hQ_ge
  have hQpos : 0 < Q := by exact_mod_cast (lt_of_lt_of_le one_pos hQ1)
  have hQpos' : (0:ℝ) < Q := by linarith
  have hsmall : 2*(Q:ℝ)*Q < ((8*h:ℕ):ℝ) := by
    have h1 : (Q:ℝ)*Q ≤ (N:ℝ)^(1/32:ℝ)*(N:ℝ)^(1/32:ℝ) :=
      mul_le_mul hQ_le hQ_le (by positivity) (by positivity)
    have h2 : (N:ℝ)^(1/32:ℝ)*(N:ℝ)^(1/32:ℝ) ≤ (N:ℝ)^(7/10:ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    push_cast
    linarith
  have hmodel := Cell.cell_model_bound x (8*h) Q hH hQpos hsmall q a hqpos η δ hδ0 hrange
  have hAq := hA q a X x (8*h) g η δ hcop (by omega) hqX hg1 hg3X hg16 hXgx hxH2X hTX hδ0 h6
  have e1 : (j:ℝ)/K = (a:ℝ)/q + η - δ := by rw [hη, hc, hδ]; field_simp; ring
  have e2 : ((j:ℝ)+1)/K = (a:ℝ)/q + η + δ := by rw [hη, hc, hδ]; field_simp; ring
  rw [e1, e2]
  refine hmodel.trans ?_
  set ID : ℝ := ∫ u in (-δ)..δ, ‖BalancedShortMajor.primeExp x (8*h) ((η + u) + (a:ℝ)/q) -
    BalancedShortMajor.profile x (8*h) q (η + u)‖^2 with hID
  -- logarithms
  set ℓ : ℝ := Real.log (N:ℝ) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hNpos]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hℓ24 : ℓ^2 ≤ ℓ^4 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hqN : (q:ℝ) ≤ N := by linarith
  have hXone : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hqX1 : (1:ℝ) ≤ (q:ℝ)*(X:ℝ) := by
    have h0 := mul_le_mul hq1 hXone (by norm_num) hqpos'.le
    linarith only [h0]
  have hL1a : 0 ≤ Real.log (24*(q:ℝ)*(X:ℝ)) := by
    apply Real.log_nonneg
    linarith only [hqX1]
  have hL1b : Real.log (24*(q:ℝ)*(X:ℝ)) ≤ 3*ℓ := by
    have h1 : 24*(q:ℝ)*(X:ℝ) ≤ (N:ℝ)^3 := by
      have h2 : (q:ℝ)*(X:ℝ) ≤ (N:ℝ)*(N:ℝ) := mul_le_mul hqN hXr1 hXpos.le hNpos.le
      have h4 : 24*((N:ℝ)*(N:ℝ)) ≤ (N:ℝ)*((N:ℝ)*(N:ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hN6]) (by positivity)
      calc 24*(q:ℝ)*(X:ℝ) = 24*((q:ℝ)*(X:ℝ)) := by ring
        _ ≤ 24*((N:ℝ)*(N:ℝ)) := by linarith only [h2]
        _ ≤ (N:ℝ)*((N:ℝ)*(N:ℝ)) := h4
        _ = (N:ℝ)^3 := by ring
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h3
    exact_mod_cast h3
  have hL2a : 0 ≤ Real.log (4*(X:ℝ)) := by
    apply Real.log_nonneg
    linarith only [hXone]
  have hL2b : Real.log (4*(X:ℝ)) ≤ 2*ℓ := by
    have h1 : 4*(X:ℝ) ≤ (N:ℝ)^2 := by
      have h0 := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ N by linarith only [hN6]) hNpos.le
      have h5 : (N:ℝ)^2 = (N:ℝ)*(N:ℝ) := by ring
      linarith only [h0, h5, hXr1]
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h3
    exact_mod_cast h3
  have hL3a : 0 ≤ Real.log (X:ℝ) := Real.log_natCast_nonneg _
  have hL3b : Real.log (X:ℝ) ≤ ℓ := Real.log_le_log hXpos hXr1
  have hL1sq : Real.log (24*(q:ℝ)*(X:ℝ))^2 ≤ 9*ℓ^4 := by
    have h1 := pow_le_pow_left₀ hL1a hL1b 2
    have h5 : (3*ℓ)^2 = 9*ℓ^2 := by ring
    linarith only [h1, h5, hℓ24]
  have hL2sq : (2*Real.log (4*(X:ℝ))+2)^2 ≤ 36*ℓ^4 := by
    have h0 : 2*Real.log (4*(X:ℝ))+2 ≤ 6*ℓ := by linarith only [hL2b, hℓ1]
    have h1 := pow_le_pow_left₀ (by linarith only [hL2a]) h0 2
    have h5 : (6*ℓ)^2 = 36*ℓ^2 := by ring
    linarith only [h1, h5, hℓ24]
  have hL3sq : (70*(Real.log X)^2)^2 ≤ 4900*ℓ^4 := by
    have h1 : (Real.log X)^2 ≤ ℓ^2 := pow_le_pow_left₀ hL3a hL3b 2
    have h2 : ((Real.log X)^2)^2 ≤ (ℓ^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h5 : (70*(Real.log X)^2)^2 = 4900*((Real.log X)^2)^2 := by ring
    have h6 : (ℓ^2)^2 = ℓ^4 := by ring
    linarith only [h2, h5, h6]
  have hlg : (Real.log (3*(X:ℝ))+1)^2 ≤ P := by
    have h1 : Real.log (3*(X:ℝ)) ≤ ℓ := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hX3
    have h2 : 0 ≤ Real.log (3*(X:ℝ)) := by
      apply Real.log_nonneg
      linarith only [hXone]
    have h3 := pow_le_pow_left₀ (by linarith only [h2])
      (show Real.log (3*(X:ℝ))+1 ≤ 2*ℓ by linarith only [h1, hℓ1]) 2
    have h4 : 0 ≤ C*ℓ^4 := by positivity
    have h5 : (2*ℓ)^2 = 4*ℓ^2 := by ring
    have h6 : 0 ≤ ℓ^4 := by positivity
    linarith only [h3, h4, h5, h6, hℓ24, hlogP]
  have hVb : 2*(q:ℝ)*(2*(C*(g:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
      2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2 ≤
      (q:ℝ)*(g:ℝ)*(N:ℝ)*P := by
    have hℓ4 : 0 ≤ ℓ^4 := by positivity
    have a1 : C*(g:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2 ≤ C*(g:ℝ)*(N:ℝ)*(9*ℓ^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hXr1 (by positivity)) hL1sq (sq_nonneg _)
        (by positivity)
    have a2 : (q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2 ≤ (q:ℝ)*(N:ℝ)*(36*ℓ^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hXr1 (by positivity)) hL2sq (sq_nonneg _)
        (by positivity)
    have a3 : (X:ℝ)*(70*(Real.log X)^2)^2 ≤ (N:ℝ)*(4900*ℓ^4) :=
      mul_le_mul hXr1 hL3sq (sq_nonneg _) hNpos.le
    have a4 : (q:ℝ)*((q:ℝ)*(N:ℝ)*(36*ℓ^4)) ≤ (q:ℝ)*((g:ℝ)*(N:ℝ)*(36*ℓ^4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqg hNpos.le) (by positivity)
    have a5 : (N:ℝ)*(4900*ℓ^4) ≤ (q:ℝ)*(g:ℝ)*((N:ℝ)*(4900*ℓ^4)) := by
      have h0 := mul_le_mul hq1 hg1r (by norm_num) hqpos'.le
      have h1 : (1:ℝ) ≤ (q:ℝ)*(g:ℝ) := by linarith only [h0]
      have h2 : 0 ≤ (N:ℝ)*(4900*ℓ^4) := by positivity
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      linarith only [h3]
    have a6 : (q:ℝ)*(g:ℝ)*(N:ℝ)*((36*C+9944)*ℓ^4) ≤ (q:ℝ)*(g:ℝ)*(N:ℝ)*P :=
      mul_le_mul_of_nonneg_left hlogP (by positivity)
    have b1 := mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 4*(q:ℝ) by positivity)
    have b2 := mul_le_mul_of_nonneg_left a2 (show (0:ℝ) ≤ 4*(q:ℝ) by positivity)
    linarith only [b1, b2, a3, a4, a5, a6]
  have hpi2 : Real.pi^2 ≤ 10 := by
    have h1 : Real.pi*Real.pi ≤ 3.15*3.15 :=
      mul_le_mul Real.pi_lt_d2.le Real.pi_lt_d2.le Real.pi_pos.le (by norm_num)
    have h2 : Real.pi^2 = Real.pi*Real.pi := by ring
    have h3 : (3.15:ℝ)*3.15 ≤ 10 := by norm_num
    linarith only [h1, h2, h3]
  have h32 : 32*(h:ℝ)*τ*w ≤ N := by
    have h1 : 32*(h:ℝ)*(N:ℝ)^(1/4:ℝ) ≤ (N:ℝ)^(3/4:ℝ)*(N:ℝ)^(1/4:ℝ) :=
      mul_le_mul_of_nonneg_right hh_le (Real.rpow_nonneg hNpos.le _)
    have h2 : 32*(h:ℝ)*τ*w = 32*(h:ℝ)*(τ*w) := by ring
    rw [h2, i8]
    linarith only [h1, i9]
  have hH1 : ((8*h:ℕ):ℝ) + 1 ≤ 9*(h:ℝ) := by push_cast; linarith
  have hxr : 3*(N:ℝ)/8 ≤ x := by
    have h1 : (3:ℝ)*(N:ℝ) ≤ 8*(x:ℝ) := by exact_mod_cast hx1
    linarith
  have hB : (g:ℝ)^2/4*ID ≤ (2 + 2*((2*Real.pi*|η| * ((((8*h:ℕ):ℝ)+1)/x))*(g:ℝ))^2)*
      (2*(2*(q:ℝ)*(2*(C*(g:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
      2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2)) +
      (((8*h:ℕ):ℝ)+1)*((4 + 4*((2*Real.pi*|η| * ((((8*h:ℕ):ℝ)+1)/x))*(g:ℝ))^2)*
        ((g:ℝ)*(2*Real.pi*|η|))^2) + 2*(g:ℝ)*((g:ℝ)^2*(Real.log (3*(X:ℝ))+1)^2) := by
    refine hAq.trans (le_of_eq ?_)
    ring
  have hfin := Cell.num_wide hNpos hwpos hP1 hhpos hq1 hgr0 hgle hgge hxr hH1
    (Nat.cast_nonneg _) (abs_nonneg η) hηq hVb hlg h32 Real.pi_pos hpi2 hB
  clear hB hAq hmodel hA hVb
  -- the final comparison of powers
  have hW : (0:ℝ) < (N:ℝ)^(-(1/50:ℝ)) := Real.rpow_pos_of_pos hNpos _
  set W2 : ℝ := (N:ℝ)^(-(1/50:ℝ)) with hW2
  have h68 : (N:ℝ)^(68/100:ℝ) = (N:ℝ)^(7/10:ℝ)*W2 := by
    rw [hW2, ← Real.rpow_add hNpos]; norm_num
  have h68' : (N:ℝ)^(68/100:ℝ) ≤ (h:ℝ)*W2 := by
    rw [h68]; exact mul_le_mul_of_nonneg_right hh_ge hW.le
  have t1 : 800*(N:ℝ)*P/w ≤ (h:ℝ)*W2/5 := by
    have h0 : (N:ℝ)^(3/4:ℝ)*(N:ℝ)^(-(9/400):ℝ)*w = (N:ℝ)^(1:ℝ)*P := by
      rw [hw, hP, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    rw [Real.rpow_one] at h0
    have h1 : 800*(N:ℝ)*P/w = 800*((N:ℝ)^(3/4:ℝ)*(N:ℝ)^(-(9/400):ℝ)) := by
      rw [div_eq_iff hwpos.ne']
      linarith only [h0]
    rw [h1]
    have h2 : (N:ℝ)^(3/4:ℝ)*(N:ℝ)^(-(9/400):ℝ) ≤ 64*(h:ℝ)*(N:ℝ)^(-(9/400):ℝ) :=
      mul_le_mul_of_nonneg_right hh64 (Real.rpow_nonneg hNpos.le _)
    have h3 := mul_le_mul_of_nonneg_right f1 hhpos.le
    linarith only [h2, h3]
  have t2 : 14400*(h:ℝ)*(τ*τ) ≤ (h:ℝ)*W2/5 := by
    have h2 : τ*τ = (N:ℝ)^(-(1/20):ℝ) := by
      rw [hτ, ← Real.rpow_add hNpos]; norm_num
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right f2 hhpos.le
    linarith only [h3]
  have t3 : 2*(q:ℝ)*w*P ≤ (h:ℝ)*W2/5 := by
    have h1 : (q:ℝ)*w*P ≤ (N:ℝ)^(1/40:ℝ)*w*P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' hwpos.le) (by linarith)
    have h2 : (N:ℝ)^(1/40:ℝ)*w*P = (N:ℝ)^(121/400:ℝ) := by
      rw [hw, hP, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    linarith only [h1, h2, f3, h68']
  have t5 : 8*((8*h:ℕ):ℝ)/Q ≤ (h:ℝ)*W2/5 := by
    have h2 : (1:ℝ)/Q ≤ τ := by
      rw [hτ, Real.rpow_neg hNpos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hQ_ge
    have h3 : 8*((8*h:ℕ):ℝ)/Q = 64*(h:ℝ)*(1/Q) := by push_cast; ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 64*(h:ℝ) by positivity)
    have h5 := mul_le_mul_of_nonneg_right f5 hhpos.le
    linarith only [h4, h5]
  have t0 : 0 ≤ (h:ℝ)*W2 := mul_nonneg hhpos.le hW.le
  linarith only [hfin, t1, t2, t3, t5, t0]

end

end MovingCenter

-- New part: the two regimes together, and the passage to the explicit form of the statement.
open Finset Filter
open scoped Classical

noncomputable section

/-- Both regimes at once, in the names of the module: square-root cells by `MovingCenter.cell_bound`
(carried), wide cells by `MovingCenter.cell_bound_wide`. -/
theorem main : ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ x h K Q : ℕ,
    K^2 ≤ 4*X →
    (X ≤ 4*K^2 ∨ ((X:ℝ)^(3/10:ℝ) ≤ (K:ℝ) ∧ (X:ℝ)^(3/4:ℝ) ≤ 64*(h:ℝ))) →
    3*X ≤ 8*x → 8*(x+8*h) ≤ 5*X →
    (X:ℝ)^(7/10:ℝ) ≤ (h:ℝ) → 32*(h:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
    (X:ℝ)^(1/40:ℝ) ≤ (Q:ℝ) → (Q:ℝ) ≤ (X:ℝ)^(1/32:ℝ) →
    ∀ j < K, (∫ t in ((j:ℝ)/K)..(((j:ℝ)+1)/K),
      (BalancedShortMajor.majorSet (8*h) Q)ᶜ.indicator
        (fun u => ‖BalancedShortMajor.primeExp x (8*h) u‖^2) t) ≤ (h:ℝ)*(X:ℝ)^(-(1/50:ℝ)) := by
  have hGRH : Goldbach.GRH := LFunction_eq_zero_re
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((MovingCenter.cell_bound hGRH).and (MovingCenter.cell_bound_wide hGRH))
  refine ⟨T, ?_⟩
  intro X hX x h K Q hK hor hx1 hx2 hh1 hh2 hQ1 hQ2 j hj
  rcases hor with h1 | ⟨h1, h2⟩
  · exact (hT X hX).1 x h K Q hK h1 hx1 hx2 hh1 hh2 hQ1 hQ2 j hj
  · exact (hT X hX).2 x h K Q hK h1 h2 hx1 hx2 hh1 hh2 hQ1 hQ2 j hj

/-- The prime sum of the module, written as the sum over primes of the statement. -/
theorem primeExp_eq (inst : DecidablePred Nat.Prime) (x H : ℕ) (t : ℝ) :
    BalancedShortMajor.primeExp x H t =
      ∑ p ∈ @Finset.filter ℕ Nat.Prime inst (Finset.Ioc x (x+H)),
        (Real.log (p : ℝ) : ℂ) * Complex.exp (2*(Real.pi : ℂ)*Complex.I*(p : ℂ)*(t : ℂ)) := by
  unfold BalancedShortMajor.primeExp
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  unfold GoldbachBalancedLinear.primeWeight BalancedGoldbach.MajorKernel.phase
  by_cases hp : n.Prime
  · simp only [hp, ↓reduceIte]
    rw [← Complex.exp_nat_mul]
    congr 1
    congr 1
    push_cast
    ring
  · simp only [hp, ↓reduceIte, Complex.ofReal_zero, zero_mul]

/-- Every point of the major set of the module lies on an explicit arc of the statement:
the arc coordinate on the circle is lifted to the line and the numerator is shifted by a
multiple of the denominator. -/
theorem majorSet_subset {H Q : ℕ} {t : ℝ} (ht : t ∈ BalancedShortMajor.majorSet H Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ,
      a.natAbs.Coprime q ∧ |t - (a : ℝ)/(q : ℝ)| ≤ (Q : ℝ)/((q : ℝ)*(H : ℝ)) := by
  obtain ⟨i, hi, hθ⟩ := ht
  obtain ⟨hq, hqQ, _, hcop⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hi
  have hs : ((GoldbachDensityCircle.arcCoordinate i (t : AddCircle (1:ℝ)) +
      GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1:ℝ)) = (t : AddCircle (1:ℝ)) :=
    GoldbachDensityCircle.lift_arcCoordinate i _
  have he : ((t - (GoldbachDensityCircle.arcCoordinate i (t : AddCircle (1:ℝ)) +
      GoldbachDensityCircle.arcCenter i) : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hs, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at he
  obtain ⟨k, hk⟩ := he
  simp only [zsmul_eq_mul, mul_one] at hk
  have hq' : (0:ℝ) < (i.1 : ℝ) := by exact_mod_cast hq
  refine ⟨i.1, hq, hqQ, (i.2 : ℤ) + k * (i.1 : ℤ), ?_, ?_⟩
  · have h1 : Int.gcd ((i.2 : ℤ) + k * (i.1 : ℤ)) (i.1 : ℤ) = Int.gcd (i.2 : ℤ) (i.1 : ℤ) :=
      Int.gcd_add_mul_right_left _ _ _
    have h2 : Int.gcd (i.2 : ℤ) (i.1 : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop
    rw [h2] at h1
    exact h1
  · have e : t - (((i.2 : ℤ) + k * (i.1 : ℤ) : ℤ) : ℝ)/(i.1 : ℝ) =
        GoldbachDensityCircle.arcCoordinate i (t : AddCircle (1:ℝ)) := by
      unfold GoldbachDensityCircle.arcCenter at hk
      push_cast
      field_simp
      field_simp at hk
      linarith
    rw [e]
    exact hθ

/-- The same for the window length `8 h`, with the cast in the form of the statement. -/
theorem majorSet_subset8 {h Q : ℕ} {t : ℝ} (ht : t ∈ BalancedShortMajor.majorSet (8*h) Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ,
      a.natAbs.Coprime q ∧ |t - (a : ℝ)/(q : ℝ)| ≤ (Q : ℝ)/((q : ℝ)*(8*(h : ℝ))) := by
  obtain ⟨q, h1, h2, a, h3, h4⟩ := majorSet_subset ht
  refine ⟨q, h1, h2, a, h3, ?_⟩
  have e : ((8*h : ℕ) : ℝ) = 8*(h : ℝ) := by push_cast; ring
  rw [e] at h4
  exact h4

/-- From the major set of the module to any larger set `A`, and to a sum `S` equal to the prime sum:
the integrand off `A` is at most the integrand off the major set. If the left integrand is not
integrable the integral is zero by convention and the bound is trivial. -/
theorem glue (x h Q : ℕ) (lo hi B : ℝ) (hle : lo ≤ hi) (hB : 0 ≤ B) (A : Set ℝ)
    (hA : ∀ t, t ∈ BalancedShortMajor.majorSet (8*h) Q → t ∈ A) (S : ℝ → ℂ)
    (hS : ∀ t, S t = BalancedShortMajor.primeExp x (8*h) t)
    (hbound : (∫ t in lo..hi, (BalancedShortMajor.majorSet (8*h) Q)ᶜ.indicator
        (fun u => ‖BalancedShortMajor.primeExp x (8*h) u‖^2) t) ≤ B) :
    intervalIntegral (Aᶜ.indicator (fun t => ‖S t‖^2)) lo hi MeasureTheory.volume ≤ B := by
  have hfun : (fun t => ‖S t‖^2) = fun u => ‖BalancedShortMajor.primeExp x (8*h) u‖^2 := by
    funext t; rw [hS t]
  rw [hfun]
  by_cases hint : IntervalIntegrable
      (Aᶜ.indicator (fun u => ‖BalancedShortMajor.primeExp x (8*h) u‖^2)) MeasureTheory.volume lo hi
  · refine le_trans ?_ hbound
    have hPE : Continuous (fun u => BalancedShortMajor.primeExp x (8*h) u) := by
      unfold BalancedShortMajor.primeExp BalancedGoldbach.MajorKernel.phase; fun_prop
    have hF : Continuous (fun u => ‖BalancedShortMajor.primeExp x (8*h) u‖^2) := hPE.norm.pow 2
    have hWm : MeasurableSet (BalancedShortMajor.majorSet (8*h) Q)ᶜ :=
      (BalancedShortMajor.majorSet_measurable (8*h) Q).compl
    have hint2 : IntervalIntegrable ((BalancedShortMajor.majorSet (8*h) Q)ᶜ.indicator
        (fun u => ‖BalancedShortMajor.primeExp x (8*h) u‖^2)) MeasureTheory.volume lo hi :=
      ⟨(hF.intervalIntegrable lo hi).1.indicator hWm, (hF.intervalIntegrable lo hi).2.indicator hWm⟩
    apply intervalIntegral.integral_mono_on hle hint hint2
    intro t _
    apply Set.indicator_le_indicator_of_subset
    · intro u hu hm
      exact hu (hA u hm)
    · intro u
      positivity
  · rw [intervalIntegral.integral_undef hint]
    exact hB

end

end BCE

theorem Conjectures.Goldbach.BlueBalancedShortMinorCellEnergy : (by
  classical
  exact
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      χ.IsPrimitive → 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 →
      z.re = 1/2) →
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ x h K Q : ℕ,
      K^2 ≤ 4*X →
      (X ≤ 4*K^2 ∨
        ((X : ℝ)^(3/10 : ℝ) ≤ (K : ℝ) ∧ (X : ℝ)^(3/4 : ℝ) ≤ 64*(h : ℝ))) →
      3*X ≤ 8*x → 8*(x+8*h) ≤ 5*X →
      (X : ℝ)^(7/10 : ℝ) ≤ (h : ℝ) → 32*(h : ℝ) ≤ (X : ℝ)^(3/4 : ℝ) →
      (X : ℝ)^(1/40 : ℝ) ≤ (Q : ℝ) → (Q : ℝ) ≤ (X : ℝ)^(1/32 : ℝ) →
      let A : Set ℝ := {t | ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ,
        a.natAbs.Coprime q ∧ |t - (a : ℝ)/(q : ℝ)| ≤ (Q : ℝ)/((q : ℝ)*(8*(h : ℝ)))}
      let S := fun t : ℝ => ∑ p ∈ (Finset.Ioc x (x+8*h)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * Complex.exp (2*(Real.pi : ℂ)*Complex.I*(p : ℂ)*(t : ℂ))
      ∀ j < K, intervalIntegral (Aᶜ.indicator (fun t => ‖S t‖^2))
        ((j : ℝ)/(K : ℝ)) (((j : ℝ)+1)/(K : ℝ)) MeasureTheory.volume ≤
          (h : ℝ)*(X : ℝ)^(-(1/50 : ℝ))) := by
  intro _
  obtain ⟨T, hT⟩ := BCE.main
  refine ⟨T, ?_⟩
  intro X hX x h K Q hK hor hx1 hx2 hh1 hh2 hQ1 hQ2 A S j hj
  exact BCE.glue x h Q _ _ _
    (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg K))
    (mul_nonneg (Nat.cast_nonneg h) (Real.rpow_nonneg (Nat.cast_nonneg X) _)) A
    (fun t ht => BCE.majorSet_subset8 ht) S
    (fun t => (BCE.primeExp_eq _ x (8*h) t).symm)
    (hT X hX x h K Q hK hor hx1 hx2 hh1 hh2 hQ1 hQ2 j hj)
