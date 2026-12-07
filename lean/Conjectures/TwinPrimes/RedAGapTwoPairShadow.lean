import Mathlib

/-! The fair-cube concentration and finite averaging toolkit is adapted from the public
Goldbach proof RedTeamALinnikShiftShadow, commit 86bd285db80bad1fdeaaa0e2468568e5dce0fd58. -/

section ShadowPart0
/-!
# Reflecting a prime weight and controlling all its other convolutions

Each nontrivial orbit of reflection about n/2 gets one independent fair bit.
It doubles the weight on one side and removes the other side. The midpoint is
removed. A bounded-differences estimate on the finite cube controls both real
Fourier coordinates at the grid points and every convolution simultaneously.
For the convolution at m, at most as many bits are active as there are ordered
prime pairs. Only the diagonal and the two midpoint terms can bias its mean.
-/

open Finset Real
open scoped BigOperators

namespace LinnikShiftShadow

abbrev Bits := ℕ → Bool

def prepend (b : Bool) (ω : Bits) : Bits
  | 0 => b
  | k+1 => ω k

noncomputable def av : ℕ → (Bits → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | n+1, f => (av n (fun s => f (prepend false s)) +
    av n (fun s => f (prepend true s))) / 2

@[simp] theorem av_const (d : ℕ) (a : ℝ) : av d (fun _ => a) = a := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [av, ih]; ring

theorem av_add (d : ℕ) (f g : Bits → ℝ) :
    av d (fun s => f s + g s) = av d f + av d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih => simp only [av, ih]; ring

theorem av_mul (d : ℕ) (a : ℝ) (f : Bits → ℝ) :
    av d (fun s => a * f s) = a * av d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [av, ih]; ring

theorem av_sum {ι : Type*} (d : ℕ) (S : Finset ι) (f : ι → Bits → ℝ) :
    av d (fun s => ∑ j ∈ S, f j s) = ∑ j ∈ S, av d (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp only [sum_insert ha, av_add, ih]

theorem av_mono (d : ℕ) {f g : Bits → ℝ} (h : ∀ s, f s ≤ g s) :
    av d f ≤ av d g := by
  induction d generalizing f g with
  | zero => exact h _
  | succ d ih =>
    change (_ + _) / 2 ≤ (_ + _) / 2
    exact div_le_div_of_nonneg_right
      (add_le_add (ih fun s => h (prepend false s)) (ih fun s => h (prepend true s))) (by norm_num)

theorem exists_le_av (d : ℕ) (f : Bits → ℝ) : ∃ s, f s ≤ av d f := by
  induction d generalizing f with
  | zero => exact ⟨_, le_rfl⟩
  | succ d ih =>
    obtain ⟨s, hs⟩ := ih (fun s => f (prepend false s))
    obtain ⟨t, ht⟩ := ih (fun s => f (prepend true s))
    by_cases h : av d (fun s => f (prepend false s)) ≤ av d (fun s => f (prepend true s))
    · refine ⟨prepend false s, ?_⟩; simp only [av]; linarith
    · refine ⟨prepend true t, ?_⟩; simp only [av]; linarith

def Osc (d : ℕ) (c : ℕ → ℝ) (f : Bits → ℝ) : Prop :=
  ∀ i < d, ∀ s t : Bits, (∀ j, j ≠ i → s j = t j) → |f s - f t| ≤ c i

theorem osc_tail {d : ℕ} {c : ℕ → ℝ} {f : Bits → ℝ}
    (h : Osc (d+1) c f) (b : Bool) :
    Osc d (fun i => c (i+1)) (fun s => f (prepend b s)) := by
  intro i hi s t e
  apply h (i+1) (by omega)
  intro j hj
  cases j with
  | zero => rfl
  | succ j => exact e j (by omega)

theorem av_head_gap {d : ℕ} {c : ℕ → ℝ} {f : Bits → ℝ}
    (h : Osc (d+1) c f) :
    |av d (fun s => f (prepend true s)) - av d (fun s => f (prepend false s))| ≤ c 0 := by
  have hp (s : Bits) : |f (prepend true s) - f (prepend false s)| ≤ c 0 := by
    apply h 0 (by omega)
    intro j hj
    cases j with
    | zero => contradiction
    | succ j => rfl
  have h1 := av_mono d (f := fun s => f (prepend true s))
    (g := fun s => f (prepend false s) + c 0) (fun s => by linarith [(abs_le.mp (hp s)).2])
  have h2 := av_mono d (f := fun s => f (prepend false s))
    (g := fun s => f (prepend true s) + c 0) (fun s => by linarith [(abs_le.mp (hp s)).1])
  rw [av_add, av_const] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def varBudget (d : ℕ) (c : ℕ → ℝ) := ∑ i ∈ range d, (c i)^2

theorem av_exp_le (d : ℕ) (c : ℕ → ℝ) (f : Bits → ℝ) (h : Osc d c f) (t : ℝ) :
    av d (fun s => exp (t * f s)) ≤ exp (t * av d f + t^2 * varBudget d c / 8) := by
  induction d generalizing f c with
  | zero => simp [av, varBudget]
  | succ d ih =>
    let a := av d (fun s => f (prepend false s))
    let b := av d (fun s => f (prepend true s))
    let v := t^2 * varBudget d (fun i => c (i+1)) / 8
    have h0 := ih _ _ (osc_tail h false)
    have h1 := ih _ _ (osc_tail h true)
    have hsum : av (d+1) (fun s => exp (t * f s)) ≤
        (exp (t*a+v) + exp (t*b+v))/2 := by
      exact div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
    have hg : |b-a| ≤ c 0 := av_head_gap h
    have hg2 : (b-a)^2 ≤ (c 0)^2 := by
      have h' := mul_self_le_mul_self (abs_nonneg (b-a)) hg
      simpa [sq, abs_mul_abs_self] using h'
    have hv : varBudget (d+1) c = varBudget d (fun i => c (i+1)) + (c 0)^2 := by
      simp [varBudget, sum_range_succ']
    have hmid : av (d+1) f = (a+b)/2 := rfl
    calc
      _ ≤ _ := hsum
      _ = exp (t*((a+b)/2)+v) * cosh (t*((a-b)/2)) := by
        rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
        congr 2 <;> congr 1 <;> ring
      _ ≤ exp (t*((a+b)/2)+v) * exp ((t*((a-b)/2))^2/2) :=
        mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add, hmid, hv]
        apply exp_le_exp.mpr
        dsimp [v]
        nlinarith only [mul_le_mul_of_nonneg_left hg2 (sq_nonneg t)]

theorem centered_exp (d : ℕ) (c : ℕ → ℝ) (f : Bits → ℝ) (h : Osc d c f) (t : ℝ) :
    av d (fun s => exp (t * (f s - av d f))) ≤ exp (t^2 * varBudget d c / 8) := by
  have eq (s : Bits) : exp (t * (f s - av d f)) =
      exp (-(t * av d f)) * exp (t * f s) := by rw [← exp_add]; congr 1; ring
  simp_rw [eq]
  rw [av_mul]
  calc
    _ ≤ exp (-(t * av d f)) * exp (t * av d f + t^2 * varBudget d c / 8) :=
      mul_le_mul_of_nonneg_left (av_exp_le d c f h t) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem simultaneously {ι : Type*} (S : Finset ι) (d : ℕ) (F : ι → Bits → ℝ)
    (c : ι → ℕ → ℝ) (B : ι → ℝ) (u : ℝ) (hu : 0 < u)
    (hsize : 2 * (S.card : ℝ) ≤ exp (u^2))
    (hB : ∀ j ∈ S, 0 < B j) (ho : ∀ j ∈ S, Osc d (c j) (F j))
    (hv : ∀ j ∈ S, varBudget d (c j) ≤ (B j)^2) :
    ∃ s, ∀ j ∈ S, |F j s - av d (F j)| ≤ (2*u) * B j := by
  classical
  let val := fun (j : ι) (s : Bits) => u / B j * (F j s - av d (F j))
  let test := fun (j : ι) (s : Bits) => exp (val j s) + exp (-val j s)
  have one (j : ι) (hj : j ∈ S) : av d (test j) ≤ 2 * exp (u^2/8) := by
    have hb := hB j hj
    have he : (u / B j)^2 * varBudget d (c j) ≤ u^2 := by
      have h := mul_le_mul_of_nonneg_left (hv j hj) (sq_nonneg (u/B j))
      calc _ ≤ _ := h
           _ = u^2 := by field_simp
    have p := centered_exp d (c j) (F j) (ho j hj) (u / B j)
    have m := centered_exp d (c j) (F j) (ho j hj) (-(u / B j))
    simp only [neg_mul, neg_sq] at m
    have e : exp ((u/B j)^2 * varBudget d (c j)/8) ≤ exp (u^2/8) :=
      exp_le_exp.mpr (by linarith)
    dsimp only [test, val]
    rw [av_add]
    linarith [p.trans e, m.trans e]
  obtain ⟨s, hs⟩ := exists_le_av d (fun s => ∑ j ∈ S, test j s)
  rw [av_sum] at hs
  have sumBound : (∑ j ∈ S, test j s) ≤ exp (2*u^2) := by
    calc
      _ ≤ ∑ j ∈ S, av d (test j) := hs
      _ ≤ ∑ _j ∈ S, 2 * exp (u^2/8) := sum_le_sum one
      _ = (2*(S.card:ℝ))*exp (u^2/8) := by simp; ring
      _ ≤ exp (u^2) * exp (u^2/8) := mul_le_mul_of_nonneg_right hsize (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg u]
  refine ⟨s, fun j hj => ?_⟩
  have ind : test j s ≤ ∑ i ∈ S, test i s :=
    single_le_sum (fun i _ => add_nonneg (exp_pos _).le (exp_pos _).le) hj
  have both := ind.trans sumBound
  change exp (val j s) + exp (-val j s) ≤ _ at both
  have p : val j s ≤ 2*u^2 := exp_le_exp.mp (by linarith [exp_pos (-val j s)])
  have m : -val j s ≤ 2*u^2 := exp_le_exp.mp (by linarith [exp_pos (val j s)])
  have ht : 0 < u/B j := div_pos hu (hB j hj)
  have he : u/B j * ((2*u)*B j) = 2*u^2 := by field_simp [(hB j hj).ne']
  apply abs_le.mpr
  dsimp only [val] at p m
  constructor
  · apply le_of_mul_le_mul_left (a := u/B j) _ ht
    rw [mul_neg, he]; linarith
  · apply le_of_mul_le_mul_left (a := u/B j) _ ht
    rw [he]; exact p

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

theorem av_bit (d i : ℕ) (hi : i < d) (f : Bool → ℝ) :
    av d (fun s => f (s i)) = (f false + f true)/2 := by
  induction d generalizing i f with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => simp [av, prepend]
    | succ i =>
      change (av d (fun s => f (s i)) + av d (fun s => f (s i)))/2 = _
      rw [ih i (by omega)]; ring

theorem av_bits (d i j : ℕ) (hi : i < d) (hj : j < d) (hne : i ≠ j) (f : Bool → Bool → ℝ) :
    av d (fun s => f (s i) (s j)) =
      ((f false false + f false true) + (f true false + f true true))/4 := by
  induction d generalizing i j with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j =>
        change (av d (fun s => f false (s j)) + av d (fun s => f true (s j)))/2 = _
        rw [av_bit d j (by omega), av_bit d j (by omega)]; ring
    | succ i =>
      cases j with
      | zero =>
        change (av d (fun s => f (s i) false) + av d (fun s => f (s i) true))/2 = _
        rw [av_bit d i (by omega) (fun b => f b false), av_bit d i (by omega) (fun b => f b true)]
        ring
      | succ j =>
        change (av d (fun s => f (s i) (s j)) + av d (fun s => f (s i) (s j)))/2 = _
        rw [ih i j (by omega) (by omega) (by omega)]; ring

noncomputable def w (n k : ℕ) : ℝ := if k ≤ n ∧ k.Prime then log k else 0
def orb (n k : ℕ) := min k (n-k)
def side (n k : ℕ) := decide (2*k < n)
noncomputable def base (n k : ℕ) : ℝ := if 2*k = n then 0 else w n k
def factor (b a : Bool) : ℝ := if b = a then 2 else 0
noncomputable def h (n : ℕ) (s : Bits) (k : ℕ) := base n k * factor (s (orb n k)) (side n k)

theorem w_bounds {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 ≤ w n k ∧ w n k ≤ log n := by
  have hln : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  unfold w
  split_ifs with hk
  · exact ⟨log_nonneg (by exact_mod_cast hk.2.one_le),
      log_le_log (by exact_mod_cast hk.2.pos) (by exact_mod_cast hk.1)⟩
  · exact ⟨le_rfl, hln⟩

theorem base_bounds {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 ≤ base n k ∧ base n k ≤ w n k := by
  unfold base
  split_ifs <;> simp [w_bounds hn k |>.1]

theorem h_bounds {n : ℕ} (hn : 1 ≤ n) (s : Bits) (k : ℕ) :
    0 ≤ h n s k ∧ h n s k ≤ 2 * w n k := by
  unfold h factor
  split_ifs <;> obtain ⟨hb, hw⟩ := base_bounds hn k <;> constructor <;> nlinarith [(w_bounds hn k).1]

theorem orb_le (n k : ℕ) : orb n k ≤ n := (min_le_right _ _).trans (Nat.sub_le _ _)

theorem orbit_eq {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    orb n k = orb n l ↔ k = l ∨ k+l=n := by unfold orb; omega

theorem factor_mean (a : Bool) : (factor false a + factor true a)/2 = 1 := by
  cases a <;> norm_num [factor]

theorem av_h (n k : ℕ) : av (n+1) (fun s => h n s k) = base n k := by
  unfold h
  rw [av_mul, av_bit (n+1) (orb n k) (by have := orb_le n k; omega)
    (fun b => factor b (side n k)), factor_mean, mul_one]

theorem av_hh {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k ≠ l) (hr : k+l ≠ n) :
    av (n+1) (fun s => h n s k * h n s l) = base n k * base n l := by
  have ho : orb n k ≠ orb n l := fun e => ((orbit_eq hk hl).mp e).elim hkl hr
  have e (s : Bits) : h n s k * h n s l = (base n k * base n l) *
      (factor (s (orb n k)) (side n k) * factor (s (orb n l)) (side n l)) := by
    unfold h; ring
  simp_rw [e]
  rw [av_mul, av_bits (n+1) (orb n k) (orb n l) (Nat.lt_succ_of_le (orb_le _ _))
    (Nat.lt_succ_of_le (orb_le _ _)) ho (fun b c => factor b (side n k) * factor c (side n l))]
  cases side n k <;> cases side n l <;> norm_num [factor]

theorem killed (n : ℕ) (s : Bits) (k : ℕ) (hk : k ≤ n) :
    h n s k * h n s (n-k) = 0 := by
  have oo : orb n (n-k) = orb n k := (orbit_eq (Nat.sub_le _ _) hk).2 (Or.inr (by omega))
  by_cases mid : 2*k=n
  · simp [h, base, mid]
  · unfold h factor
    rw [oo]
    cases v : s (orb n k) <;> by_cases lt : 2*k < n <;>
      simp [side, lt, show (2*(n-k)<n) ↔ ¬(2*k<n) by omega]

theorem sum_diff_bound {ι : Type*} [DecidableEq ι] (S D : Finset ι) (f g : ι → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hb : ∀ k ∈ S, |f k - g k| ≤ L)
    (hz : ∀ k ∈ S, k ∉ D → f k = g k) :
    |∑ k ∈ S, f k - ∑ k ∈ S, g k| ≤ (D.card:ℝ) * L := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ S, |f k-g k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S, if k ∈ D then L else 0 := by
      apply sum_le_sum
      intro k hk
      by_cases e : k ∈ D
      · simpa [e] using hb k hk
      · simp [e, hz k hk e]
    _ = ((S.filter (· ∈ D)).card:ℝ) * L := by rw [← sum_filter]; simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hL
      exact_mod_cast card_le_card (show S.filter (· ∈ D) ⊆ D from fun k hk => (mem_filter.mp hk).2)

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

def pairs (n m : ℕ) : Finset ℕ :=
  (range (m+1)).filter (fun k => k ≤ n ∧ m-k ≤ n ∧ k.Prime ∧ (m-k).Prime)

def indices (n m : ℕ) := (pairs n m).image (orb n)

noncomputable def repl (n m : ℕ) (s : Bits) := ∑ k ∈ pairs n m, h n s k * h n s (m-k)
noncomputable def orig (n m : ℕ) := ∑ k ∈ pairs n m, w n k * w n (m-k)

theorem pair_facts {n m k : ℕ} (hk : k ∈ pairs n m) :
    k ≤ m ∧ k ≤ n ∧ m-k ≤ n := by
  obtain ⟨ha, hb⟩ := mem_filter.mp hk
  exact ⟨by simpa using ha, hb.1, hb.2.1⟩

theorem paired {n m k : ℕ} (hk : k ∈ pairs n m) : m-k ∈ pairs n m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_filter.mp hk
  have hkm : k ≤ m := by simpa using h1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), h3, by simpa [Nat.sub_sub_self hkm] using h2,
    h5, by simpa [Nat.sub_sub_self hkm] using h4⟩

theorem unfiltered (n m : ℕ) (v : ℕ → ℝ) (hv : ∀ k, ¬ (k ≤ n ∧ k.Prime) → v k = 0) :
    (∑ k ∈ range (m+1), v k * v (m-k)) = ∑ k ∈ pairs n m, v k * v (m-k) := by
  classical
  symm
  apply sum_subset (filter_subset _ _)
  intro k hk hn
  by_cases e : k ≤ n ∧ k.Prime
  · have hl : ¬ (m-k ≤ n ∧ (m-k).Prime) := fun l =>
        hn (mem_filter.mpr ⟨hk, e.1, l.1, e.2, l.2⟩)
    simp [hv _ hl]
  · simp [hv _ e]

theorem av_prod_bounds {n : ℕ} (hn : 1 ≤ n) (k l : ℕ) :
    0 ≤ av (n+1) (fun s => h n s k * h n s l) ∧
    av (n+1) (fun s => h n s k * h n s l) ≤ 4 * (log n)^2 := by
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have bound (s : Bits) (j : ℕ) : h n s j ≤ 2 * log n := by
    linarith [(h_bounds hn s j).2, (w_bounds hn j).2]
  constructor
  · simpa using (av_mono (n+1) (f := fun _ => 0) (g := fun s => h n s k * h n s l)
      fun s => mul_nonneg (h_bounds hn s k).1 (h_bounds hn s l).1)
  · apply le_trans _ (av_const (n+1) (4*(log n)^2)).le
    exact (av_mono (n+1) (f := fun s => h n s k * h n s l)
      (g := fun _ => 4 * (log n)^2) fun s => by
        calc
          _ ≤ (2*log n)*(2*log n) := mul_le_mul (bound s k) (bound s l) (h_bounds hn s l).1 (by positivity)
          _ = _ := by ring)

theorem repl_bias {n m : ℕ} (hn : 1 ≤ n) (hm : m ≠ n) :
    |av (n+1) (repl n m) - orig n m| ≤ 12*(log n)^2 := by
  classical
  unfold repl orig
  rw [av_sum]
  let D : Finset ℕ := {n/2, m-(n/2), m/2}
  have card : D.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  have hln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have q := sum_diff_bound (pairs n m) D
    (fun k => av (n+1) (fun s => h n s k*h n s (m-k))) (fun k => w n k*w n (m-k))
    (4*(log n)^2) (by positivity) (fun k _ => by
      have aa := av_prod_bounds hn k (m-k)
      have wp := mul_nonneg (w_bounds hn k).1 (w_bounds hn (m-k)).1
      have wu := mul_le_mul (w_bounds hn k).2 (w_bounds hn (m-k)).2 (w_bounds hn (m-k)).1 hln
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (log n)], by linarith⟩) (fun k hk hd => by
        obtain ⟨km, kn, ln⟩ := pair_facts hk
        simp only [D, mem_insert, mem_singleton, not_or] at hd
        rw [av_hh kn ln (by omega) (by omega)]
        simp only [base, ite_eq_right (show 2*k≠n by omega), ite_eq_right (show 2*(m-k)≠n by omega)])
  have hc : (D.card:ℝ) ≤ 3 := by exact_mod_cast card
  exact q.trans (by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (log n))])

noncomputable def pairOsc (n m i : ℕ) : ℝ := if i ∈ indices n m then 16*(log n)^2 else 0

theorem repl_osc {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : Osc (n+1) (pairOsc n m) (repl n m) := by
  classical
  intro i hi s t eq
  have hln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have unch {k : ℕ} (hk : orb n k ≠ i) : h n s k = h n t k := by simp [h,eq _ hk]
  by_cases act : i ∈ indices n m
  · rw [pairOsc, ite_eq_left act]
    let D : Finset ℕ := {i, n-i, m-i, m-(n-i)}
    have card : D.card ≤ 4 := (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
    have prodBounds (s : Bits) (k : ℕ) :
        0 ≤ h n s k*h n s (m-k) ∧ h n s k*h n s (m-k) ≤ 4*(log n)^2 := by
      have a (j : ℕ) : h n s j ≤ 2*log n := by linarith [(h_bounds hn s j).2, (w_bounds hn j).2]
      refine ⟨mul_nonneg (h_bounds hn s k).1 (h_bounds hn s _).1, ?_⟩
      calc _ ≤ (2*log n)*(2*log n) := mul_le_mul (a _) (a _) (h_bounds hn s _).1 (by positivity)
           _ = _ := by ring
    have q := sum_diff_bound (pairs n m) D (fun k => h n s k*h n s (m-k))
      (fun k => h n t k*h n t (m-k)) (4*(log n)^2) (by positivity) (fun k _ => by
        obtain ⟨sl,su⟩ := prodBounds s k
        obtain ⟨tl,tu⟩ := prodBounds t k
        exact abs_le.mpr ⟨by linarith,by linarith⟩) (fun k hk hd => by
          obtain ⟨km,kn,ln⟩ := pair_facts hk
          simp only [D, mem_insert, mem_singleton, not_or] at hd
          rw [unch (k:=k) (by unfold orb; omega), unch (k:=m-k) (by unfold orb; omega)])
    have hc : (D.card:ℝ) ≤ 4 := by exact_mod_cast card
    exact q.trans (by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (log n))])
  · have ee {k : ℕ} (hk : k ∈ pairs n m) : orb n k ≠ i := fun e =>
        act (mem_image.mpr ⟨k,hk,e⟩)
    have same : repl n m s = repl n m t := by
      apply sum_congr rfl
      intro k hk
      rw [unch (ee hk), unch (ee (paired hk))]
    rw [same, sub_self, abs_zero, pairOsc, ite_eq_right act]

theorem repl_var (n m : ℕ) : varBudget (n+1) (pairOsc n m) ≤
    (16*(log n)^2 * sqrt ((pairs n m).card + 1:ℝ))^2 := by
  classical
  have hc : ((range (n+1)).filter (· ∈ indices n m)).card ≤ (pairs n m).card :=
    (card_le_card (show (range (n+1)).filter (· ∈ indices n m) ⊆ indices n m from
      fun k hk => (mem_filter.mp hk).2)).trans card_image_le
  have hcR : ((((range (n+1)).filter (· ∈ indices n m)).card:ℕ):ℝ) ≤ (pairs n m).card := by exact_mod_cast hc
  have sqr := Real.sq_sqrt (show 0 ≤ ((pairs n m).card:ℝ)+1 by positivity)
  unfold varBudget pairOsc
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, sum_const, nsmul_eq_mul, mul_pow, sqr]
  nlinarith only [mul_le_mul_of_nonneg_right hcR (sq_nonneg (16*(log n)^2)), sq_nonneg (16*(log n)^2)]

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

noncomputable def linear (n : ℕ) (a : ℕ → ℝ) (s : Bits) :=
  ∑ k ∈ range (n+1), h n s k * a k

noncomputable def linearOrig (n : ℕ) (a : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), w n k * a k

theorem av_linear (n : ℕ) (a : ℕ → ℝ) :
    av (n+1) (linear n a) = ∑ k ∈ range (n+1), base n k * a k := by
  unfold linear
  rw [av_sum]
  apply sum_congr rfl
  intro k hk
  calc
    _ = av (n+1) (fun s => a k * h n s k) := by congr 1; funext s; ring
    _ = a k * base n k := (av_mul (n+1) (a k) (fun s => h n s k)).trans (by rw [av_h])
    _ = _ := mul_comm _ _

theorem base_gap {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : |base n k - w n k| ≤ log n := by
  have hb := base_bounds hn k
  have hw := w_bounds hn k
  rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
  linarith

theorem linear_bias {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) :
    |av (n+1) (linear n a) - linearOrig n a| ≤ log n := by
  rw [av_linear, linearOrig]
  have hln : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have q := sum_diff_bound (range (n+1)) {n/2} (fun k => base n k * a k)
    (fun k => w n k * a k) (log n) hln (fun k _ => by
      rw [← sub_mul, abs_mul]
      simpa using mul_le_mul (base_gap hn k) (ha k) (abs_nonneg _) hln) (fun k _ hk => by
      have ne : 2*k ≠ n := by simp only [mem_singleton] at hk; omega
      simp [base, ne])
  simpa using q

theorem linear_osc {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) :
    Osc (n+1) (fun _ => 4*log n) (linear n a) := by
  classical
  intro i hi s t eq
  have hln : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  let D : Finset ℕ := {i, n-i}
  have card : D.card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have q := sum_diff_bound (range (n+1)) D (fun k => h n s k*a k)
    (fun k => h n t k*a k) (2*log n) (by positivity) (fun k _ => by
      have hs := h_bounds hn s k
      have ht := h_bounds hn t k
      have hw := (w_bounds hn k).2
      have ab : |h n s k - h n t k| ≤ 2*log n := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sub_mul, abs_mul]
      simpa using mul_le_mul ab (ha k) (abs_nonneg _) (by positivity)) (fun k hk hkD => by
      have hk' : k ≤ n := by simpa using hk
      have hnq : orb n k ≠ i := by
        simp only [D, mem_insert, mem_singleton, not_or] at hkD
        unfold orb; omega
      simp only [h, eq _ hnq])
  have cardR : (D.card : ℝ) ≤ 2 := by exact_mod_cast card
  exact q.trans (by nlinarith [mul_le_mul_of_nonneg_right cardR hln])

theorem linear_var {n : ℕ} (hn : 1 ≤ n) :
    varBudget (n+1) (fun _ => 4*log n) ≤ (4*log n*sqrt (n+1:ℕ))^2 := by
  have sqr := Real.sq_sqrt (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)
  simp only [varBudget, sum_const, card_range, nsmul_eq_mul, mul_pow, sqr]
  exact le_of_eq (by ring)

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2*Real.pi*x : ℝ) * Complex.I)

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem phase_int (a : ℤ) : phase a = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I a using 1
  congr 1; push_cast; ring

theorem phase_fract (k : ℕ) (t : ℝ) : phase (k*t) = phase (k*Int.fract t) := by
  have e : (k:ℝ)*t = (((k:ℤ)*⌊t⌋:ℤ):ℝ) + k*Int.fract t := by
    push_cast
    rw [← mul_add, Int.floor_add_fract]
  rw [e, phase_add, phase_int, one_mul]

theorem phase_sub_norm (x y : ℝ) : ‖phase x - phase y‖ ≤ (2*Real.pi) * |x-y| := by
  have e : phase x - phase y = phase y * (phase (x-y) - 1) := by
    rw [mul_sub, ← phase_add, mul_one]; congr 2; ring
  rw [e, norm_mul, phase_norm, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (2*Real.pi)*(x-y))
  simpa only [phase, mul_comm Complex.I, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)] using h

noncomputable def fourier (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ range (n+1), (a k:ℂ)*phase ((k:ℝ)*t)

theorem fourier_fract (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : fourier n a t = fourier n a (Int.fract t) := by
  unfold fourier
  exact sum_congr rfl fun k hk => congrArg _ (phase_fract k t)

noncomputable def grid (n j : ℕ) : ℝ := j/(n:ℝ)^2

theorem near_grid {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∃ j ∈ range (n^2), |Int.fract t - grid n j| ≤ 1/(n:ℝ)^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let v := Int.fract t * (n:ℝ)^2
  have v0 : 0 ≤ v := mul_nonneg (Int.fract_nonneg _) (sq_nonneg _)
  have vlt : v < (n:ℝ)^2 := by
    dsimp [v]; simpa only [one_mul] using
      mul_lt_mul_of_pos_right (Int.fract_lt_one t) (sq_pos_of_pos hn')
  refine ⟨⌊v⌋₊, mem_range.mpr ((Nat.floor_lt (by positivity)).mpr (by exact_mod_cast vlt)), ?_⟩
  have low := Nat.floor_le v0
  have high := Nat.lt_floor_add_one v
  dsimp [v] at low high
  unfold grid
  have hp : 0 < (n:ℝ)^2 := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr low))]
  field_simp
  linarith

theorem fourier_lipschitz {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ log n)
    (t u : ℝ) (gap : |t-u| ≤ 1/(n:ℝ)^2) : ‖fourier n a t - fourier n a u‖ ≤ 16*log n := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ log n := log_nonneg h1
  unfold fourier
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range (n+1), ‖(a k:ℂ)*phase (k*t) - (a k:ℂ)*phase (k*u)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n+1), (log n)*((2*Real.pi)*((n:ℝ)*(1/(n:ℝ)^2))) := by
      apply sum_le_sum
      intro k hk
      have kn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by simpa using hk)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul (ha k) _ (norm_nonneg _) hl
      apply (phase_sub_norm _ _).trans
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul kn gap (abs_nonneg _) hpos.le) (by positivity)
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have q : ((n:ℝ)+1)*(log n*((2*Real.pi)*((n:ℝ)*(1/(n:ℝ)^2)))) =
          (((n:ℝ)+1)/n) * (2*Real.pi) * log n := by field_simp
      rw [q]
      have rat : ((n:ℝ)+1)/n ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
      have p : ((n:ℝ)+1)/n * (2*Real.pi) ≤ 16 := by
        calc _ ≤ 2*(2*Real.pi) := mul_le_mul_of_nonneg_right rat (by positivity)
             _ ≤ 16 := by linarith [Real.pi_lt_four]
      exact mul_le_mul_of_nonneg_right p hl

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

abbrev Observation := ℕ ⊕ (ℕ × Bool)

def observations (n : ℕ) : Finset Observation :=
  (range (2*n+1)).disjSum ((range (n^2)) ×ˢ (univ : Finset Bool))

noncomputable def coord (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re
noncomputable def row (n j : ℕ) (b : Bool) (k : ℕ) : ℝ := coord b (phase (k * grid n j))

theorem row_bound (n j : ℕ) (b : Bool) (k : ℕ) : |row n j b k| ≤ 1 := by
  cases b with
  | false => exact (Complex.abs_re_le_norm _).trans_eq (phase_norm _)
  | true => exact (Complex.abs_im_le_norm _).trans_eq (phase_norm _)

noncomputable def obs (n : ℕ) : Observation → Bits → ℝ
  | .inl m => repl n m
  | .inr (j,b) => linear n (row n j b)

noncomputable def oscBound (n : ℕ) : Observation → ℕ → ℝ
  | .inl m => pairOsc n m
  | .inr _ => fun _ => 4*log n

noncomputable def scale (n : ℕ) : Observation → ℝ
  | .inl m => 16*(log n)^2 * sqrt ((pairs n m).card + 1:ℝ)
  | .inr _ => 4*log n * sqrt (n+1:ℕ)

theorem log_large {n : ℕ} (hn : 16 ≤ n) : 1 ≤ log n :=
  (le_log_iff_exp_le (by exact_mod_cast (show 0<n by omega))).2
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3≤n by omega)))

theorem sample {n : ℕ} (hn : 16 ≤ n) : ∃ s, ∀ i ∈ observations n,
    |obs n i s - av (n+1) (obs n i)| ≤ (4*sqrt (log n)) * scale n i := by
  have h1 : 1 ≤ n := by omega
  have hpos : 0 < log (n:ℝ) := by linarith [log_large hn]
  have hnR : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hcard : (observations n).card = (2*n+1) + n^2*2 := by
    simp [observations]
  have sm : 2*((observations n).card:ℝ) ≤ exp ((2*sqrt (log n))^2) := by
    rw [mul_pow, sq_sqrt hpos.le]
    have ec : exp ((2:ℝ)^2 * log n) = (n:ℝ)^4 := by
      rw [show (2:ℝ)^2 = (4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [ec, hcard]
    push_cast
    have s2 : (4:ℝ)*n ≤ (n:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (show (0:ℝ) ≤ n by positivity)]
    nlinarith [sq_nonneg ((n:ℝ)^2 - 5), sq_nonneg ((n:ℝ)-1)]
  obtain ⟨s,hs⟩ := simultaneously (observations n) (n+1) (obs n) (oscBound n) (scale n)
    (2*sqrt (log n)) (by positivity) sm (fun i _ => by
      rcases i with m | ⟨j,b⟩ <;> dsimp [scale] <;> positivity) (fun i _ => by
      rcases i with m | ⟨j,b⟩
      · exact repl_osc h1 m
      · exact linear_osc h1 _ (row_bound n j b)) (fun i _ => by
      rcases i with m | ⟨j,b⟩
      · exact repl_var n m
      · exact linear_var h1)
  exact ⟨s, fun i hi => (hs i hi).trans_eq (by ring)⟩

theorem sqrt_succ_bound {a : ℝ} (ha : 1 ≤ a) : sqrt (a+1) ≤ 2*sqrt a := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (by linarith)]
  linarith

theorem log_scale {n : ℕ} (hn : 16 ≤ n) : log n ≤ sqrt n * (log n)^2 := by
  have hL := log_large hn
  have hN : 1 ≤ sqrt (n:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ log (n:ℝ) by linarith),
    mul_nonneg (sub_nonneg.mpr hN) (sq_nonneg (log (n:ℝ)))]

theorem lin_size {n : ℕ} (hn : 16 ≤ n) :
    (4*sqrt (log n))*(4*log n*sqrt (n+1:ℕ)) ≤ 32*sqrt n*(log n)^2 := by
  have hl := log_large hn
  have hlog : sqrt (log n) ≤ log n := sqrt_le_iff.mpr
    ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤log (n:ℝ) by linarith)]⟩
  have hs : sqrt (n+1:ℕ) ≤ 2*sqrt (n:ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      sqrt_succ_bound (a:=(n:ℝ)) (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ ≤ (4*log n)*(4*log n*(2*sqrt (n:ℝ))) := by gcongr
    _ = _ := by ring

theorem conv_size {n K : ℕ} (hn : 16 ≤ n) (hK : 0 < K) :
    (4*sqrt (log n))*(16*(log n)^2*sqrt ((K:ℝ)+1)) + 12*(log n)^2 ≤
      256*(log n)^2*(1+sqrt ((K:ℝ)*log n)) := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hS := sqrt_succ_bound hk
  have hl := log_large hn
  have z : 0 ≤ log n := by linarith
  rw [sqrt_mul (by positivity : (0:ℝ)≤K)]
  calc
    _ ≤ (4*sqrt (log n))*(16*(log n)^2*(2*sqrt (K:ℝ))) + 12*(log n)^2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (log n)) (mul_nonneg (sqrt_nonneg (K:ℝ)) (sqrt_nonneg (log n))),
                           sq_nonneg (log n)]

theorem grid_coord (n j : ℕ) (b : Bool) (s : Bits) :
    coord b (fourier n (fun k => h n s k - w n k) (grid n j)) =
    linear n (row n j b) s - linearOrig n (row n j b) := by
  cases b <;> simp only [coord, Bool.false_eq_true, ite_false, ite_true, fourier, linear, linearOrig,
    row, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, sub_mul, sum_sub_distrib]

theorem result {n : ℕ} (hn : 16 ≤ n) : ∃ s : Bits,
    (∀ t : ℝ, ‖fourier n (fun k => h n s k - w n k) t‖ ≤ 256*sqrt n*(log n)^2) ∧
    ∀ m ≤ 2*n, m ≠ n → |repl n m s - orig n m| ≤
      256*(log n)^2*(1+sqrt ((pairs n m).card * log n)) := by
  have h1 : 1 ≤ n := by omega
  obtain ⟨s,hs⟩ := sample hn
  refine ⟨s, ?_, ?_⟩
  · intro t
    obtain ⟨j,hj,hclose⟩ := near_grid h1 t
    let f := fun k => h n s k - w n k
    have hb (k : ℕ) : |f k| ≤ log n := by
      dsimp [f]
      exact abs_le.mpr ⟨by linarith [(h_bounds h1 s k).1,(w_bounds h1 k).2],
                         by linarith [(h_bounds h1 s k).2,(w_bounds h1 k).2]⟩
    have point (b : Bool) : |coord b (fourier n f (grid n j))| ≤ 33*sqrt n*(log n)^2 := by
      rw [grid_coord]
      have hmem : Sum.inr (j,b) ∈ observations n := by simp [observations,hj]
      have hh := hs (.inr (j,b)) hmem
      change |linear n (row n j b) s - av (n+1) (linear n (row n j b))| ≤ _ at hh
      have sz := (show _ ≤ _ from hh.trans (lin_size hn))
      have lb := linear_bias h1 _ (row_bound n j b)
      have tr := abs_sub_le (linear n (row n j b) s) (av (n+1) (linear n (row n j b))) (linearOrig n (row n j b))
      linarith [log_scale hn]
    have re := point false
    have im := point true
    change |(fourier n f (grid n j)).re| ≤ _ at re
    change |(fourier n f (grid n j)).im| ≤ _ at im
    have d := fourier_lipschitz h1 f hb (Int.fract t) (grid n j) hclose
    have tri := norm_add_le (fourier n f (Int.fract t)-fourier n f (grid n j)) (fourier n f (grid n j))
    rw [sub_add_cancel] at tri
    rw [fourier_fract]
    linarith [Complex.norm_le_abs_re_add_abs_im (fourier n f (grid n j)),log_scale hn,
      mul_nonneg (sqrt_nonneg (n:ℝ)) (sq_nonneg (log (n:ℝ)))]
  · intro m hm hmn
    by_cases hp : 0 < (pairs n m).card
    · have mem : Sum.inl m ∈ observations n := inl_mem_disjSum.mpr (mem_range.mpr (by omega))
      have hh := hs (.inl m) mem
      change |repl n m s - av (n+1) (repl n m)| ≤ _ at hh
      have tr := abs_sub_le (repl n m s) (av (n+1) (repl n m)) (orig n m)
      exact tr.trans ((add_le_add hh (repl_bias h1 hmn)).trans (conv_size hn hp))
    · have empty : pairs n m = ∅ := card_eq_zero.mp (by omega)
      simp [repl,orig,empty]
      positivity

end LinnikShiftShadow
end ShadowPart0

section ShadowPart1
namespace GoldbachLocal.TwinMask

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

/-- Extend an assignment on the first `m` positions by `false`. -/
def extend {m : ℕ} (v : Fin m → Bool) (n : ℕ) : Bool :=
  if h : n < m then v ⟨n, h⟩ else false

theorem prefix_closed (m : ℕ) (G : (ℕ → Bool) → Prop)
    (hLocal : ∀ f g, (∀ j < m, f j = g j) → (G f ↔ G g)) :
    IsClosed {f | G f} := by
  let restr (f : ℕ → Bool) (j : Fin m) := f j.val
  have hcont : Continuous restr := continuous_pi (fun j => continuous_apply j.val)
  have he : {f | G f} = restr ⁻¹' {v | G (extend v)} := by
    ext f
    have hp : ∀ j < m, f j = extend (restr f) j := by
      intro j hj
      simp [extend, restr, hj]
    exact hLocal f (extend (restr f)) hp
  rw [he]
  exact IsClosed.preimage hcont (isClosed_discrete _)

/-- Finite intersection property for the cylinders of a single infinite Boolean mask. -/
theorem common_mask_of_finite_stages {ι : Type*}
    (length : ι → ℕ) (Good : ι → (ℕ → Bool) → Prop)
    (hLocal : ∀ i f g, (∀ j < length i, f j = g j) → (Good i f ↔ Good i g))
    (hFin : ∀ s : Finset ι, ∃ f, ∀ i ∈ s, Good i f) :
    ∃ f, ∀ i, Good i f := by
  classical
  let C (i : ι) : Set (ℕ → Bool) := {f | Good i f}
  have hC : ∀ i, IsClosed (C i) := fun i => prefix_closed (length i) (Good i) (hLocal i)
  obtain ⟨f, -, hf⟩ :=
    isCompact_univ.inter_iInter_nonempty C hC (fun s => by
      obtain ⟨f, hf⟩ := hFin s
      exact ⟨f, Set.mem_univ f, Set.mem_iInter.mpr
        (fun i => Set.mem_iInter.mpr (fun hi => hf i hi))⟩)
  exact ⟨f, fun i => Set.mem_iInter.mp hf i⟩

/-- It is enough that every bounded initial segment of stages admits one common mask. -/
theorem common_mask_of_bounded_stages
    (length : ℕ → ℕ) (Good : ℕ → (ℕ → Bool) → Prop)
    (hLocal : ∀ i f g, (∀ j < length i, f j = g j) → (Good i f ↔ Good i g))
    (hFin : ∀ T : ℕ, ∃ f, ∀ i ≤ T, Good i f) :
    ∃ f, ∀ i, Good i f := by
  apply common_mask_of_finite_stages length Good hLocal
  intro s
  obtain ⟨f, hf⟩ := hFin (s.sup id)
  exact ⟨f, fun i hi => hf i (Finset.le_sup (f := id) hi)⟩

/-- The finite masks can be genuinely finite objects (not preselected infinite masks). -/
theorem common_mask_of_prefix_masks
    (length : ℕ → ℕ) (Good : ℕ → (ℕ → Bool) → Prop)
    (hLocal : ∀ i f g, (∀ j < length i, f j = g j) → (Good i f ↔ Good i g))
    (hFin : ∀ T : ℕ, ∃ v : Fin (length T) → Bool, ∀ i ≤ T, Good i (extend v)) :
    ∃ f, ∀ i, Good i f := by
  apply common_mask_of_bounded_stages length Good hLocal
  intro T
  obtain ⟨v, hv⟩ := hFin T
  exact ⟨extend v, hv⟩


end GoldbachLocal.TwinMask
end ShadowPart1

section ShadowPart2
open Finset Real
open scoped BigOperators
open LinnikShiftShadow

namespace GoldbachOffline.TwinCubeUnion

/-- The function reads no bit outside the indicated initial segment. -/
def PrefixSupported {α : Type*} (m : ℕ) (f : Bits → α) : Prop :=
  ∀ s t, (∀ i < m, s i = t i) → f s = f t

theorem PrefixSupported.prepend {α : Type*} {m : ℕ} {f : Bits → α}
    (hf : PrefixSupported (m+1) f) (b : Bool) :
    PrefixSupported m (fun s => f (LinnikShiftShadow.prepend b s)) := by
  intro s t h
  apply hf
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

/-- Padding the fair cube with more independent bits does not alter this average. -/
theorem av_eq_prefix (m d : ℕ) (hmd : m ≤ d) (f : Bits → ℝ)
    (hf : PrefixSupported m f) : av d f = av m f := by
  induction m generalizing d f with
  | zero =>
    have he : f = fun _ => f (fun _ => false) := by
      funext s
      exact hf s _ (fun i hi => by omega)
    conv_lhs => rw [he, av_const]
    rfl
  | succ m ih =>
    cases d with
    | zero => omega
    | succ d =>
      have hm : m ≤ d := by omega
      change (av d (fun s => f (prepend false s)) + av d (fun s => f (prepend true s)))/2 =
        (av m (fun s => f (prepend false s)) + av m (fun s => f (prepend true s)))/2
      rw [ih d hm _ (hf.prepend false), ih d hm _ (hf.prepend true)]

/-- Set the appended coordinates' oscillation budgets to zero. -/
def padOsc (m : ℕ) (c : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if i < m then c i else 0

theorem osc_pad (m d : ℕ) (c : ℕ → ℝ) (f : Bits → ℝ)
    (hf : PrefixSupported m f) (ho : Osc m c f) : Osc d (padOsc m c) f := by
  intro i _ s t he
  by_cases hi : i < m
  · simpa only [padOsc, if_pos hi] using ho i hi s t he
  · have heq := hf s t (fun j hj => he j (by omega))
    simp [padOsc, hi, heq]

theorem varBudget_pad (m d : ℕ) (hmd : m ≤ d) (c : ℕ → ℝ) :
    varBudget d (padOsc m c) = varBudget m c := by
  have hfilter : (range d).filter (fun i => i < m) = range m := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  unfold varBudget
  rw [← hfilter, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < m <;> simp [padOsc, hi]

/-- Simultaneous bounded-difference inequalities with per-row thresholds.
The exponential budget is accumulated with its row-specific normalization. -/
theorem simultaneously_variable {ι : Type*} (S : Finset ι) (d : ℕ)
    (F : ι → Bits → ℝ) (c : ι → ℕ → ℝ) (B u : ι → ℝ)
    (hu : ∀ j ∈ S, 0 < u j)
    (hbudget : (∑ j ∈ S, 2 * Real.exp (-(u j)^2)) ≤ 1)
    (hB : ∀ j ∈ S, 0 < B j) (ho : ∀ j ∈ S, Osc d (c j) (F j))
    (hv : ∀ j ∈ S, varBudget d (c j) ≤ (B j)^2) :
    ∃ s, ∀ j ∈ S, |F j s - av d (F j)| ≤ (2*u j) * B j := by
  classical
  let val := fun (j : ι) (s : Bits) => u j / B j * (F j s - av d (F j))
  let test := fun (j : ι) (s : Bits) =>
    Real.exp (-2*(u j)^2) * (Real.exp (val j s) + Real.exp (-val j s))
  have one (j : ι) (hj : j ∈ S) : av d (test j) ≤ 2 * Real.exp (-(u j)^2) := by
    have hb := hB j hj
    have he : (u j / B j)^2 * varBudget d (c j) ≤ (u j)^2 := by
      calc
        _ ≤ (u j / B j)^2 * (B j)^2 :=
          mul_le_mul_of_nonneg_left (hv j hj) (sq_nonneg _)
        _ = _ := by field_simp
    have hp := centered_exp d (c j) (F j) (ho j hj) (u j / B j)
    have hm := centered_exp d (c j) (F j) (ho j hj) (-(u j / B j))
    simp only [neg_mul, neg_sq] at hm
    have he' : Real.exp ((u j / B j)^2 * varBudget d (c j) / 8) ≤
        Real.exp ((u j)^2 / 8) := Real.exp_le_exp.mpr (by linarith)
    dsimp only [test,val]
    rw [av_mul, av_add]
    calc
      _ ≤ Real.exp (-2*(u j)^2) * (Real.exp ((u j)^2/8) + Real.exp ((u j)^2/8)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hp.trans he') (hm.trans he'))
          (Real.exp_pos _).le
      _ = 2 * Real.exp (-2*(u j)^2 + (u j)^2/8) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u j)])
  obtain ⟨s, hs⟩ := exists_le_av d (fun s => ∑ j ∈ S, test j s)
  rw [av_sum] at hs
  have hSum : (∑ j ∈ S, test j s) ≤ 1 := hs.trans ((sum_le_sum one).trans hbudget)
  refine ⟨s, fun j hj => ?_⟩
  have hpos (i : ι) : 0 ≤ test i s := by dsimp [test]; positivity
  have hind := (single_le_sum (fun i (_ : i ∈ S) => hpos i) hj).trans hSum
  have hp : val j s ≤ 2*(u j)^2 := by
    have h' : Real.exp (-2*(u j)^2 + val j s) ≤ 1 := by
      rw [Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans hind
    linarith [Real.exp_le_one_iff.mp h']
  have hm : -val j s ≤ 2*(u j)^2 := by
    have h' : Real.exp (-2*(u j)^2 + -val j s) ≤ 1 := by
      rw [Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans hind
    linarith [Real.exp_le_one_iff.mp h']
  have ht : 0 < u j/B j := div_pos (hu j hj) (hB j hj)
  have heq : u j/B j * ((2*u j)*B j) = 2*(u j)^2 := by field_simp [(hB j hj).ne']
  apply abs_le.mpr
  dsimp only [val] at hp hm
  constructor
  · apply le_of_mul_le_mul_left (a := u j/B j) _ ht
    rw [mul_neg,heq]; linarith
  · apply le_of_mul_le_mul_left (a := u j/B j) _ ht
    rw [heq]; exact hp

/-- A common mask works for finitely many rows living on different cubes. Each
row keeps its own natural centered average, variance and failure budget. -/
theorem simultaneously_at_own_dimensions {ι : Type*} (S : Finset ι)
    (d : ℕ) (m : ι → ℕ) (hmd : ∀ j ∈ S, m j ≤ d)
    (F : ι → Bits → ℝ) (c : ι → ℕ → ℝ) (B u : ι → ℝ)
    (hf : ∀ j ∈ S, PrefixSupported (m j) (F j))
    (hu : ∀ j ∈ S, 0 < u j)
    (hbudget : (∑ j ∈ S, 2 * Real.exp (-(u j)^2)) ≤ 1)
    (hB : ∀ j ∈ S, 0 < B j) (ho : ∀ j ∈ S, Osc (m j) (c j) (F j))
    (hv : ∀ j ∈ S, varBudget (m j) (c j) ≤ (B j)^2) :
    ∃ s, ∀ j ∈ S, |F j s - av (m j) (F j)| ≤ (2*u j) * B j := by
  have hp (j : ι) (hj : j ∈ S) : Osc d (padOsc (m j) (c j)) (F j) :=
    osc_pad _ _ _ _ (hf j hj) (ho j hj)
  have hb (j : ι) (hj : j ∈ S) : varBudget d (padOsc (m j) (c j)) ≤ (B j)^2 := by
    rw [varBudget_pad _ _ (hmd j hj)]
    exact hv j hj
  obtain ⟨s, hs⟩ := simultaneously_variable S d F (fun j => padOsc (m j) (c j))
    B u hu hbudget hB hp hb
  refine ⟨s, fun j hj => ?_⟩
  exact av_eq_prefix (m j) d (hmd j hj) (F j) (hf j hj) ▸ hs j hj

end GoldbachOffline.TwinCubeUnion
end ShadowPart2

section ShadowPart3
open Finset

namespace GoldbachLocal.TwinNumerical

def radius (j : ℕ) : ℝ := (2 : ℝ)^j

noncomputable def cutoff (A : ℕ) (R : ℝ) : ℝ :=
  Real.sqrt ((2*(A:ℝ)+30)*Real.log R)

noncomputable def tail (A j : ℕ) : ℝ :=
  384 * radius j^(A+11) * (2 * Real.exp (-(cutoff A (radius j))^2))

noncomputable def weight (A j : ℕ) : ℝ := (1/2:ℝ)^(A+j+2)

theorem radius_one_le (j : ℕ) : 1 ≤ radius j := by
  unfold radius
  exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem tail_le_weight (A j : ℕ) (hj : 1 ≤ j) :
    tail A j ≤ weight A j := by
  let R := radius j
  have hR1 : 1 ≤ R := radius_one_le j
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hA : 0 ≤ 2*(A:ℝ)+30 := by positivity
  have hs : (cutoff A R)^2 = (2*(A:ℝ)+30)*Real.log R :=
    Real.sq_sqrt (mul_nonneg hA (Real.log_nonneg hR1))
  have hN : (2:ℝ)*(A:ℝ)+30 = ((2*A+30:ℕ):ℝ) := by push_cast; ring
  have hexp : Real.exp (-(cutoff A R)^2) = (R^(2*A+30))⁻¹ := by
    rw [hs, hN, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hR]
  have hcancel : R^(2*A+30) = R^(A+11)*R^(A+19) := by
    rw [← pow_add]
    congr 1
    omega
  have heN : A+j+2+10 ≤ j*(A+19) := by
    have h : A+18 ≤ j*(A+18) := by simpa using Nat.mul_le_mul_right (A+18) hj
    rw [show A+19=(A+18)+1 by omega, Nat.mul_add, Nat.mul_one]
    omega
  have hp : 768 * (2:ℝ)^(A+j+2) ≤ R^(A+19) := by
    calc
      _ ≤ (2:ℝ)^10 * (2:ℝ)^(A+j+2) := by gcongr; norm_num
      _ = (2:ℝ)^(A+j+2+10) := by rw [mul_comm, ← pow_add]
      _ ≤ _ := by
        change (2:ℝ)^(A+j+2+10) ≤ ((2:ℝ)^j)^(A+19)
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) heN
  calc
    tail A j = 768 / R^(A+19) := by
      change 384 * R^(A+11) * (2 * Real.exp (-(cutoff A R)^2)) = _
      rw [hexp, hcancel]
      field_simp
      <;> ring
    _ ≤ weight A j := by
      unfold weight
      rw [div_pow, one_pow]
      exact (div_le_div_iff₀ (pow_pos hR _) (by positivity)).mpr (by simpa using hp)

theorem half_geometric (n : ℕ) : (∑ a ∈ range n, (1/2:ℝ)^a) = 2 - 2*(1/2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem weight_sum_lt_one (S : Finset (ℕ × ℕ)) : (∑ p ∈ S, weight p.1 p.2) < 1 := by
  let a := S.sup Prod.fst + 1
  let j := S.sup Prod.snd + 1
  have hsub : S ⊆ range a ×ˢ range j := by
    intro p hp
    apply mem_product.mpr
    have h₁ := Finset.le_sup (f := Prod.fst) hp
    have h₂ := Finset.le_sup (f := Prod.snd) hp
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le h₁), mem_range.mpr (Nat.lt_succ_of_le h₂)⟩
  have hprod :
      (∑ p ∈ range a ×ˢ range j, weight p.1 p.2) =
        (∑ x ∈ range a, (1/2:ℝ)^x) * (∑ y ∈ range j, (1/2:ℝ)^y) * (1/2:ℝ)^2 := by
    rw [Finset.sum_product]
    simp only [weight, pow_add]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [← Finset.sum_mul]
  calc
    _ ≤ (∑ p ∈ range a ×ˢ range j, weight p.1 p.2) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by unfold weight; positivity)
    _ < 1 := by
      rw [hprod]
      have ha0 : 0 ≤ ∑ x ∈ range a, (1/2:ℝ)^x := by positivity
      have ha2 : (∑ x ∈ range a, (1/2:ℝ)^x) < 2 := by
        rw [half_geometric]
        exact sub_lt_self _ (by positivity)
      have hj2 : (∑ y ∈ range j, (1/2:ℝ)^y) ≤ 2 := by
        rw [half_geometric]
        exact sub_le_self _ (by positivity)
      calc
        _ < (2:ℝ)*2*(1/2:ℝ)^2 := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          calc
            _ ≤ (∑ x ∈ range a, (1/2:ℝ)^x) * 2 := mul_le_mul_of_nonneg_left hj2 ha0
            _ < _ := mul_lt_mul_of_pos_right ha2 (by norm_num)
        _ = 1 := by norm_num

theorem weight_sum_le_one (S : Finset (ℕ × ℕ)) : (∑ p ∈ S, weight p.1 p.2) ≤ 1 :=
  (weight_sum_lt_one S).le

theorem tail_sum_lt_one (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, 1 ≤ p.2) :
    (∑ p ∈ S, tail p.1 p.2) < 1 :=
  (sum_le_sum (fun p hp => tail_le_weight p.1 p.2 (hS p hp))).trans_lt (weight_sum_lt_one S)

theorem tail_sum_le_one (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, 1 ≤ p.2) :
    (∑ p ∈ S, tail p.1 p.2) ≤ 1 :=
  (sum_le_sum (fun p hp => tail_le_weight p.1 p.2 (hS p hp))).trans (weight_sum_le_one S)

theorem threshold_one (A : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    2*cutoff A R*Real.sqrt (32*R*Real.log R) ≤
      64*Real.sqrt (2*(A:ℝ)+30)*Real.sqrt R*Real.log (R+2) := by
  have hA : 0 ≤ 2*(A:ℝ)+30 := by positivity
  have hR0 : 0 ≤ R := by linarith
  have hL0 := Real.log_nonneg hR
  have hLog : Real.log R ≤ Real.log (R+2) := Real.log_le_log (by linarith) (by linarith)
  have h32 : Real.sqrt 32 ≤ 32 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 32), Real.sqrt_nonneg 32]
  calc
    _ = (2 * Real.sqrt 32)*Real.sqrt (2*(A:ℝ)+30)*Real.sqrt R*(Real.sqrt (Real.log R))^2 := by
      unfold cutoff
      rw [Real.sqrt_mul hA, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 32*R),
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 32) R]
      ring
    _ ≤ _ := by
      rw [Real.sq_sqrt hL0]
      gcongr
      linarith

theorem threshold_two (A : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    2*cutoff A R*Real.sqrt (512*R*(Real.log R)^3) ≤
      64*Real.sqrt (2*(A:ℝ)+30)*Real.sqrt R*(Real.log (R+2))^2 := by
  have hA : 0 ≤ 2*(A:ℝ)+30 := by positivity
  have hR0 : 0 ≤ R := by linarith
  have hL0 := Real.log_nonneg hR
  have hLog : Real.log R ≤ Real.log (R+2) := Real.log_le_log (by linarith) (by linarith)
  have h512 : Real.sqrt 512 ≤ 32 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 512), Real.sqrt_nonneg 512]
  have hS3 : Real.sqrt ((Real.log R)^3) = Real.sqrt (Real.log R)*Real.log R := by
    rw [show (Real.log R)^3 = Real.log R*(Real.log R)^2 by ring,
      Real.sqrt_mul hL0, Real.sqrt_sq hL0]
  calc
    _ = (2*Real.sqrt 512)*Real.sqrt (2*(A:ℝ)+30)*Real.sqrt R*
          (Real.sqrt (Real.log R))^2*Real.log R := by
      unfold cutoff
      rw [Real.sqrt_mul hA, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 512*R),
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 512) R, hS3]
      ring
    _ = (2*Real.sqrt 512)*Real.sqrt (2*(A:ℝ)+30)*Real.sqrt R*(Real.log R)^2 := by
      rw [Real.sq_sqrt hL0]
      ring
    _ ≤ _ := by
      gcongr
      linarith

end GoldbachLocal.TwinNumerical
end ShadowPart3

section ShadowPart4
open scoped BigOperators
open Finset

namespace GoldbachOffline.TwinShadowGrid

noncomputable def phase (t θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) + 2 * Real.pi * θ * n : ℝ) : ℂ) * Complex.I)

@[simp] theorem phase_norm (t θ : ℝ) (n : ℕ) : ‖phase t θ n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def tGrid (R A : ℕ) : Finset ℤ := Icc (-(R^(A+3) : ℤ)) ((R : ℤ)^(A+3))

def thetaGrid (R : ℕ) : Finset ℕ := range (R^3+1)

abbrev Obs (R : ℕ) := (Fin 5 → Fin (R+1)) × ℤ × ℕ

/-- The five discrete slots encode l, u, q, a, h; gap h=0 can tag a linear test. -/
def observations (R A : ℕ) : Finset (Obs R) :=
  (univ : Finset (Fin 5 → Fin (R+1))) ×ˢ (tGrid R A ×ˢ thetaGrid R)

theorem tGrid_card (R A : ℕ) : (tGrid R A).card = 2 * R^(A+3) + 1 := by
  rw [tGrid, Int.card_Icc]
  have h : ((R : ℤ) ^ (A+3)) + 1 - -((R : ℤ) ^ (A+3)) =
      ((2 * R^(A+3) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

theorem observations_card (R A : ℕ) :
    (observations R A).card = (R+1)^5 * ((2 * R^(A+3) + 1) * (R^3+1)) := by
  simp [observations, tGrid_card, thetaGrid]

theorem observations_card_le (R A : ℕ) (hR : 1 ≤ R) :
    (observations R A).card ≤ 192 * R^(A+11) := by
  rw [observations_card]
  have h1 : 1 ≤ R^(A+3) := Nat.one_le_pow _ _ hR
  have h2 : 1 ≤ R^3 := Nat.one_le_pow _ _ hR
  calc
    _ ≤ (2*R)^5 * ((3*R^(A+3)) * (2*R^3)) := by gcongr <;> omega
    _ = 192 * ((R^5 * R^(A+3)) * R^3) := by rw [mul_pow]; ring
    _ = _ := by rw [← pow_add, ← pow_add]; congr 2; omega


/-- Encode the exact discrete parameters in a member of the finite observations. -/
def slots (R l u q a h : ℕ) (hl : l ≤ R) (hu : u ≤ R)
    (hq : q ≤ R) (ha : a ≤ R) (hh : h ≤ R) : Fin 5 → Fin (R+1) :=
  ![⟨l, by omega⟩, ⟨u, by omega⟩, ⟨q, by omega⟩, ⟨a, by omega⟩, ⟨h, by omega⟩]

theorem observation_apply {R A : ℕ} (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℕ → Prop)
    (hP : ∀ z ∈ observations R A,
      P (z.1 0).val (z.1 1).val (z.1 2).val (z.1 3).val (z.1 4).val z.2.1 z.2.2)
    {l u q a h : ℕ} (hl : l ≤ R) (hu : u ≤ R) (hq : q ≤ R) (ha : a ≤ R) (hh : h ≤ R)
    {j : ℤ} {k : ℕ} (hj : j ∈ tGrid R A) (hk : k ∈ thetaGrid R) :
    P l u q a h j k := by
  let z : Obs R := (slots R l u q a h hl hu hq ha hh, j, k)
  have hz : z ∈ observations R A := mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨hj,hk⟩⟩
  change P (z.1 0).val (z.1 1).val (z.1 2).val (z.1 3).val (z.1 4).val z.2.1 z.2.2
  exact hP z hz

/-- Add a Boolean slot for the real or imaginary coordinate. -/
def observationsWithCoordinate (R A : ℕ) : Finset (Obs R × Bool) :=
  observations R A ×ˢ univ

theorem observationsWithCoordinate_card_le (R A : ℕ) (hR : 1 ≤ R) :
    (observationsWithCoordinate R A).card ≤ 384 * R^(A+11) := by
  simp only [observationsWithCoordinate, card_product, card_univ, Fintype.card_bool]
  have h := observations_card_le R A hR
  omega

/-- Every continuous phase point in the frozen dyadic box is within one mesh step
of the finite integer grid. Neither endpoint is dropped. -/
theorem exists_near_grid (R A : ℕ) (hR : 1 ≤ R) {t θ : ℝ}
    (ht : |t| ≤ (R : ℝ)^A) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ j ∈ tGrid R A, ∃ k ∈ thetaGrid R,
      |t - (j : ℝ)/(R : ℝ)^3| ≤ 1/(R : ℝ)^3 ∧
      |θ - (k : ℝ)/(R : ℝ)^3| ≤ 1/(R : ℝ)^3 := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  let d : ℝ := (R : ℝ)^3
  have hd : 0 < d := pow_pos hR' _
  let y : ℝ := t*d
  let z : ℝ := θ*d
  have hy : |y| ≤ (R : ℝ)^(A+3) := by
    rw [abs_mul, abs_of_pos hd, pow_add]
    exact mul_le_mul_of_nonneg_right ht hd.le
  have hyL := (abs_le.mp hy).1
  have hyU := (abs_le.mp hy).2
  have hz0 : 0 ≤ z := mul_nonneg hθ0 hd.le
  have hz1 : z ≤ d := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ1 hd.le
  have hjL : -((R : ℤ)^(A+3)) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hyL)
  have hjU : ⌊y⌋ ≤ (R : ℤ)^(A+3) := by exact_mod_cast (Int.floor_le y).trans hyU
  have hkU : ⌊z⌋₊ ≤ R^3 := by
    have he := (Nat.floor_le hz0).trans hz1
    dsimp only [d] at he
    exact_mod_cast he
  refine ⟨⌊y⌋, mem_Icc.mpr ⟨hjL,hjU⟩, ⌊z⌋₊, mem_range.mpr (by omega), ?_, ?_⟩
  · change |t - (⌊y⌋ : ℝ)/d| ≤ 1/d
    have hl := Int.floor_le y
    have hh := Int.lt_floor_add_one y
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).mpr hl))]
    apply (le_div_iff₀ hd).mpr
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    change y - (⌊y⌋ : ℝ) ≤ 1
    linarith
  · change |θ - (⌊z⌋₊ : ℝ)/d| ≤ 1/d
    have hl := Nat.floor_le hz0
    have hh := Nat.lt_floor_add_one z
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).mpr hl))]
    apply (le_div_iff₀ hd).mpr
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    change z - (⌊z⌋₊ : ℝ) ≤ 1
    linarith

private theorem exp_angle_sub_norm (x y : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I) - Complex.exp ((y:ℂ)*Complex.I)‖ ≤ |x-y| := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h := LinnikShiftShadow.phase_sub_norm (x/(2*Real.pi)) (y/(2*Real.pi))
  have hx : (2*Real.pi) * (x/(2*Real.pi)) = x := by field_simp
  have hy : (2*Real.pi) * (y/(2*Real.pi)) = y := by field_simp
  rw [LinnikShiftShadow.phase, LinnikShiftShadow.phase, hx, hy] at h
  rw [← sub_div, abs_div, abs_of_pos hp] at h
  have he : (2*Real.pi) * (|x-y|/(2*Real.pi)) = |x-y| := by field_simp
  rwa [he] at h

theorem phase_lipschitz {R : ℕ} (t θ t' θ' δ : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hnR : n ≤ R) (hδ : 0 ≤ δ)
    (ht : |t-t'| ≤ δ) (hθ : |θ-θ'| ≤ δ) :
    ‖phase t θ n - phase t' θ' n‖ ≤ 9 * (R : ℝ) * δ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnR' : (n : ℝ) ≤ R := by exact_mod_cast hnR
  have hp : 0 ≤ (2 * Real.pi) := by positivity
  have hl0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn'
  have hlR : Real.log (n : ℝ) ≤ (R : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hn0]
  unfold phase
  apply (exp_angle_sub_norm _ _).trans
  rw [show t * Real.log (n : ℝ) + 2 * Real.pi * θ * n -
          (t' * Real.log (n : ℝ) + 2 * Real.pi * θ' * n) =
        (t-t') * Real.log (n : ℝ) + (2*Real.pi) * (θ-θ') * n by ring]
  calc
    _ ≤ |(t - t') * Real.log (n : ℝ)| + |(2 * Real.pi) * (θ - θ') * n| := abs_add_le _ _
    _ = |t-t'| * Real.log (n : ℝ) + (2*Real.pi) * |θ-θ'| * n := by
      simp only [abs_mul, abs_of_nonneg hl0, abs_of_nonneg hp, abs_of_nonneg hn0.le]
    _ ≤ δ * R + 8 * δ * R := by
      apply add_le_add
      · exact mul_le_mul ht hlR hl0 hδ
      · have hπ : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
        exact mul_le_mul (mul_le_mul hπ hθ (abs_nonneg _) (by norm_num))
          hnR' hn0.le (by positivity)
    _ = _ := by ring

noncomputable def phaseSum (S : Finset ℕ) (c : ℕ → ℂ) (t θ : ℝ) : ℂ :=
  ∑ n ∈ S, c n * phase t θ n

theorem phaseSum_lipschitz_grid {R : ℕ} (hR : 1 ≤ R)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R) (c : ℕ → ℂ) (L : ℝ)
    (hL : 0 ≤ L) (hc : ∀ n ∈ S, ‖c n‖ ≤ L) {t θ t' θ' : ℝ}
    (ht : |t-t'| ≤ 1/(R : ℝ)^3) (hθ : |θ-θ'| ≤ 1/(R : ℝ)^3) :
    ‖phaseSum S c t θ - phaseSum S c t' θ'‖ ≤ 9*L/(R : ℝ) := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hcard : (S.card : ℝ) ≤ R := by
    exact_mod_cast (show S.card ≤ R by simpa using card_le_card hS)
  unfold phaseSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ S, ‖c n * phase t θ n - c n * phase t' θ' n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ S, L * (9 * (R : ℝ) * (1/(R : ℝ)^3)) := by
      apply sum_le_sum
      intro n hn
      have h := mem_Icc.mp (hS hn)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hc n hn) (phase_lipschitz t θ t' θ' _ h.1 h.2 (by positivity) ht hθ)
        (norm_nonneg _) hL
    _ ≤ (R : ℝ) * (L * (9 * (R : ℝ) * (1/(R : ℝ)^3))) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

/-- End result used to transfer one or two point window sums from the mesh. -/
theorem exists_discrete_approx (R A : ℕ) (hR : 1 ≤ R)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R) (c : ℕ → ℂ) (L : ℝ)
    (hL : 0 ≤ L) (hc : ∀ n ∈ S, ‖c n‖ ≤ L) {t θ : ℝ}
    (ht : |t| ≤ (R : ℝ)^A) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ j ∈ tGrid R A, ∃ k ∈ thetaGrid R,
      ‖phaseSum S c t θ - phaseSum S c ((j : ℝ)/(R : ℝ)^3) ((k : ℝ)/(R : ℝ)^3)‖ ≤
        9*L/(R : ℝ) := by
  obtain ⟨j,hj,k,hk,hjt,hkθ⟩ := exists_near_grid R A hR ht hθ0 hθ1
  exact ⟨j,hj,k,hk,phaseSum_lipschitz_grid hR S hS c L hL hc hjt hkθ⟩


/-- A common bound at all phase grid points extends to the entire frozen box,
with only the explicit mesh error. -/
theorem norm_le_of_grid_bounds (R A : ℕ) (hR : 1 ≤ R)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R) (c : ℕ → ℂ) (L M : ℝ)
    (hL : 0 ≤ L) (hc : ∀ n ∈ S, ‖c n‖ ≤ L) {t θ : ℝ}
    (ht : |t| ≤ (R : ℝ)^A) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hM : ∀ j ∈ tGrid R A, ∀ k ∈ thetaGrid R,
      ‖phaseSum S c ((j : ℝ)/(R : ℝ)^3) ((k : ℝ)/(R : ℝ)^3)‖ ≤ M) :
    ‖phaseSum S c t θ‖ ≤ M + 9*L/(R : ℝ) := by
  obtain ⟨j,hj,k,hk,he⟩ := exists_discrete_approx R A hR S hS c L hL hc ht hθ0 hθ1
  let s := phaseSum S c t θ
  let u := phaseSum S c ((j : ℝ)/(R : ℝ)^3) ((k : ℝ)/(R : ℝ)^3)
  have hb := hM j hj k hk
  calc
    ‖s‖ = ‖(s-u)+u‖ := by rw [sub_add_cancel]
    _ ≤ ‖s-u‖ + ‖u‖ := norm_add_le _ _
    _ = ‖u‖ + ‖s-u‖ := add_comm _ _
    _ ≤ _ := add_le_add hb he

def window (l u q a : ℕ) : Finset ℕ := (Ioc l u).filter (fun n => n % q = a)

theorem window_subset {l u q a R : ℕ} (hu : u ≤ R) : window l u q a ⊆ Icc 1 R := by
  intro n hn
  have h := mem_Ioc.mp (mem_filter.mp hn).1
  exact mem_Icc.mpr ⟨by omega, h.2.trans hu⟩

theorem pair_window_fold (l u q a h X : ℕ) (hh : h ≤ X) :
    (window l u q a).filter (fun n => n + h ≤ X) = window l (min u (X-h)) q a := by
  ext n
  simp only [window, mem_filter, mem_Ioc, le_min_iff]
  constructor
  · rintro ⟨⟨⟨hln, hnu⟩, hm⟩, hcut⟩
    exact ⟨⟨hln, hnu, by omega⟩, hm⟩
  · rintro ⟨⟨hln, hnu, hncut⟩, hm⟩
    exact ⟨⟨⟨hln, hnu⟩, hm⟩, by omega⟩

theorem pair_window_empty (l u q a h X : ℕ) (hh : X < h) :
    (window l u q a).filter (fun n => n + h ≤ X) = ∅ := by
  ext n
  simp only [mem_filter, notMem_empty, iff_false]
  omega

end GoldbachOffline.TwinShadowGrid
end ShadowPart4

section ShadowPart5
open scoped BigOperators
open Finset

noncomputable section
namespace GoldbachOffline.TwinPairShadow

open LinnikShiftShadow (Bits av av_const av_mul av_sum av_bit av_bits factor factor_mean Osc varBudget sum_diff_bound)

def twinStart (n : ℕ) : Prop := 3<n ∧ n.Prime ∧ (n+2).Prime

instance (n : ℕ) : Decidable (twinStart n) := inferInstanceAs (Decidable (3<n ∧ n.Prime ∧ (n+2).Prime))

def w (n : ℕ) : ℝ := if 3<n ∧ n.Prime then Real.log (n:ℝ) else 0

def mark (n : ℕ) : Option (ℕ × Bool) :=
  if twinStart n then some (n,true)
  else if twinStart (n-2) then some (n-2,false)
  else none

def keep (s : Bits) (n : ℕ) : ℝ :=
  match mark n with
  | none => 1
  | some (i,b) => factor (s i) b

def mask (s : Bits) (n : ℕ) : ℝ := w n * keep s n

private theorem no_three_leap {n : ℕ} (hn : 3<n) (h₀ : n.Prime) (h₂ : (n+2).Prime) (h₄ : (n+4).Prime) : False := by
  have exclude {k : ℕ} (hk : 3<k) (hp : k.Prime) : ¬ 3 ∣ k := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he|he <;> omega
  have a := exclude hn h₀
  have b := exclude (by omega) h₂
  have c := exclude (by omega) h₄
  omega

theorem no_next {n : ℕ} (h : twinStart n) : ¬ twinStart (n+2) := by
  intro hn
  exact no_three_leap h.1 h.2.1 h.2.2 hn.2.2

theorem mark_location {n i : ℕ} {b : Bool} (h : mark n = some (i,b)) :
    twinStart i ∧ (n=i ∨ n=i+2) := by
  unfold mark at h
  by_cases hn : twinStart n
  · simp only [if_pos hn, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨hn,Or.inl rfl⟩
  · by_cases hm : twinStart (n-2)
    · simp only [if_neg hn,if_pos hm,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨hm,Or.inr (by have := hm.1; omega)⟩
    · simp [hn,hm] at h

theorem mark_distinct {n m i : ℕ} {b b' : Bool} (hn : mark n = some (i,b))
    (hm : mark m = some (i,b')) (h : n < m) : m=n+2 := by
  have hn' := (mark_location hn).2
  have hm' := (mark_location hm).2
  omega

theorem w_nonneg (n : ℕ) : 0  ≤  w n := by
  unfold w
  split
  · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  · norm_num

theorem w_le {n X : ℕ} (hX : 1 ≤ X) (hn : n ≤ X) : w n  ≤  Real.log (X:ℝ) := by
  unfold w
  split
  · exact Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hn)
  · exact Real.log_nonneg (by exact_mod_cast hX)

theorem mask_bounds (s : Bits) (n : ℕ) : 0 ≤ mask s n ∧ mask s n ≤ 2*w n := by
  have hw := w_nonneg n
  unfold mask keep
  split
  · constructor <;> linarith only [hw]
  · unfold factor
    split <;> constructor <;> linarith only [hw]

theorem kills_twin (s : Bits) (n : ℕ) : mask s n * mask s (n+2) = 0 := by
  by_cases hn : twinStart n
  · have hm : ¬twinStart (n+2) := no_next hn
    have hn1 : mark n=some (n,true) := by simp [mark,hn]
    have hm1 : mark (n+2)=some (n,false) := by simp [mark,hm,hn]
    unfold mask keep
    rw [hn1,hm1]
    cases hs : s n <;> simp [hs,factor]
  · by_cases h : 3<n ∧ n.Prime
    · have hnp : ¬ (n+2).Prime := fun hh => hn ⟨h.1,h.2,hh⟩
      simp [mask,w,hnp]
    · simp [mask,w,h]

theorem mean_mask {d n : ℕ} (hn : n<d) : av d (fun s => mask s n) = w n := by
  unfold mask
  rw [av_mul]
  change w n * av d (fun s => keep s n) = w n
  cases hk : mark n with
  | none => simp [keep,hk]
  | some ib =>
    rcases ib with ⟨i,b⟩
    have hi : i<d := by have := (mark_location hk).2; omega
    simp only [keep,hk]
    rw [av_bit d i hi (fun x => factor x b),factor_mean,mul_one]

theorem mean_mask_pair {d n m : ℕ} (hn : n<d) (hm : m<d) (hlt : n < m) (h₂ : m≠n+2) :
    av d (fun s => mask s n * mask s m) = w n * w m := by
  cases hk : mark n with
  | none =>
    have h (s : Bits) : mask s n = w n := by simp [mask,keep,hk]
    simp only [h,av_mul,mean_mask hm]
  | some c =>
    cases hl : mark m with
    | none =>
      have h (s : Bits) : mask s m = w m := by simp [mask,keep,hl]
      simp only [h,mul_comm _ (w m),av_mul,mean_mask hn]
    | some c' =>
      rcases c with ⟨i,b⟩
      rcases c' with ⟨j,b'⟩
      have hi : i<d := by have := (mark_location hk).2; omega
      have hj : j<d := by have := (mark_location hl).2; omega
      have he : i≠j := by
        intro e
        have hh : mark m = some (i,b') := by simpa only [e] using hl
        exact h₂ (mark_distinct hk hh hlt)
      have er (s : Bits) : mask s n * mask s m = (w n*w m)*(factor (s i) b*factor (s j) b') := by
        simp only [mask,keep,hk,hl]
        ring
      simp only [er,av_mul,av_bits d i j hi hj he (fun x y => factor x b * factor y b')]
      cases b <;> cases b' <;> norm_num [factor]

theorem mask_inactive {i n : ℕ} {s t : Bits} (heq : ∀ j, j≠i → s j=t j)
    (h : ¬ (twinStart i ∧ (n=i ∨ n=i+2))) : mask s n = mask t n := by
  unfold mask keep
  split
  · rfl
  · rename_i j b hj
    have hji : j≠i := by rintro rfl; exact h (mark_location hj)
    rw [heq _ hji]

def linear (S : Finset ℕ) (a : ℕ→ℝ) (s : Bits) : ℝ :=
  ∑ n∈S, mask s n * a n

def quadratic (S : Finset ℕ) (h : ℕ) (a : ℕ→ℝ) (s : Bits) : ℝ :=
  ∑ n∈S, (mask s n * mask s (n+h)) * a n

theorem mean_linear {d : ℕ} {S : Finset ℕ} (hS : ∀ n∈S,n<d) (a : ℕ→ℝ) :
    av d (linear S a) = ∑ n∈S, w n*a n := by
  unfold linear
  rw [av_sum]
  apply sum_congr rfl
  intro n hn
  rw [show (fun s : Bits => mask s n*a n) = fun s => a n*mask s n by funext s; ring,
    av_mul, mean_mask (hS n hn), mul_comm]

theorem mean_quadratic {d h : ℕ} {S : Finset ℕ} (hS : ∀ n∈S,n+h<d) (hp : 0<h)
    (h₂ : h≠2) (a : ℕ→ℝ) : av d (quadratic S h a) = ∑ n∈S, (w n*w (n+h))*a n := by
  unfold quadratic
  rw [av_sum]
  apply sum_congr rfl
  intro n hn
  rw [show (fun s : Bits => mask s n*mask s (n+h)*a n) = fun s => a n*(mask s n*mask s (n+h)) by funext s; ring,
    av_mul, mean_mask_pair (by have := hS n hn; omega) (hS n hn) (by omega) (by omega),mul_comm]

def linOsc (X i : ℕ) : ℝ := if twinStart i then 4*Real.log X else 0

def pairOsc (X i : ℕ) : ℝ := if twinStart i then 16*(Real.log X)^2 else 0

private theorem card_two {i : ℕ} : ({i,i+2}:Finset ℕ).card ≤ 2 := (card_insert_le _ _).trans (by simp)

theorem osc_linear {X : ℕ} (hX : 1 ≤ X) {S : Finset ℕ} (hS : ∀ n∈S,n ≤ X)
    (a : ℕ→ℝ) (ha : ∀ n∈S, |a n| ≤ 1) : Osc (X+1) (linOsc X) (linear S a) := by
  intro i hi s t heq
  by_cases hiT : twinStart i
  · have hL : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    have q := sum_diff_bound S ({i,i+2}:Finset ℕ) (fun n => mask s n*a n) (fun n => mask t n*a n)
      (2*Real.log X) (by positivity) (fun n hn => by
        have hw := w_le hX (hS n hn)
        have hs := mask_bounds s n
        have ht := mask_bounds t n
        have hh : |mask s n-mask t n|  ≤  2*Real.log (X:ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
        rw [← sub_mul,abs_mul]
        simpa using mul_le_mul hh (ha n hn) (abs_nonneg _) (by positivity))
      (fun n hn hD => by
        rw [mask_inactive heq (fun hh => hD (by simpa using hh.2))])
    have hcard : (({i,i+2}:Finset ℕ).card:ℝ)  ≤  2 := by exact_mod_cast (card_two (i:=i))
    exact q.trans (by simp only [linOsc,if_pos hiT]; nlinarith only [mul_le_mul_of_nonneg_right hcard hL])
  · have h : linear S a s = linear S a t := by
      apply sum_congr rfl
      intro n hn
      rw [mask_inactive heq (fun hh => hiT hh.1)]
    simp [h,linOsc,hiT]

theorem osc_quadratic {X h : ℕ} (hX : 1 ≤ X) {S : Finset ℕ} (hS : ∀ n∈S,n+h ≤ X)
    (a : ℕ→ℝ) (ha : ∀ n∈S, |a n| ≤ 1) : Osc (X+1) (pairOsc X) (quadratic S h a) := by
  intro i hi s t heq
  by_cases hiT : twinStart i
  · let D : Finset ℕ := {i,i+2,i-h,i+2-h}
    have hc : D.card ≤ 4 := by
      unfold D
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    have hcard : (D.card:ℝ) ≤ 4 := by exact_mod_cast hc
    have hL : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    have hb (v : Bits) (n : ℕ) (hn : n∈S) : 0 ≤ mask v n*mask v (n+h) ∧
        mask v n*mask v (n+h) ≤ 4*(Real.log (X:ℝ))^2 := by
      have hw₁ := w_le hX (by have := hS n hn; omega : n ≤ X)
      have hw₂ := w_le hX (hS n hn)
      have h₁ := mask_bounds v n
      have h₂ := mask_bounds v (n+h)
      refine ⟨mul_nonneg h₁.1 h₂.1,?_⟩
      calc
        _  ≤  (2*Real.log (X:ℝ))*(2*Real.log (X:ℝ)) :=
          mul_le_mul (by linarith) (by linarith) h₂.1 (by positivity)
        _ = _ := by ring
    have q := sum_diff_bound S D (fun n => (mask s n*mask s (n+h))*a n)
      (fun n => (mask t n*mask t (n+h))*a n) (4*(Real.log (X:ℝ))^2) (by positivity)
      (fun n hn => by
        obtain ⟨h₁,h₂⟩ := hb s n hn
        obtain ⟨h₃,h₄⟩ := hb t n hn
        have e : |mask s n*mask s (n+h)-mask t n*mask t (n+h)|  ≤  4*(Real.log (X:ℝ))^2 :=
          abs_le.mpr ⟨by linarith,by linarith⟩
        rw [← sub_mul,abs_mul]
        simpa using mul_le_mul e (ha n hn) (abs_nonneg _) (by positivity)) (fun n hn hD => by
        have e₁ : mask s n = mask t n := mask_inactive heq (fun hh => hD (by rcases hh.2 with rfl|rfl <;> simp [D]))
        have e₂ : mask s (n+h) = mask t (n+h) := mask_inactive heq (fun hh => hD (by
          have hh' : n=i-h ∨ n=i+2-h := by have := hh.2; omega
          rcases hh' with hh'|hh' <;> simp [D,hh']))
        rw [e₁,e₂])
    exact q.trans (by
      simp only [pairOsc,if_pos hiT]
      nlinarith only [mul_le_mul_of_nonneg_right hcard (sq_nonneg (Real.log (X:ℝ)))])
  · have hq : quadratic S h a s = quadratic S h a t := by
      unfold quadratic
      apply sum_congr rfl
      intro n hn
      rw [mask_inactive heq (fun hh => hiT hh.1), mask_inactive heq (fun hh => hiT hh.1)]
    simp [hq,pairOsc,hiT]

end GoldbachOffline.TwinPairShadow
end
end ShadowPart5

section ShadowPart6
open Finset Filter Asymptotics
open scoped BigOperators Topology

noncomputable section
namespace GoldbachOffline.TwinPairShadow

open LinnikShiftShadow (varBudget)

def activeCoins (X : ℕ) : Finset ℕ := (Finset.range (X+1)).filter twinStart

theorem activeCoins_le (X : ℕ) : (activeCoins X).card ≤ Nat.primeCounting X := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card
  intro n hn
  have hp := Finset.mem_filter.mp hn
  exact Nat.mem_primesLE.mpr ⟨by simpa using hp.1, hp.2.2.1⟩

private theorem var_eq {X : ℕ} (M : ℝ) :
    varBudget (X+1) (fun i => if twinStart i then M else 0) = ((activeCoins X).card:ℝ)*M^2 := by
  unfold varBudget activeCoins
  have hh : (∑ i ∈ Finset.range (X+1), (if twinStart i then M else 0)^2) =
      ∑ i ∈ Finset.range (X+1), if twinStart i then M^2 else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : twinStart n <;> simp [h]
  rw [hh,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem linear_var_count (X : ℕ) :
    varBudget (X+1) (linOsc X) ≤ (Nat.primeCounting X:ℝ)*(4*Real.log (X:ℝ))^2 := by
  unfold linOsc
  rw [var_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast activeCoins_le X) (sq_nonneg _)

theorem pair_var_count (X : ℕ) :
    varBudget (X+1) (pairOsc X) ≤ (Nat.primeCounting X:ℝ)*(16*(Real.log (X:ℝ))^2)^2 := by
  unfold pairOsc
  rw [var_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast activeCoins_le X) (sq_nonneg _)

private theorem normalized_prime_counting :
    Tendsto (fun X : ℕ => (Nat.primeCounting X:ℝ)/((X:ℝ)/Real.log (X:ℝ))) atTop (𝓝 1) := by
  have h := ((isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by positivity) (Real.log_pos hx).ne')).1
    Nat.isEquivalent_primeCounting).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  change Tendsto (fun X : ℕ => (Nat.primeCounting ⌊(X:ℝ)⌋₊:ℝ)/((X:ℝ)/Real.log (X:ℝ))) atTop (𝓝 1) at h
  simpa only [Nat.floor_natCast] using h

theorem prime_counting_eventually : ∃ N : ℕ, 3 ≤ N ∧ ∀ X ≥ N,
    (Nat.primeCounting X:ℝ) ≤ 2*(X:ℝ)/Real.log (X:ℝ) := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp normalized_prime_counting 1 (by norm_num)
  refine ⟨max N 3,le_max_right _ _,?_⟩
  intro X hX
  have hX₃ : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : (1:ℝ)<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hd : 0<(X:ℝ)/(Real.log (X:ℝ)) := div_pos (by positivity) (Real.log_pos hX1)
  have h := hN X ((le_max_left _ _).trans hX)
  rw [Real.dist_eq] at h
  have h₁ : (Nat.primeCounting X:ℝ)/((X:ℝ)/Real.log (X:ℝ)) ≤ 2 := by
    have := (le_abs_self _ : _ ≤ |(Nat.primeCounting X:ℝ)/((X:ℝ)/Real.log (X:ℝ))-1|).trans h.le
    linarith
  simpa only [mul_div_assoc] using (div_le_iff₀ hd).mp h₁

theorem variance_eventually : ∃ N : ℕ, 3 ≤ N ∧ ∀ X ≥ N,
    varBudget (X+1) (linOsc X) ≤ 32*(X:ℝ)*Real.log (X:ℝ) ∧
    varBudget (X+1) (pairOsc X) ≤ 512*(X:ℝ)*(Real.log (X:ℝ))^3 := by
  obtain ⟨N,hN,hCount⟩ := prime_counting_eventually
  refine ⟨N,hN,?_⟩
  intro X hX
  have hL : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  constructor
  · calc
      _ ≤ (Nat.primeCounting X:ℝ)*(4*Real.log (X:ℝ))^2 := linear_var_count X
      _ ≤ (2*(X:ℝ)/Real.log (X:ℝ))*(4*Real.log (X:ℝ))^2 :=
        mul_le_mul_of_nonneg_right (hCount X hX) (sq_nonneg _)
      _ = _ := by field_simp [hL.ne']; ring
  · calc
      _ ≤ (Nat.primeCounting X:ℝ)*(16*(Real.log (X:ℝ))^2)^2 := pair_var_count X
      _ ≤ (2*(X:ℝ)/Real.log (X:ℝ))*(16*(Real.log (X:ℝ))^2)^2 :=
        mul_le_mul_of_nonneg_right (hCount X hX) (sq_nonneg _)
      _ = _ := by field_simp [hL.ne']; ring

end GoldbachOffline.TwinPairShadow
end
end ShadowPart6

section ShadowPart7
open Finset
open scoped BigOperators
noncomputable section
namespace GoldbachOffline.TwinPairShadow

open LinnikShiftShadow (Bits)

def phase (t θ : ℝ) (n : ℕ) : ℂ := Complex.exp
  (((t*Real.log (n:ℝ) + 2*Real.pi*θ*n:ℝ):ℂ)*Complex.I)

def window (l u q a : ℕ) : Finset ℕ := (Finset.Ioc l u).filter (fun n => n % q=a)

def firstError (s : Bits) (S : Finset ℕ) (t θ : ℝ) : ℂ :=
  ∑ n∈S, ((mask s n-w n:ℝ):ℂ)*phase t θ n

def secondError (s : Bits) (S : Finset ℕ) (h : ℕ) (t θ : ℝ) : ℂ :=
  ∑ n∈S, ((mask s n*mask s (n+h)-w n*w (n+h):ℝ):ℂ)*phase t θ n

private theorem phase_norm (t θ : ℝ) (n : ℕ) : ‖phase t θ n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_coords (t θ : ℝ) (n : ℕ) : |(phase t θ n).re|  ≤  1 ∧ |(phase t θ n).im|  ≤  1 := by
  rw [← phase_norm t θ n]
  exact ⟨Complex.abs_re_le_norm _,Complex.abs_im_le_norm _⟩

theorem first_coords (s : Bits) (S : Finset ℕ) (t θ : ℝ) :
    let a := fun n : ℕ => (phase t θ n).re
    let b := fun n : ℕ => (phase t θ n).im
    (firstError s S t θ).re = linear S a s - (∑ n∈S,w n*a n) ∧
      (firstError s S t θ).im = linear S b s - (∑ n∈S,w n*b n) := by
  dsimp only [firstError,linear]
  constructor
  · rw [Complex.re_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  · rw [Complex.im_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

theorem second_coords (s : Bits) (S : Finset ℕ) (h : ℕ) (t θ : ℝ) :
    let a := fun n : ℕ => (phase t θ n).re
    let b := fun n : ℕ => (phase t θ n).im
    (secondError s S h t θ).re = quadratic S h a s - (∑ n∈S,w n*w (n+h)*a n) ∧
      (secondError s S h t θ).im = quadratic S h b s - (∑ n∈S,w n*w (n+h)*b n) := by
  dsimp only [secondError,quadratic]
  constructor
  · rw [Complex.re_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  · rw [Complex.im_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

theorem norm_le_of_coords {z : ℂ} {B : ℝ} (hr : |z.re|  ≤  B) (hi : |z.im|  ≤  B) : ‖z‖  ≤  2*B := by
  have he : z = (z.re:ℂ)+(z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp
  calc
    _  ≤  ‖(z.re:ℂ)‖ + ‖(z.im:ℂ)*Complex.I‖ := by
      conv_lhs => rw [he]
      exact norm_add_le _ _
    _ = |z.re|+|z.im| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    _  ≤  _ := by linarith only [hr,hi]

/-- All windows at one radius, in the precise scales needed for the final task. -/
structure RadiusGood (s : Bits) (A : ℕ) (C : ℝ) (R : ℕ) : Prop where
  linearGood : ∀ l u q a : ℕ, l ≤ R → u ≤ R → 0<q → q ≤ R → a<q →
    ∀ t θ : ℝ, |t| ≤ (R:ℝ)^A → 0 ≤ θ → θ ≤ 1 →
      ‖firstError s (window l u q a) t θ‖  ≤  C*Real.sqrt (R:ℝ)*Real.log ((R:ℝ)+2)
  pairGood : ∀ l u q a h : ℕ, l ≤ R → u ≤ R → 0<q → q ≤ R → a<q → 0<h → h≠2 → h ≤ R →
    ∀ t θ : ℝ, |t| ≤ (R:ℝ)^A → 0 ≤ θ → θ ≤ 1 →
      ‖secondError s ((window l u q a).filter (fun n => n+h ≤ R)) h t θ‖  ≤ 
        C*Real.sqrt (R:ℝ)*(Real.log ((R:ℝ)+2))^2

private theorem next_dyadic {X : ℕ} (hX : 0<X) :
    X < 2^(Nat.log 2 X+1) ∧ 2^(Nat.log 2 X+1)  ≤  2*X := by
  constructor
  · exact Nat.lt_pow_succ_log_self (by decide : 1<2) X
  · rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hX.ne')

private theorem subwindow {l u q a X R h : ℕ} (hh : h ≤ X) (hXR : X ≤ R) :
    (window l u q a).filter (fun n => n+h ≤ X) =
      (window l (min u (X-h)) q a).filter (fun n => n+h ≤ R) := by
  ext n
  simp only [window,Finset.mem_filter,Finset.mem_Ioc,le_min_iff]
  omega

private theorem sqrt_log_scales {X R : ℕ} (hX : 4 ≤ X) (hXR : X ≤ R) (hR : R ≤ 2*X) :
    Real.sqrt (R:ℝ)  ≤  2*Real.sqrt (X:ℝ) ∧
      0 ≤ Real.log ((R:ℝ)+2) ∧ 0 ≤ Real.log ((X:ℝ)+2) ∧ Real.log ((R:ℝ)+2) ≤ 2*Real.log ((X:ℝ)+2) := by
  have hXr : (4:ℝ)  ≤  X := by exact_mod_cast hX
  have hXRr : (X:ℝ) ≤ R := by exact_mod_cast hXR
  have hRr : (R:ℝ) ≤ 2*X := by exact_mod_cast hR
  have hX0 : (0:ℝ) ≤ X := by positivity
  have hR0 : (0:ℝ) ≤ R := by positivity
  refine ⟨?_,Real.log_nonneg (by linarith only [hXRr,hXr]),
    Real.log_nonneg (by linarith only [hXr]),?_⟩
  · apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [Real.sq_sqrt hX0,hRr,hX0]
  · have h : (R:ℝ)+2  ≤  ((X:ℝ)+2)^2 := by nlinarith only [hRr,hX0,sq_nonneg (X:ℝ)]
    have hh := Real.log_le_log (show 0<(R:ℝ)+2 by positivity) h
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh

/-- A single dyadically good orientation implies the exact published all-radius statement. -/
theorem all_radii (s : Bits)
    (hGood : ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ J : ℕ, ∀ j ≥ J, RadiusGood s A C (2^j)) :
    (∀ n, 0 ≤ mask s n ∧ mask s n ≤ 2*w n ∧ mask s n*mask s (n+2)=0) ∧
    ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X≥X₀,
      ∀ l u q a : ℕ, l ≤ u → u ≤ X → 0<q → q ≤ X → a<q →
      ∀ t θ : ℝ, |t| ≤ (X:ℝ)^A → 0 ≤ θ → θ ≤ 1 →
        ‖firstError s (window l u q a) t θ‖  ≤  C*Real.sqrt (X:ℝ)*Real.log ((X:ℝ)+2) ∧
        ∀ h : ℕ, 0<h → h≠2 →
          ‖secondError s ((window l u q a).filter (fun n => n+h ≤ X)) h t θ‖  ≤ 
            C*Real.sqrt (X:ℝ)*(Real.log ((X:ℝ)+2))^2 := by
  refine ⟨fun n => ⟨(mask_bounds s n).1,(mask_bounds s n).2,kills_twin s n⟩,?_⟩
  intro A
  obtain ⟨C,hC,J,hJ⟩ := hGood A
  refine ⟨8*C,by positivity,max 4 (2^J),le_max_left _ _,?_⟩
  intro X hX l u q a hlu hu hq hqX ha t θ ht hθ hθ₁
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  let j := Nat.log 2 X+1
  let R := 2^j
  have hXR : X<R := (next_dyadic (by omega : 0<X)).1
  have hR2 : R ≤ 2*X := (next_dyadic (by omega : 0<X)).2
  have hXJ : 2^J  ≤  X := (le_max_right _ _).trans hX
  have hj : J ≤ j := by
    by_contra! hh
    have hr : R ≤ 2^J := Nat.pow_le_pow_right (by decide : 0<2) hh.le
    omega
  have H : RadiusGood s A C R := hJ j hj
  obtain ⟨hS,hL0,hXL0,hL⟩ := sqrt_log_scales hX4 hXR.le hR2
  have htR : |t| ≤ (R:ℝ)^A := ht.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hXR.le) _)
  have hg : C*Real.sqrt (R:ℝ)*Real.log ((R:ℝ)+2)  ≤  (8*C)*Real.sqrt (X:ℝ)*Real.log ((X:ℝ)+2) := by
    calc
      _  ≤  C*(2*Real.sqrt (X:ℝ))*(2*Real.log ((X:ℝ)+2)) := by gcongr
      _  ≤  _ := by nlinarith only [show 0 ≤ C*Real.sqrt (X:ℝ)*Real.log ((X:ℝ)+2) by positivity]
  refine ⟨(H.linearGood l u q a ((hlu.trans hu).trans hXR.le) (hu.trans hXR.le) hq
    (hqX.trans hXR.le) ha t θ htR hθ hθ₁).trans hg,?_⟩
  intro h hh h₂
  by_cases hXh : h ≤ X
  · rw [subwindow hXh hXR.le]
    refine (H.pairGood l (min u (X-h)) q a h ((hlu.trans hu).trans hXR.le)
      ((min_le_left _ _).trans (hu.trans hXR.le)) hq (hqX.trans hXR.le) ha hh h₂
      (hXh.trans hXR.le) t θ htR hθ hθ₁).trans ?_
    calc
      _  ≤  C*(2*Real.sqrt (X:ℝ))*(2*Real.log ((X:ℝ)+2))^2 := by gcongr
      _ = _ := by ring
  · have hz : (window l u q a).filter (fun n => n+h ≤ X) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have := (Finset.mem_filter.mp hn).2
      omega
    rw [hz]
    simp only [secondError,Finset.sum_empty,norm_zero]
    positivity

end GoldbachOffline.TwinPairShadow
end
end ShadowPart7

section ShadowPart8
open Finset
open scoped BigOperators
noncomputable section
namespace GoldbachOffline.TwinPairShadow

open LinnikShiftShadow (Bits av Osc varBudget av_add av_const)
open GoldbachOffline.TwinShadowGrid (Obs observations observationsWithCoordinate slots tGrid thetaGrid)

abbrev GridObs (R : ℕ) := Obs R × Bool

def coord (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

def gridSet {R : ℕ} (z : GridObs R) : Finset ℕ :=
  window (z.1.1 0).val (z.1.1 1).val (z.1.1 2).val (z.1.1 3).val

def gridGap {R : ℕ} (z : GridObs R) : ℕ := (z.1.1 4).val

def gridT {R : ℕ} (z : GridObs R) : ℝ := (z.1.2.1:ℝ)/(R:ℝ)^3

def gridTheta {R : ℕ} (z : GridObs R) : ℝ := (z.1.2.2:ℝ)/(R:ℝ)^3

def cutGridSet (R : ℕ) (z : GridObs R) : Finset ℕ :=
  (gridSet z).filter (fun n => n+gridGap z ≤ R)

def gridTest (R : ℕ) (z : GridObs R) (s : Bits) : ℝ :=
  if gridGap z=0 then coord z.2 (firstError s (gridSet z) (gridT z) (gridTheta z))
  else if gridGap z=2 then 0
  else coord z.2 (secondError s (cutGridSet R z) (gridGap z) (gridT z) (gridTheta z))

def gridCost (R : ℕ) (z : GridObs R) : ℕ → ℝ :=
  if gridGap z=0 then linOsc R else pairOsc R

def gridBudget (R : ℕ) (z : GridObs R) : ℝ :=
  if gridGap z=0 then Real.sqrt (32*(R:ℝ)*Real.log (R:ℝ))
  else Real.sqrt (512*(R:ℝ)*(Real.log (R:ℝ))^3)

def gridWeight {R : ℕ} (z : GridObs R) (n : ℕ) : ℝ := coord z.2 (phase (gridT z) (gridTheta z) n)

private theorem gridSet_le {R : ℕ} (z : GridObs R) {n : ℕ} (hn : n∈gridSet z) : n ≤ R := by
  have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
  exact h.trans (Nat.le_of_lt_succ (z.1.1 1).isLt)

private theorem gridWeight_bound {R : ℕ} (z : GridObs R) (n : ℕ) : |gridWeight z n| ≤ 1 := by
  unfold gridWeight coord
  split
  · exact (phase_coords _ _ _).1
  · exact (phase_coords _ _ _).2

private theorem gridTest_first {R : ℕ} (z : GridObs R) (h : gridGap z=0) (s : Bits) :
    gridTest R z s = linear (gridSet z) (gridWeight z) s - ∑ n∈gridSet z,w n*gridWeight z n := by
  rw [gridTest,if_pos h]
  have hh := first_coords s (gridSet z) (gridT z) (gridTheta z)
  unfold gridWeight coord
  split
  · simp_all only [if_pos]
  · simp_all only [if_neg]

private theorem gridTest_second {R : ℕ} (z : GridObs R) (h₀ : gridGap z≠0) (h₂ : gridGap z≠2)
    (s : Bits) : gridTest R z s = quadratic (cutGridSet R z) (gridGap z) (gridWeight z) s -
      ∑ n∈cutGridSet R z, w n*w (n+gridGap z)*gridWeight z n := by
  rw [gridTest,if_neg h₀,if_neg h₂]
  have hh := second_coords s (cutGridSet R z) (gridGap z) (gridT z) (gridTheta z)
  unfold gridWeight coord
  split
  · simp_all only [if_pos]
  · simp_all only [if_neg]

private theorem av_sub_const (d : ℕ) (f : Bits→ℝ) (c : ℝ) :
    av d (fun s => f s-c) = av d f-c := by simp only [sub_eq_add_neg,av_add,av_const]

theorem grid_mean (R : ℕ) (z : GridObs R) : av (R+1) (gridTest R z)=0 := by
  change av (R+1) (fun s => gridTest R z s)=0
  by_cases h0 : gridGap z=0
  · simp_rw [gridTest_first z h0,av_sub_const]
    rw [mean_linear (fun n hn => Nat.lt_succ_of_le (gridSet_le z hn)),sub_self]
  · by_cases h2 : gridGap z=2
    · simp [gridTest,h0,h2,av_const]
    · simp_rw [gridTest_second z h0 h2,av_sub_const]
      rw [mean_quadratic (d:=R+1) (S:=cutGridSet R z)
        (fun n hn => Nat.lt_succ_of_le ((Finset.mem_filter.mp hn).2))
        (Nat.pos_of_ne_zero h0) h2,sub_self]

theorem grid_osc (R : ℕ) (hR : 1 ≤ R) (z : GridObs R) : Osc (R+1) (gridCost R z) (gridTest R z) := by
  intro i hi s t heq
  by_cases h0 : gridGap z=0
  · simp only [gridCost, if_pos h0, gridTest_first z h0, sub_sub_sub_cancel_right]
    exact osc_linear hR (fun n hn => gridSet_le z hn) (gridWeight z)
      (fun n _ => gridWeight_bound z n) i hi s t heq
  · by_cases h2 : gridGap z=2
    · simp only [gridTest, if_neg h0, if_pos h2, sub_self, abs_zero, gridCost, pairOsc]
      split <;> positivity
    · simp only [gridCost, if_neg h0, gridTest_second z h0 h2, sub_sub_sub_cancel_right]
      exact osc_quadratic hR (fun n hn => (Finset.mem_filter.mp hn).2) (gridWeight z)
        (fun n _ => gridWeight_bound z n) i hi s t heq

theorem grid_budget_positive {R : ℕ} (hR : 3 ≤ R) (z : GridObs R) : 0<gridBudget R z := by
  have hL : 0<Real.log (R:ℝ) := Real.log_pos (by exact_mod_cast (show 1<R by omega))
  unfold gridBudget
  split <;> positivity

theorem grid_variance {R : ℕ} (hR : 3 ≤ R) (z : GridObs R)
    (h₁ : varBudget (R+1) (linOsc R) ≤ 32*(R:ℝ)*Real.log (R:ℝ))
    (h₂ : varBudget (R+1) (pairOsc R) ≤ 512*(R:ℝ)*(Real.log (R:ℝ))^3) :
    varBudget (R+1) (gridCost R z) ≤ (gridBudget R z)^2 := by
  have hL : 0<Real.log (R:ℝ) := Real.log_pos (by exact_mod_cast (show 1<R by omega))
  unfold gridCost gridBudget
  split_ifs
  · rwa [Real.sq_sqrt (by positivity)]
  · rwa [Real.sq_sqrt (by positivity)]

private theorem mask_prefix {R n : ℕ} {s t : Bits} (hn : n ≤ R) (heq : ∀ i<R+1,s i=t i) :
    mask s n=mask t n := by
  unfold mask keep
  split
  · rfl
  · rename_i i b hm
    have hi : i<R+1 := by have := (mark_location hm).2; omega
    rw [heq i hi]

theorem grid_prefix {R : ℕ} (z : GridObs R) {s t : Bits} (heq : ∀ i<R+1,s i=t i) :
    gridTest R z s=gridTest R z t := by
  by_cases h0 : gridGap z=0
  · rw [gridTest_first z h0,gridTest_first z h0]
    unfold linear
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [mask_prefix (gridSet_le z hn) heq]
  · by_cases h2 : gridGap z=2
    · simp [gridTest,h0,h2]
    · rw [gridTest_second z h0 h2,gridTest_second z h0 h2]
      unfold quadratic
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hu := (Finset.mem_filter.mp hn).2
      rw [mask_prefix (by omega : n ≤ R) heq,mask_prefix hu heq]

def gridTolerance (R : ℕ) (z : GridObs R) (C : ℝ) : ℝ :=
  if gridGap z=0 then C*Real.sqrt (R:ℝ)*Real.log ((R:ℝ)+2)
  else C*Real.sqrt (R:ℝ)*(Real.log ((R:ℝ)+2))^2

end GoldbachOffline.TwinPairShadow
end
end ShadowPart8

section ShadowPart9
open Finset
open scoped BigOperators
noncomputable section
namespace GoldbachOffline.TwinPairShadow

open LinnikShiftShadow (Bits)
open GoldbachOffline.TwinShadowGrid (observations observationsWithCoordinate slots tGrid thetaGrid)

def GridGood (s : Bits) (A : ℕ) (C : ℝ) (R : ℕ) : Prop :=
    ∀ z ∈ observationsWithCoordinate R A, |gridTest R z s| ≤ gridTolerance R z C

private theorem first_grid_bound {R A l u q a : ℕ} {s : Bits} {C : ℝ} (hG : GridGood s A C R)
    (hl : l ≤ R) (hu : u ≤ R) (hq : q ≤ R) (ha : a ≤ R) {j : ℤ} {k : ℕ}
    (hj : j∈tGrid R A) (hk : k∈thetaGrid R) :
    ‖firstError s (window l u q a) ((j:ℝ)/(R:ℝ)^3) ((k:ℝ)/(R:ℝ)^3)‖ ≤
      2*(C*Real.sqrt (R:ℝ)*Real.log ((R:ℝ)+2)) := by
  have hh (b : Bool) :
      |coord b (firstError s (window l u q a) ((j:ℝ)/(R:ℝ)^3) ((k:ℝ)/(R:ℝ)^3))| ≤
         C*Real.sqrt (R:ℝ)*Real.log ((R:ℝ)+2) := by
    let z : GridObs R := ((slots R l u q a 0 hl hu hq ha (Nat.zero_le _),j,k),b)
    have hz : z∈observationsWithCoordinate R A :=
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hj,hk⟩⟩,Finset.mem_univ _⟩
    exact hG z hz
  exact norm_le_of_coords (hh true) (hh false)

private theorem second_grid_bound {R A l u q a h : ℕ} {s : Bits} {C : ℝ} (hG : GridGood s A C R)
    (hl : l ≤ R) (hu : u ≤ R) (hq : q ≤ R) (ha : a ≤ R) (hh : h ≤ R)
    (h₀ : 0<h) (h₂ : h≠2) {j : ℤ} {k : ℕ} (hj : j∈tGrid R A) (hk : k∈thetaGrid R) :
    ‖secondError s ((window l u q a).filter (fun n => n+h ≤ R)) h ((j:ℝ)/(R:ℝ)^3) ((k:ℝ)/(R:ℝ)^3)‖ ≤
      2*(C*Real.sqrt (R:ℝ)*(Real.log ((R:ℝ)+2))^2) := by
  have hc (b : Bool) :
      |coord b (secondError s ((window l u q a).filter (fun n => n+h ≤ R)) h ((j:ℝ)/(R:ℝ)^3) ((k:ℝ)/(R:ℝ)^3))| ≤
        C*Real.sqrt (R:ℝ)*(Real.log ((R:ℝ)+2))^2 := by
    let z : GridObs R := ((slots R l u q a h hl hu hq ha hh,j,k),b)
    have hz : z∈observationsWithCoordinate R A :=
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hj,hk⟩⟩,Finset.mem_univ _⟩
    have hx := hG z hz
    have hd : gridGap z=h := rfl
    simp only [gridTest,gridTolerance,hd,if_neg h₀.ne',if_neg h₂] at hx
    exact hx
  exact norm_le_of_coords (hc true) (hc false)

private theorem first_coeff {R n : ℕ} (hR : 1 ≤ R) (hn : n ≤ R) (s : Bits) :
    ‖((mask s n-w n:ℝ):ℂ)‖ ≤ Real.log ((R:ℝ)+2) := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hw := w_le hR hn
  have hs := mask_bounds s n
  have hl := Real.log_le_log (by exact_mod_cast (show 0<R by omega)) (by linarith : (R:ℝ) ≤ (R:ℝ)+2)
  exact abs_le.mpr ⟨by linarith only [hw,hs.1,hl],by linarith only [hw,hs.2,hl]⟩

private theorem pair_coeff {R n h : ℕ} (hR : 1 ≤ R) (hn : n+h ≤ R) (s : Bits) :
    ‖((mask s n*mask s (n+h)-w n*w (n+h):ℝ):ℂ)‖ ≤ 4*(Real.log ((R:ℝ)+2))^2 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  let L := Real.log ((R:ℝ)+2)
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h : 0 ≤ (R:ℝ) := by positivity
    linarith
  have hl : Real.log (R:ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast (show 0<R by omega)) (by linarith : (R:ℝ) ≤ (R:ℝ)+2)
  have hw₁ := (w_le hR (by omega : n ≤ R)).trans hl
  have hw₂ := (w_le hR hn).trans hl
  have hs₁ := mask_bounds s n
  have hs₂ := mask_bounds s (n+h)
  have hw := mul_le_mul hw₁ hw₂ (w_nonneg (n+h)) hL
  have hs : mask s n*mask s (n+h) ≤ (2*L)*(2*L) :=
    mul_le_mul (by linarith only [hs₁.2,hw₁]) (by linarith only [hs₂.2,hw₂]) hs₂.1 (by positivity)
  apply abs_le.mpr
  exact ⟨by nlinarith only [hw,mul_nonneg hs₁.1 hs₂.1,sq_nonneg L],
    by nlinarith only [hs,mul_nonneg (w_nonneg n) (w_nonneg (n+h))]⟩

private theorem mesh_budget {R : ℕ} (hR : 1 ≤ R) (L : ℝ) (hL : 0 ≤ L) :
    9*L/(R:ℝ) ≤ 9*Real.sqrt (R:ℝ)*L := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hs : 1 ≤ Real.sqrt (R:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hR'])
  calc
    _ ≤ 9*L/1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hR'
    _ = 9*1*L := by ring
    _ ≤ _ := by gcongr

theorem radius_of_grid {R A : ℕ} (hR : 1 ≤ R) {s : Bits} {C : ℝ} (hG : GridGood s A C R) :
    RadiusGood s A (2*C+36) R := by
  constructor
  · intro l u q a hl hu hq hqR ha t θ ht hθ hθ'
    let S := window l u q a
    let c := fun n : ℕ => ((mask s n-w n:ℝ):ℂ)
    let L := Real.log ((R:ℝ)+2)
    have hL : 0 ≤ L := by
      apply Real.log_nonneg
      have h : 0 ≤ (R:ℝ) := by positivity
      linarith
    have hs : S⊆Finset.Icc 1 R := GoldbachOffline.TwinShadowGrid.window_subset hu
    have hp := GoldbachOffline.TwinShadowGrid.norm_le_of_grid_bounds R A hR S hs c L
      (2*(C*Real.sqrt (R:ℝ)*L)) hL
      (fun n hn => first_coeff hR (Finset.mem_Icc.mp (hs hn)).2 s) ht hθ hθ'
      (fun j hj k hk => first_grid_bound hG hl hu hqR (ha.le.trans hqR) hj hk)
    have hb := mesh_budget hR L hL
    have hnonneg : 0 ≤ Real.sqrt (R:ℝ)*L := by positivity
    change ‖firstError s S t θ‖ ≤ (2*C+36)*Real.sqrt (R:ℝ)*L
    exact hp.trans (by nlinarith only [hb,hnonneg])
  · intro l u q a h hl hu hq hqR ha h0 h2 hh t θ ht hθ hθ'
    let W := window l u q a
    let S := W.filter (fun n => n+h ≤ R)
    let c := fun n : ℕ => ((mask s n*mask s (n+h)-w n*w (n+h):ℝ):ℂ)
    let L := Real.log ((R:ℝ)+2)
    have hs := (Finset.filter_subset _ _ : S⊆W).trans (GoldbachOffline.TwinShadowGrid.window_subset hu)
    have hp := GoldbachOffline.TwinShadowGrid.norm_le_of_grid_bounds R A hR S hs c (4*L^2)
      (2*(C*Real.sqrt (R:ℝ)*L^2)) (by positivity)
      (fun n hn => pair_coeff hR (Finset.mem_filter.mp hn).2 s) ht hθ hθ'
      (fun j hj k hk => second_grid_bound hG hl hu hqR (ha.le.trans hqR) hh h0 h2 hj hk)
    have hb := mesh_budget hR (4*L^2) (by positivity)
    change ‖secondError s S h t θ‖ ≤ (2*C+36)*Real.sqrt (R:ℝ)*L^2
    exact hp.trans (by nlinarith only [hb])

/-- The exact registered proposition from a single orientation with good dyadic grids. -/
theorem frozen_of_global_grid
    (hGlobal : ∃ s : Bits, ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ J : ℕ,
      ∀ j ≥ J, GridGood s A C (2^j)) : (by
  classical
  exact
    let w := fun n : ℕ => if 3<n ∧ Nat.Prime n then Real.log (n : ℝ) else 0
    let E := fun (t θ : ℝ) (n : ℕ) => Complex.exp
      (((t*Real.log (n : ℝ) + 2*Real.pi*θ*n : ℝ) : ℂ)*Complex.I)
    ∃ b : ℕ → ℝ,
      (∀ n, 0≤b n ∧ b n≤2*w n ∧ b n*b (n+2)=0) ∧
      ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, 4≤X₀ ∧ ∀ X≥X₀,
        ∀ l u q a : ℕ, l≤u → u≤X → 0<q → q≤X → a<q →
        ∀ t θ : ℝ, |t|≤(X : ℝ)^A → 0≤θ → θ≤1 →
          let W := (Finset.Ioc l u).filter (fun n => n % q=a)
          ‖∑ n ∈ W, ((b n-w n : ℝ) : ℂ)*E t θ n‖ ≤
            C*Real.sqrt (X : ℝ)*Real.log ((X : ℝ)+2) ∧
          ∀ h : ℕ, 0<h → h≠2 →
            ‖∑ n ∈ W.filter (fun n => n+h≤X),
              ((b n*b (n+h)-w n*w (n+h) : ℝ) : ℂ)*E t θ n‖ ≤
                C*Real.sqrt (X : ℝ)*(Real.log ((X : ℝ)+2))^2) := by
  obtain ⟨s,hs⟩ := hGlobal
  refine ⟨mask s,all_radii s ?_⟩
  intro A
  obtain ⟨C,hC,J,hJ⟩ := hs A
  refine ⟨2*C+36,by positivity,J,?_⟩
  intro j hj
  exact radius_of_grid (Nat.one_le_pow _ _ (by decide)) (hJ j hj)

end GoldbachOffline.TwinPairShadow
end
end ShadowPart9

section ShadowPart10
open Finset
open scoped BigOperators
noncomputable section
namespace GoldbachOffline.TwinPairShadow

open LinnikShiftShadow (Bits av varBudget)
open GoldbachOffline.TwinShadowGrid (observationsWithCoordinate observationsWithCoordinate_card_le)
open GoldbachOffline.TwinCubeUnion (simultaneously_at_own_dimensions PrefixSupported)
open GoldbachLocal.TwinMask (common_mask_of_finite_stages)
open GoldbachLocal.TwinNumerical (cutoff radius tail tail_sum_le_one threshold_one threshold_two)

abbrev Stage := ℕ × ℕ
abbrev StageObs := Σ p : Stage, GridObs (2^p.2)

def stageRows (S : Finset Stage) : Finset StageObs :=
  S.sigma (fun p => observationsWithCoordinate (2^p.2) p.1)

def stageC (A : ℕ) : ℝ := 64*Real.sqrt (2*(A:ℝ)+30)

private theorem stageC_pos (A : ℕ) : 0<stageC A := by unfold stageC; positivity

theorem finite_grid {N : ℕ} (hN : 3 ≤ N)
    (hvar : ∀ R ≥ N, varBudget (R+1) (linOsc R) ≤ 32*(R:ℝ)*Real.log (R:ℝ) ∧
      varBudget (R+1) (pairOsc R) ≤ 512*(R:ℝ)*(Real.log (R:ℝ))^3)
    (S : Finset Stage) (hS : ∀ p∈S, 1 ≤ p.2 ∧ N ≤ 2^p.2) :
    ∃ s : Bits, ∀ p∈S, GridGood s p.1 (stageC p.1) (2^p.2) := by
  classical
  let d := S.sup (fun p : Stage => 2^p.2+1)
  let m (z : StageObs) := 2^z.1.2+1
  let F (z : StageObs) := gridTest (2^z.1.2) z.2
  let c (z : StageObs) := gridCost (2^z.1.2) z.2
  let B (z : StageObs) := gridBudget (2^z.1.2) z.2
  let u (z : StageObs) := cutoff z.1.1 (radius z.1.2)
  have stage_mem (z : StageObs) (hz : z∈stageRows S) : z.1∈S := (mem_sigma.mp hz).1
  have hrad (z : StageObs) (hz : z∈stageRows S) : 3 ≤ 2^z.1.2 := hN.trans (hS z.1 (stage_mem z hz)).2
  have hd (z : StageObs) (hz : z∈stageRows S) : m z ≤ d :=
    Finset.le_sup (f := fun p : Stage => 2^p.2+1) (stage_mem z hz)
  have hF (z : StageObs) (_hz : z∈stageRows S) : PrefixSupported (m z) (F z) := by
    intro s t heq
    exact grid_prefix z.2 heq
  have hu (z : StageObs) (hz : z∈stageRows S) : 0<u z := by
    change 0<Real.sqrt ((2*(z.1.1:ℝ)+30)*Real.log (radius z.1.2))
    have h : (1:ℝ)<radius z.1.2 := by
      unfold radius
      exact_mod_cast (show 1<2^z.1.2 by have := hrad z hz; omega)
    exact Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos h))
  have hBudget : (∑ z∈stageRows S, 2*Real.exp (-(u z)^2)) ≤ 1 := by
    unfold stageRows
    rw [Finset.sum_sigma]
    calc
      _ ≤ ∑ p∈S, tail p.1 p.2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hR : 1 ≤ 2^p.2 := Nat.one_le_pow _ _ (by decide)
        have hCard : ((observationsWithCoordinate (2^p.2) p.1).card:ℝ) ≤ 384*(radius p.2)^(p.1+11) := by
          unfold radius
          exact_mod_cast observationsWithCoordinate_card_le (2^p.2) p.1 hR
        change (∑ z∈observationsWithCoordinate (2^p.2) p.1, 2*Real.exp (-(cutoff p.1 (radius p.2))^2)) ≤ _
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hCard (by positivity)
      _ ≤ _ := tail_sum_le_one S fun p hp => (hS p hp).1
  obtain ⟨s,hs⟩ := simultaneously_at_own_dimensions (stageRows S) d m hd F c B u hF hu hBudget
    (fun z hz => grid_budget_positive (hrad z hz) z.2)
    (fun z hz => grid_osc (2^z.1.2) (by have := hrad z hz; omega) z.2)
    (fun z hz => grid_variance (hrad z hz) z.2
      (hvar _ (hS z.1 (stage_mem z hz)).2).1 (hvar _ (hS z.1 (stage_mem z hz)).2).2)
  refine ⟨s,?_⟩
  intro p hp z hz
  have h := hs (⟨p,z⟩ : StageObs) (mem_sigma.mpr ⟨hp,hz⟩)
  change |gridTest (2^p.2) z s - av (2^p.2+1) (gridTest (2^p.2) z)| ≤
    2*cutoff p.1 (radius p.2)*gridBudget (2^p.2) z at h
  rw [grid_mean,sub_zero] at h
  refine h.trans ?_
  let R : ℕ := 2^p.2
  have he : radius p.2=(R:ℝ) := by simp [radius,R]
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (Nat.one_le_pow _ _ (by decide) : 1 ≤ R)
  rw [he]
  change 2*cutoff p.1 (R:ℝ)*gridBudget R z ≤ gridTolerance R z (stageC p.1)
  by_cases hh : gridGap z=0
  · simpa only [gridBudget,gridTolerance,if_pos hh,stageC] using threshold_one p.1 (R:ℝ) hR
  · simpa only [gridBudget,gridTolerance,if_neg hh,stageC] using threshold_two p.1 (R:ℝ) hR

theorem global_grid : ∃ s : Bits, ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ J : ℕ,
    ∀ j ≥ J, GridGood s A C (2^j) := by
  classical
  obtain ⟨N,hN,hvar⟩ := variance_eventually
  let J := max 1 (Nat.log 2 N+1)
  let Good (p : Stage) (s : Bits) : Prop := J ≤ p.2 → GridGood s p.1 (stageC p.1) (2^p.2)
  have hh (j : ℕ) (hj : J ≤ j) : 1 ≤ j ∧ N ≤ 2^j := by
    have h1 : 1 ≤ j := (le_max_left _ _).trans hj
    have hlog : Nat.log 2 N+1 ≤ j := (le_max_right _ _).trans hj
    exact ⟨h1,(Nat.lt_pow_succ_log_self (by decide : 1<2) N).le.trans
      (Nat.pow_le_pow_right (by decide : 0<2) hlog)⟩
  obtain ⟨s,hs⟩ := common_mask_of_finite_stages (fun p : Stage => 2^p.2+1) Good
    (fun p s t heq => by
      constructor <;> intro H hp z hz
      · rw [← grid_prefix z heq]; exact H hp z hz
      · rw [grid_prefix z heq]; exact H hp z hz)
    (fun S => by
      let U := S.filter (fun p : Stage => J ≤ p.2)
      obtain ⟨s,hs⟩ := finite_grid hN hvar U (fun p hp => hh p.2 (Finset.mem_filter.mp hp).2)
      exact ⟨s,fun p hp hJ => hs p (Finset.mem_filter.mpr ⟨hp,hJ⟩)⟩)
  exact ⟨s,fun A => ⟨stageC A,stageC_pos A,J,fun j hj => hs (A,j) hj⟩⟩

end GoldbachOffline.TwinPairShadow

theorem Conjectures.TwinPrimes.RedAGapTwoPairShadow : (by
  classical
  exact
    let w := fun n : ℕ => if 3<n ∧ Nat.Prime n then Real.log (n : ℝ) else 0
    let E := fun (t θ : ℝ) (n : ℕ) => Complex.exp
      (((t*Real.log (n : ℝ) + 2*Real.pi*θ*n : ℝ) : ℂ)*Complex.I)
    ∃ b : ℕ → ℝ,
      (∀ n, 0≤b n ∧ b n≤2*w n ∧ b n*b (n+2)=0) ∧
      ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, 4≤X₀ ∧ ∀ X≥X₀,
        ∀ l u q a : ℕ, l≤u → u≤X → 0<q → q≤X → a<q →
        ∀ t θ : ℝ, |t|≤(X : ℝ)^A → 0≤θ → θ≤1 →
          let W := (Finset.Ioc l u).filter (fun n => n % q=a)
          ‖∑ n ∈ W, ((b n-w n : ℝ) : ℂ)*E t θ n‖ ≤
            C*Real.sqrt (X : ℝ)*Real.log ((X : ℝ)+2) ∧
          ∀ h : ℕ, 0<h → h≠2 →
            ‖∑ n ∈ W.filter (fun n => n+h≤X),
              ((b n*b (n+h)-w n*w (n+h) : ℝ) : ℂ)*E t θ n‖ ≤
                C*Real.sqrt (X : ℝ)*(Real.log ((X : ℝ)+2))^2) :=
  GoldbachOffline.TwinPairShadow.frozen_of_global_grid GoldbachOffline.TwinPairShadow.global_grid

end
end ShadowPart10
