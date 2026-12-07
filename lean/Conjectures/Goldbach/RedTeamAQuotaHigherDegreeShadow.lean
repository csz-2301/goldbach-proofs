import Conjectures.Goldbach.RedTeamALinnikShiftShadow

/-!
# Higher-degree quota masses for the reflected prime weight

The same random reflection weight also tracks the weighted masses of the
`k`-element prime sets (`k = 3, 4`) whose sum falls in a quota window of width
two. Each bit moves such a mass by at most `O(n^(k-2) log^k n)`, since the sets
through a fixed vertex are determined by `k-2` free vertices up to two choices.
Only sets containing a complete reflection pair (or the midpoint) are biased,
and there are `O(n^(k-2))` of them.
-/

open Finset Real
open scoped BigOperators

namespace QuotaHigherDegreeShadow
open LinnikShiftShadow

theorem av_indep (d i : ℕ) (hi : i < d) (f : Bool → ℝ) (G : Bits → ℝ)
    (hG : ∀ s t : Bits, (∀ j, j ≠ i → s j = t j) → G s = G t) :
    av d (fun s => f (s i) * G s) = (f false + f true)/2 * av d G := by
  induction d generalizing i G with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      have e (s : Bits) : G (prepend true s) = G (prepend false s) := by
        apply hG
        intro j hj
        cases j with
        | zero => exact absurd rfl hj
        | succ j => rfl
      show (av d (fun s => f false * G (prepend false s)) +
          av d (fun s => f true * G (prepend true s)))/2 =
        (f false + f true)/2 * ((av d (fun s => G (prepend false s)) +
          av d (fun s => G (prepend true s)))/2)
      simp only [e]
      rw [av_mul, av_mul]
      ring
    | succ i =>
      have tr (b : Bool) : ∀ s t : Bits, (∀ j, j ≠ i → s j = t j) →
          G (prepend b s) = G (prepend b t) := by
        intro s t e
        apply hG
        intro j hj
        cases j with
        | zero => rfl
        | succ j => exact e j (by omega)
      show (av d (fun s => f (s i) * G (prepend false s)) +
          av d (fun s => f (s i) * G (prepend true s)))/2 =
        (f false + f true)/2 * ((av d (fun s => G (prepend false s)) +
          av d (fun s => G (prepend true s)))/2)
      rw [ih i (by omega) _ (tr false), ih i (by omega) _ (tr true)]
      ring

theorem av_prod (d : ℕ) (o : ℕ → ℕ) (g : ℕ → Bool → ℝ) (J : Finset ℕ)
    (ho : ∀ p ∈ J, o p < d) (hinj : ∀ p ∈ J, ∀ q ∈ J, o p = o q → p = q) :
    av d (fun s => ∏ p ∈ J, g p (s (o p))) = ∏ p ∈ J, (g p false + g p true)/2 := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have hoJ : ∀ p ∈ J, o p < d := fun p hp => ho p (mem_insert_of_mem hp)
    have hiJ : ∀ p ∈ J, ∀ q ∈ J, o p = o q → p = q := fun p hp q hq =>
      hinj p (mem_insert_of_mem hp) q (mem_insert_of_mem hq)
    simp only [prod_insert ha]
    rw [av_indep d (o a) (ho a (mem_insert_self a J)) (g a), ih hoJ hiJ]
    intro s t e
    apply prod_congr rfl
    intro p hp
    have hne : o p ≠ o a := fun hpa => ha (by
      rw [← hinj p (mem_insert_of_mem hp) a (mem_insert_self a J) hpa]; exact hp)
    rw [e (o p) hne]

theorem av_prod_h {n : ℕ} (J : Finset ℕ) (hJ : ∀ p ∈ J, p ≤ n ∧ n - p ∉ J) :
    av (n+1) (fun s => ∏ p ∈ J, h n s p) = ∏ p ∈ J, w n p := by
  have e := av_prod (n+1) (orb n) (fun p b => base n p * factor b (side n p)) J
    (fun p _ => Nat.lt_succ_of_le (orb_le n p)) (fun p hp q hq hpq => by
      rcases (orbit_eq (hJ p hp).1 (hJ q hq).1).mp hpq with hh | hh
      · exact hh
      · exact ((hJ p hp).2 (by rw [show n - p = q by omega]; exact hq)).elim)
  have e2 : (fun s => ∏ p ∈ J, h n s p) =
      (fun s => ∏ p ∈ J, (fun p b => base n p * factor b (side n p)) p (s (orb n p))) := rfl
  rw [e2, e]
  apply prod_congr rfl
  intro p hp
  have hb : base n p = w n p := by
    have : 2*p ≠ n := fun h2 => (hJ p hp).2 (by rw [show n - p = p by omega]; exact hp)
    simp [base, this]
  have fm := factor_mean (side n p)
  show (base n p * factor false (side n p) + base n p * factor true (side n p))/2 = w n p
  rw [← hb]
  linear_combination (base n p) * fm

def win (N j c Q : ℕ) : Finset (Finset ℕ) :=
  ((range N).powersetCard j).filter (fun T => Q ≤ (∑ p ∈ T, p) + c + 2 ∧ (∑ p ∈ T, p) + c < Q)

theorem win_card (N j c Q : ℕ) (hj : 1 ≤ j) : (win N j c Q).card ≤ 2 * N^(j-1) := by
  classical
  have key : ∀ S ∈ win N j c Q, S.sup id ∈ S ∧
      S.erase (S.sup id) ∈ (range N).powersetCard (j-1) := by
    intro S hS
    obtain ⟨h1, -⟩ := mem_filter.mp hS
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp h1
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx, hxe⟩ := exists_mem_eq_sup S hne id
    have hm : S.sup id ∈ S := by rw [hxe]; exact hx
    exact ⟨hm, mem_powersetCard.mpr ⟨(erase_subset _ _).trans hsub,
      by rw [card_erase_of_mem hm, hcard]⟩⟩
  have := card_le_mul_card_image_of_maps_to (f := fun S => S.erase (S.sup id))
    (s := win N j c Q) (t := (range N).powersetCard (j-1)) (fun S hS => (key S hS).2) 2
    (fun T _ => by
      have sub : (win N j c Q).filter (fun S => S.erase (S.sup id) = T) ⊆
          (Ico (Q - 2 - (∑ p ∈ T, p) - c) (Q - (∑ p ∈ T, p) - c)).image
            (fun x => insert x T) := by
        intro S hS
        obtain ⟨hS1, hST⟩ := mem_filter.mp hS
        obtain ⟨-, hw1, hw2⟩ := mem_filter.mp hS1
        have hm := (key S hS1).1
        have hsum := add_sum_erase S id hm
        rw [hST] at hsum
        simp only [id_eq] at hsum
        refine mem_image.mpr ⟨S.sup id, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [← hST]
        exact insert_erase hm
      calc _ ≤ _ := card_le_card sub
        _ ≤ _ := card_image_le
        _ ≤ 2 := by rw [Nat.card_Ico]; omega)
  rw [card_powersetCard, card_range] at this
  exact this.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))

theorem contain_card (N : ℕ) (U : Finset ℕ) (hU : U ⊆ range N) (A : Finset ℕ) (k Q : ℕ)
    (hk : A.card < k) :
    (((U.powersetCard k).filter (fun J => Q ≤ (∑ p ∈ J, p) + 2 ∧ (∑ p ∈ J, p) < Q)).filter
      (fun J => A ⊆ J)).card ≤ 2 * N^(k - A.card - 1) := by
  classical
  refine le_trans (card_le_card_of_injOn (fun J => J \ A) (t := win N (k - A.card) (∑ p ∈ A, p) Q)
    ?_ ?_) (win_card _ _ _ _ (by omega))
  · intro J hJ
    beta_reduce
    have hJ' := mem_coe.mp hJ
    obtain ⟨hJ1, hAJ⟩ := mem_filter.mp hJ'
    obtain ⟨hJ2, hw1, hw2⟩ := mem_filter.mp hJ1
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hJ2
    have hs := sum_sdiff (f := fun p => p) hAJ
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans (hsub.trans hU),
      by rw [card_sdiff_of_subset hAJ, hcard]⟩, by omega, by omega⟩
  · intro J hJ J' hJ' e
    have h1 := (mem_filter.mp (mem_coe.mp hJ)).2
    have h2 := (mem_filter.mp (mem_coe.mp hJ')).2
    rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2]
    exact congrArg (A ∪ ·) e

def P (n : ℕ) : Finset ℕ := (Icc 3 n).filter Nat.Prime

def F (n k Q : ℕ) : Finset (Finset ℕ) :=
  ((P n).powersetCard k).filter (fun J => Q ≤ (∑ p ∈ J, p) + 2 ∧ (∑ p ∈ J, p) < Q)

noncomputable def B (n k Q : ℕ) (v : ℕ → ℝ) : ℝ := ∑ J ∈ F n k Q, ∏ p ∈ J, v p

theorem P_sub (n : ℕ) : P n ⊆ range (n+1) := fun p hp => by
  simp only [P, mem_filter, mem_Icc] at hp
  exact mem_range.mpr (by omega)

theorem F_le {n k Q : ℕ} {J : Finset ℕ} (hJ : J ∈ F n k Q) : J.card = k ∧ ∀ p ∈ J, p ≤ n := by
  obtain ⟨h1, -⟩ := mem_filter.mp hJ
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp h1
  exact ⟨hc, fun p hp => by have := mem_range.mp (P_sub n (hs hp)); omega⟩

theorem F_contain (n k Q : ℕ) (A : Finset ℕ) (hk : A.card < k) :
    ((F n k Q).filter (fun J => A ⊆ J)).card ≤ 2 * (n+1)^(k - A.card - 1) :=
  contain_card (n+1) (P n) (P_sub n) A k Q hk

theorem prod_h_bounds {n : ℕ} (hn : 1 ≤ n) (s : Bits) (J : Finset ℕ) :
    0 ≤ ∏ p ∈ J, h n s p ∧ ∏ p ∈ J, h n s p ≤ (2*log n)^J.card := by
  refine ⟨prod_nonneg fun p _ => (h_bounds hn s p).1, ?_⟩
  rw [← prod_const]
  exact prod_le_prod₀ (fun p _ => (h_bounds hn s p).1)
    (fun p _ => by linarith [(h_bounds hn s p).2, (w_bounds hn p).2])

theorem prod_w_bounds {n : ℕ} (hn : 1 ≤ n) (J : Finset ℕ) :
    0 ≤ ∏ p ∈ J, w n p ∧ ∏ p ∈ J, w n p ≤ (log n)^J.card := by
  refine ⟨prod_nonneg fun p _ => (w_bounds hn p).1, ?_⟩
  rw [← prod_const]
  exact prod_le_prod₀ (fun p _ => (w_bounds hn p).1) (fun p _ => (w_bounds hn p).2)

noncomputable def bOsc (n k : ℕ) : ℝ := 4*((n:ℝ)+1)^(k-2) * (2*log n)^k

theorem B_osc {n : ℕ} (hn : 1 ≤ n) (k Q : ℕ) (hk : 2 ≤ k) :
    Osc (n+1) (fun _ => bOsc n k) (fun s => B n k Q (h n s)) := by
  classical
  intro i hi s t eq
  have hln : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  let D := (F n k Q).filter (fun J => i ∈ J ∨ n - i ∈ J)
  have hD : D.card ≤ 4*(n+1)^(k-2) := by
    have e1 := F_contain n k Q {i} (by simp; omega)
    have e2 := F_contain n k Q {n-i} (by simp; omega)
    simp only [card_singleton, singleton_subset_iff] at e1 e2
    calc D.card ≤ ((F n k Q).filter (fun J => i ∈ J)).card +
          ((F n k Q).filter (fun J => n - i ∈ J)).card := by
          dsimp only [D]; rw [filter_or]; exact card_union_le _ _
      _ ≤ 2*(n+1)^(k-1-1) + 2*(n+1)^(k-1-1) := add_le_add e1 e2
      _ = 4*(n+1)^(k-2) := by rw [show k-1-1 = k-2 by omega]; ring
  have q := sum_diff_bound (F n k Q) D (fun J => ∏ p ∈ J, h n s p)
    (fun J => ∏ p ∈ J, h n t p) ((2*log n)^k) (by positivity) (fun J hJ => by
      have a := prod_h_bounds hn s J
      have b := prod_h_bounds hn t J
      rw [(F_le hJ).1] at a b
      exact abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩) (fun J hJ hJD => by
      apply prod_congr rfl
      intro p hp
      have hpn := (F_le hJ).2 p hp
      have hni : orb n p ≠ i := by
        have nn : ¬ (i ∈ J ∨ n - i ∈ J) := fun hh => hJD (mem_filter.mpr ⟨hJ, hh⟩)
        intro e
        have : p = i ∨ p = n - i := by unfold orb at e; omega
        rcases this with rfl | rfl
        · exact nn (Or.inl hp)
        · exact nn (Or.inr hp)
      simp only [h, eq _ hni])
  have hDR : (D.card:ℝ) ≤ 4*((n:ℝ)+1)^(k-2) := by exact_mod_cast hD
  calc |B n k Q (h n s) - B n k Q (h n t)| ≤ D.card * (2*log n)^k := q
    _ ≤ _ := by unfold bOsc; exact mul_le_mul_of_nonneg_right hDR (by positivity)

theorem B_var (n k : ℕ) : varBudget (n+1) (fun _ => bOsc n k) ≤ (bOsc n k * sqrt (n+1:ℕ))^2 := by
  have sqr := Real.sq_sqrt (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)
  simp only [varBudget, sum_const, card_range, nsmul_eq_mul, mul_pow, sqr]
  exact le_of_eq (by ring)

theorem B_bias {n : ℕ} (hn : 1 ≤ n) (k Q : ℕ) (hk : 3 ≤ k) :
    |av (n+1) (fun s => B n k Q (h n s)) - B n k Q (w n)| ≤
      4*((n:ℝ)+1)^(k-2) * (2*log n)^k := by
  classical
  have hln : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  unfold B
  rw [av_sum]
  let D1 := (F n k Q).filter (fun J => n/2 ∈ J)
  let D2 := ((range (n+1)).filter (fun p => 2*p ≠ n)).biUnion
    (fun p => (F n k Q).filter (fun J => p ∈ J ∧ n - p ∈ J))
  have c1 : D1.card ≤ 2*(n+1)^(k-2) := by
    have e := F_contain n k Q {n/2} (by simp; omega)
    simp only [card_singleton, singleton_subset_iff] at e
    rw [show k-1-1 = k-2 by omega] at e
    exact e
  have c2 : D2.card ≤ 2*(n+1)^(k-2) := by
    have := card_biUnion_le_card_mul ((range (n+1)).filter (fun p => 2*p ≠ n))
      (fun p => (F n k Q).filter (fun J => p ∈ J ∧ n - p ∈ J)) (2*(n+1)^(k-3)) (fun p hp => by
        have hp2 : 2*p ≠ n := (mem_filter.mp hp).2
        have hc : ({p, n-p} : Finset ℕ).card = 2 := card_pair (by omega)
        have e := F_contain n k Q {p, n-p} (by omega)
        rw [hc, show k - 2 - 1 = k-3 by omega] at e
        refine (card_le_card ?_).trans e
        intro J hJ
        obtain ⟨hJ1, a, b⟩ := mem_filter.mp hJ
        exact mem_filter.mpr ⟨hJ1, insert_subset a (singleton_subset_iff.mpr b)⟩)
    calc D2.card ≤ _ := this
      _ ≤ (n+1) * (2*(n+1)^(k-3)) :=
          Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_range _).le)
      _ = 2*(n+1)^(k-2) := by rw [show k-2 = (k-3)+1 by omega, pow_succ]; ring
  have q := sum_diff_bound (F n k Q) (D1 ∪ D2)
    (fun J => av (n+1) (fun s => ∏ p ∈ J, h n s p)) (fun J => ∏ p ∈ J, w n p)
    ((2*log n)^k) (by positivity) (fun J hJ => by
      have cJ := (F_le hJ).1
      have a := av_mono (n+1) (f := fun _ => (0:ℝ)) (g := fun s => ∏ p ∈ J, h n s p)
        (fun s => (prod_h_bounds hn s J).1)
      have b := av_mono (n+1) (f := fun s => ∏ p ∈ J, h n s p) (g := fun _ => (2*log n)^k)
        (fun s => by have := (prod_h_bounds hn s J).2; rwa [cJ] at this)
      rw [av_const] at a b
      have c := prod_w_bounds hn J
      rw [cJ] at c
      have : (log n)^k ≤ (2*log n)^k := pow_le_pow_left₀ hln (by linarith) k
      exact abs_le.mpr ⟨by linarith [c.2], by linarith [c.1]⟩) (fun J hJ hJD => by
      apply av_prod_h J
      intro p hp
      have hpn := (F_le hJ).2 p hp
      refine ⟨hpn, fun hq => hJD ?_⟩
      by_cases h2 : 2*p = n
      · exact mem_union_left _ (mem_filter.mpr ⟨hJ, by rw [show n/2 = p by omega]; exact hp⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr
          ⟨mem_range.mpr (by omega), h2⟩, mem_filter.mpr ⟨hJ, hp, hq⟩⟩))
  have cR : ((D1 ∪ D2).card : ℝ) ≤ 4*((n:ℝ)+1)^(k-2) := by
    have := (card_union_le D1 D2).trans (add_le_add c1 c2)
    have h' : ((D1 ∪ D2).card:ℝ) ≤ ((2*(n+1)^(k-2) + 2*(n+1)^(k-2) : ℕ):ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  exact q.trans (mul_le_mul_of_nonneg_right cR (by positivity))

abbrev Obs2 := Observation ⊕ (ℕ × ℕ)

def observations2 (n : ℕ) : Finset Obs2 :=
  (observations n).disjSum ((Icc 3 4) ×ˢ (range (4*n+3)))

noncomputable def obs2 (n : ℕ) : Obs2 → Bits → ℝ
  | .inl o => obs n o
  | .inr (k, Q) => fun s => B n k Q (h n s)

noncomputable def oscBound2 (n : ℕ) : Obs2 → ℕ → ℝ
  | .inl o => oscBound n o
  | .inr (k, _) => fun _ => bOsc n k

noncomputable def scale2 (n : ℕ) : Obs2 → ℝ
  | .inl o => scale n o
  | .inr (k, _) => bOsc n k * sqrt (n+1:ℕ)

theorem sample2 {n : ℕ} (hn : 16 ≤ n) : ∃ s, ∀ i ∈ observations2 n,
    |obs2 n i s - av (n+1) (obs2 n i)| ≤ (4*sqrt (log n)) * scale2 n i := by
  have h1 : 1 ≤ n := by omega
  have hpos : 0 < log (n:ℝ) := by linarith [log_large hn]
  have hnR : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hcard : (observations2 n).card = (2*n+1 + n^2*2) + 2*(4*n+3) := by
    simp [observations2, observations]
  have sm : 2*((observations2 n).card:ℝ) ≤ exp ((2*sqrt (log n))^2) := by
    rw [mul_pow, sq_sqrt hpos.le]
    have ec : exp ((2:ℝ)^2 * log n) = (n:ℝ)^4 := by
      rw [show (2:ℝ)^2 = (4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [ec, hcard]
    push_cast
    have s4 : 16*(n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    have s3 : 256*(n:ℝ)^2 ≤ (n:ℝ)^4 := by nlinarith
    nlinarith
  obtain ⟨s,hs⟩ := simultaneously (observations2 n) (n+1) (obs2 n) (oscBound2 n) (scale2 n)
    (2*sqrt (log n)) (by positivity) sm (fun i _ => by
      rcases i with (m | ⟨j,b⟩) | ⟨k,Q⟩ <;> dsimp [scale2, scale, bOsc] <;> positivity)
      (fun i hi => by
      rcases i with (m | ⟨j,b⟩) | ⟨k,Q⟩
      · exact repl_osc h1 m
      · exact linear_osc h1 _ (row_bound n j b)
      · obtain ⟨hk, -⟩ := mem_product.mp (inr_mem_disjSum.mp hi)
        exact B_osc h1 k Q (by have := mem_Icc.mp hk; omega)) (fun i _ => by
      rcases i with (m | ⟨j,b⟩) | ⟨k,Q⟩
      · exact repl_var n m
      · exact linear_var h1
      · exact B_var n k)
  exact ⟨s, fun i hi => (hs i hi).trans_eq (by ring)⟩

theorem B_size {n : ℕ} (hn : 16 ≤ n) (j : ℕ) :
    (4*sqrt (log n))*(bOsc n (j+2) * sqrt (n+1:ℕ)) + 4*((n:ℝ)+1)^j*(2*log n)^(j+2) ≤
      36*((2*(n:ℝ))^j*(2*log n)^(j+2))*(log n*sqrt n) := by
  have hl := log_large hn
  have hlog : sqrt (log n) ≤ log n := sqrt_le_iff.mpr
    ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤log (n:ℝ) by linarith)]⟩
  have hs : sqrt (n+1:ℕ) ≤ 2*sqrt (n:ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      sqrt_succ_bound (a:=(n:ℝ)) (by exact_mod_cast (show 1 ≤ n by omega))
  have hN : 1 ≤ sqrt (n:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : ((n:ℝ)+1)^j ≤ (2*(n:ℝ))^j := pow_le_pow_left₀ (by positivity) (by linarith) j
  have Z : 4*sqrt (log n)*sqrt (n+1:ℕ) + 1 ≤ 9*(log n*sqrt n) := by
    have m1 := mul_le_mul hlog hs (sqrt_nonneg _) (by linarith)
    have m2 := mul_le_mul hl hN zero_le_one (by linarith)
    nlinarith
  have X0 : 0 ≤ (2*log (n:ℝ))^(j+2) := by positivity
  have Y : ((n:ℝ)+1)^j*(2*log n)^(j+2) ≤ (2*(n:ℝ))^j*(2*log n)^(j+2) :=
    mul_le_mul_of_nonneg_right hp X0
  unfold bOsc
  rw [show j+2-2 = j by omega]
  have W0 : 0 ≤ 4*sqrt (log n)*sqrt (n+1:ℕ) + 1 := by positivity
  calc _ = 4*(((n:ℝ)+1)^j*(2*log n)^(j+2))*(4*sqrt (log n)*sqrt (n+1:ℕ)+1) := by ring
    _ ≤ 4*((2*(n:ℝ))^j*(2*log n)^(j+2))*(9*(log n*sqrt n)) := by
        apply mul_le_mul (by linarith) Z W0 (by positivity)
    _ = _ := by ring

theorem rpow_split {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (n:ℝ)^(((j+2:ℕ):ℝ)-3/2) = (n:ℝ)^j * sqrt n := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [show (((j+2:ℕ):ℝ)-3/2) = (j:ℝ) + 1/2 by push_cast; ring, rpow_add hpos, rpow_natCast,
    sqrt_eq_rpow]

theorem result2 {n : ℕ} (hn : 16 ≤ n) : ∃ s : Bits,
    (∀ t : ℝ, ‖fourier n (fun k => h n s k - w n k) t‖ ≤ 256*sqrt n*(log n)^2) ∧
    (∀ m ≤ 2*n, m ≠ n → |repl n m s - orig n m| ≤
      256*(log n)^2*(1+sqrt ((pairs n m).card * log n))) ∧
    (∀ j Q : ℕ, 1 ≤ j → j ≤ 2 → Q ≤ 4*n+2 →
      |B n (j+2) Q (h n s) - B n (j+2) Q (w n)| ≤
        36*((2*(n:ℝ))^j*(2*log n)^(j+2))*(log n*sqrt n)) := by
  have h1 : 1 ≤ n := by omega
  obtain ⟨s,hs⟩ := sample2 hn
  refine ⟨s, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨j,hj,hclose⟩ := near_grid h1 t
    let f := fun k => h n s k - w n k
    have hb (k : ℕ) : |f k| ≤ log n := by
      dsimp [f]
      exact abs_le.mpr ⟨by linarith [(h_bounds h1 s k).1,(w_bounds h1 k).2],
                         by linarith [(h_bounds h1 s k).2,(w_bounds h1 k).2]⟩
    have point (b : Bool) : |coord b (fourier n f (grid n j))| ≤ 33*sqrt n*(log n)^2 := by
      rw [grid_coord]
      have hmem : (Sum.inl (Sum.inr (j,b)) : Obs2) ∈ observations2 n :=
        inl_mem_disjSum.mpr (by simp [observations,hj])
      have hh := hs (.inl (.inr (j,b))) hmem
      change |linear n (row n j b) s - av (n+1) (linear n (row n j b))| ≤ _ at hh
      have sz := (show _ ≤ _ from hh.trans (lin_size hn))
      have lb := linear_bias h1 _ (row_bound n j b)
      have tr := abs_sub_le (linear n (row n j b) s) (av (n+1) (linear n (row n j b)))
        (linearOrig n (row n j b))
      linarith [log_scale hn]
    have re := point false
    have im := point true
    change |(fourier n f (grid n j)).re| ≤ _ at re
    change |(fourier n f (grid n j)).im| ≤ _ at im
    have d := fourier_lipschitz h1 f hb (Int.fract t) (grid n j) hclose
    have tri := norm_add_le (fourier n f (Int.fract t)-fourier n f (grid n j))
      (fourier n f (grid n j))
    rw [sub_add_cancel] at tri
    rw [fourier_fract]
    linarith [Complex.norm_le_abs_re_add_abs_im (fourier n f (grid n j)),log_scale hn,
      mul_nonneg (sqrt_nonneg (n:ℝ)) (sq_nonneg (log (n:ℝ)))]
  · intro m hm hmn
    by_cases hp : 0 < (pairs n m).card
    · have mem : (Sum.inl (Sum.inl m) : Obs2) ∈ observations2 n :=
        inl_mem_disjSum.mpr (inl_mem_disjSum.mpr (mem_range.mpr (by omega)))
      have hh := hs (.inl (.inl m)) mem
      change |repl n m s - av (n+1) (repl n m)| ≤ _ at hh
      have tr := abs_sub_le (repl n m s) (av (n+1) (repl n m)) (orig n m)
      exact tr.trans ((add_le_add hh (repl_bias h1 hmn)).trans (conv_size hn hp))
    · have empty : pairs n m = ∅ := card_eq_zero.mp (by omega)
      simp [repl,orig,empty]
      positivity
  · intro j Q hj1 hj2 hQ
    have mem : (Sum.inr (j+2,Q) : Obs2) ∈ observations2 n :=
      inr_mem_disjSum.mpr (mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_range.mpr (by omega)⟩)
    have hh := hs (.inr (j+2,Q)) mem
    change |B n (j+2) Q (h n s) - av (n+1) (fun s => B n (j+2) Q (h n s))| ≤
      (4*sqrt (log n)) * (bOsc n (j+2) * sqrt (n+1:ℕ)) at hh
    have bb := B_bias h1 (j+2) Q (by omega)
    rw [show j+2-2 = j by omega] at bb
    have tr := abs_sub_le (B n (j+2) Q (h n s)) (av (n+1) (fun s => B n (j+2) Q (h n s)))
      (B n (j+2) Q (w n))
    have sz := B_size hn j
    linarith

end QuotaHigherDegreeShadow

theorem Conjectures.Goldbach.RedTeamAQuotaHigherDegreeShadow : (
by
  classical
  exact
    let e := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
    let w := fun n p : ℕ => if p ≤ n ∧ p.Prime then Real.log p else 0
    let rep := fun (v : ℕ → ℝ) (m : ℕ) => ∑ k ∈ Finset.range (m+1), v k * v (m-k)
    let pairs := fun n m : ℕ => ((Finset.range (m+1)).filter (fun k =>
      k ≤ n ∧ m-k ≤ n ∧ k.Prime ∧ (m-k).Prime)).card
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      ∃ h : ℕ → ℝ, (∀ k, 0 ≤ h k ∧ h k ≤ 2*w n k) ∧ rep h n = 0 ∧
        (∀ t : ℝ, ‖∑ k ∈ Finset.range (n+1), ((h k - w n k : ℝ) : ℂ)*e (k*t)‖
          ≤ C * Real.sqrt n * (Real.log n)^2) ∧
        (∀ m ≤ 2*n, m ≠ n →
          |rep h m - rep (w n) m| ≤ C*(Real.log n)^2 *
            (1 + Real.sqrt ((pairs n m:ℝ)*Real.log n))) ∧
        (∀ k Q : ℕ, (k = 3 ∨ k = 4) → Q ≤ 4*n+2 →
          let F := (((Finset.Icc 3 n).filter Nat.Prime).powersetCard k).filter (fun J =>
            let s := ∑ p ∈ J, p
            Q ≤ s+2 ∧ s < Q)
          let B := fun v : ℕ → ℝ => ∑ J ∈ F, ∏ p ∈ J, v p
          |B h - B (w n)| ≤ C*(n:ℝ)^((k:ℝ)-3/2)*(Real.log n)^(k+1))
) := by
  classical
  refine ⟨4096, by norm_num, 16, ?_⟩
  intro n hn _
  have h1 : 1 ≤ n := by omega
  obtain ⟨s, hf, hr, hB⟩ := QuotaHigherDegreeShadow.result2 hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1)
  have hSL := mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (sq_nonneg (Real.log n))
  have bump : ∀ X : ℝ, 0 ≤ X → 256*(Real.log n)^2*(1+X) ≤ 4096*(Real.log n)^2*(1+X) :=
    fun X hX => by
      have := mul_nonneg (sq_nonneg (Real.log (n:ℝ))) (show 0 ≤ 1 + X by linarith)
      nlinarith
  refine ⟨LinnikShiftShadow.h n s, fun k => LinnikShiftShadow.h_bounds h1 s k, ?_,
    fun t => (hf t).trans (by nlinarith), ?_, ?_⟩
  · apply Finset.sum_eq_zero
    intro k hk
    exact LinnikShiftShadow.killed n s k (by simpa using hk)
  · intro m hm hmn
    have hw (k : ℕ) (hk : ¬(k ≤ n ∧ k.Prime)) : LinnikShiftShadow.w n k = 0 := by
      simp [LinnikShiftShadow.w,hk]
    have hs (k : ℕ) (hk : ¬(k ≤ n ∧ k.Prime)) : LinnikShiftShadow.h n s k = 0 := by
      have b := LinnikShiftShadow.h_bounds h1 s k
      rw [hw k hk] at b
      linarith [b.1,b.2]
    change |(∑ k ∈ Finset.range (m+1), LinnikShiftShadow.h n s k * LinnikShiftShadow.h n s (m-k)) -
      ∑ k ∈ Finset.range (m+1), LinnikShiftShadow.w n k * LinnikShiftShadow.w n (m-k)| ≤ _
    rw [LinnikShiftShadow.unfiltered n m _ hs, LinnikShiftShadow.unfiltered n m _ hw]
    exact (hr m hm hmn).trans (bump _ (Real.sqrt_nonneg _))
  · intro k Q hk hQ
    obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ 2 := by omega
    have b := hB j Q hj1 hj2 hQ
    show |QuotaHigherDegreeShadow.B n (j+2) Q (LinnikShiftShadow.h n s) -
      QuotaHigherDegreeShadow.B n (j+2) Q (LinnikShiftShadow.w n)| ≤
        4096 * (n:ℝ)^(((j+2:ℕ):ℝ)-3/2) * (Real.log n)^(j+2+1)
    rw [QuotaHigherDegreeShadow.rpow_split h1]
    have e : 36*((2*(n:ℝ))^j*(2*Real.log n)^(j+2))*(Real.log n*Real.sqrt n) =
        (36*(2^j*2^(j+2))) * ((n:ℝ)^j*Real.sqrt n*(Real.log n)^(j+2+1)) := by
      rw [mul_pow, mul_pow]; ring
    have c : (36:ℝ)*(2^j*2^(j+2)) ≤ 4096 := by
      have a1 : (2:ℝ)^j ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hj2
      have a2 : (2:ℝ)^(j+2) ≤ 2^4 := pow_le_pow_right₀ (by norm_num) (by omega)
      have a3 := mul_le_mul a1 a2 (by positivity) (by norm_num)
      norm_num at a3
      linarith
    rw [e] at b
    have nn : 0 ≤ (n:ℝ)^j*Real.sqrt n*(Real.log n)^(j+2+1) := by positivity
    calc _ ≤ _ := b
      _ ≤ 4096 * ((n:ℝ)^j*Real.sqrt n*(Real.log n)^(j+2+1)) := mul_le_mul_of_nonneg_right c nn
      _ = _ := by ring
