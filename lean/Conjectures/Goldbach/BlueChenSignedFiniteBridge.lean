import Mathlib

/- Based on the signed Chen inequality proposed by Visio-Vanitas in
   goldbach-proofs discussion 8232. The argument below handles a singleton
   band by removing its sole prime once, then looking for a second small factor. -/
namespace ChenParityBound

open ArithmeticFunction Finset
open scoped Classical

abbrev rough (z n : ℕ) := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p

abbrev band (z u n : ℕ) := n.primeFactors.filter (fun q => z ≤ q ∧ q < u)

abbrev p3 (z u n : ℕ) := rough z n ∧ cardFactors n = 3 ∧ (band z u n).card = 1 ∧
  ∀ q ∈ band z u n, ¬ q ^ 2 ∣ n

abbrev badSquare (z u n : ℕ) := rough z n ∧
  ∃ q : ℕ, q.Prime ∧ z ≤ q ∧ q < u ∧ q ^ 2 ∣ n

noncomputable def flag (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

lemma flag_nonneg (P : Prop) [Decidable P] : 0 ≤ flag P := by
  unfold flag
  split <;> norm_num

lemma small {m u : ℕ} (hm : m ≠ 0) (hu : 2 ≤ u) (hmu : m < u^3)
    (hΩ : 3 ≤ cardFactors m) : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q < u := by
  by_contra! h
  have lower (l : List ℕ) (hl : ∀ p ∈ l, u ≤ p) : u ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p t ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl p (by simp)) (ih fun r hr => hl r (by simp [hr]))
  have hlen : cardFactors m = m.primeFactorsList.length := by simp [cardFactors_apply]
  have hh := lower m.primeFactorsList (fun p hp => by
    obtain ⟨hp', hd⟩ := (Nat.mem_primeFactorsList hm).mp hp
    exact h p hp' hd)
  rw [Nat.prod_primeFactorsList hm, ← hlen] at hh
  exact hmu.not_ge ((Nat.pow_le_pow_right (by omega : 0 < u) hΩ).trans hh)

lemma divide {z n q : ℕ} (hr : rough z n) (hq : q ∣ n) : rough z (n/q) := by
  have he := Nat.mul_div_cancel' hq
  refine ⟨fun h => hr.1 (by rw [← he, h, mul_zero]), ?_⟩
  intro r hp hd
  exact hr.2 r hp (hd.trans (Nat.div_dvd_of_dvd hq))

lemma singleton {z u n : ℕ} (hu : 2 ≤ u) (hn : n < u^3) (hr : rough z n)
    (hΩ : 3 ≤ cardFactors n) (hc : (band z u n).card ≤ 1) :
    (band z u n).card = 1 ∧ (p3 z u n ∨ badSquare z u n) := by
  obtain ⟨q, hp, hd, hlt⟩ := small hr.1 hu hn hΩ
  have qmem : q ∈ band z u n := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hr.1⟩, hr.2 q hp hd,hlt⟩
  have hc' := le_antisymm hc (one_le_card.mpr ⟨q,qmem⟩)
  refine ⟨hc', ?_⟩
  by_cases hb : badSquare z u n
  · exact Or.inr hb
  have noSq (r) (h : r ∈ band z u n) : ¬ r^2 ∣ n := by
    obtain ⟨hm, hl, hu'⟩ := mem_filter.mp h
    exact fun hd' => hb ⟨hr,r,Nat.prime_of_mem_primeFactors hm,hl,hu',hd'⟩
  refine Or.inl ⟨hr, ?_, hc', noSq⟩
  have hr' := divide hr hd
  have he := Nat.mul_div_cancel' hd
  have hsum : cardFactors n = 1 + cardFactors (n/q) := by
    calc
      _ = cardFactors (q * (n/q)) := congrArg cardFactors he.symm
      _ = _ := by rw [cardFactors_mul hp.ne_zero hr'.1, cardFactors_eq_one_iff_prime.mpr hp]
  by_contra hne
  obtain ⟨r, rp, rd, rlt⟩ := small hr'.1 hu ((Nat.div_le_self n q).trans_lt hn) (by omega)
  have rn : r ∣ n := rd.trans (Nat.div_dvd_of_dvd hd)
  have rmem : r ∈ band z u n := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨rp,rn,hr.1⟩, hr.2 r rp rn,rlt⟩
  have er : r = q := card_le_one.mp hc r rmem q qmem
  subst r
  exact noSq q qmem (by rw [pow_two]; exact he ▸ mul_dvd_mul_left q rd)

lemma point {z u n : ℕ} (hu : 2 ≤ u) (hn : n < u^3) (a : ℝ) (b : ℕ → ℝ)
    (ha : a ≤ if rough z n then (1:ℝ) else 0)
    (hb : ∀ q, (if rough z (n/q) then (1:ℝ) else 0) ≤ b q ∧ 0 ≤ b q) :
    let W := a - (1/2:ℝ) * ∑ q ∈ band z u n, b q
    W - W * (-1:ℝ)^cardFactors n ≤
      2 * flag (n.Prime ∧ z ≤ n) + flag (p3 z u n) + flag (badSquare z u n) := by
  intro W
  have hp := flag_nonneg (n.Prime ∧ z ≤ n)
  have ht := flag_nonneg (p3 z u n)
  have he := flag_nonneg (badSquare z u n)
  rcases Nat.even_or_odd (cardFactors n) with hv | ho
  · rw [hv.neg_one_pow]
    linarith
  rw [ho.neg_one_pow]
  by_cases hw : W ≤ 0
  · linarith
  have hs : 0 ≤ ∑ q ∈ band z u n, b q := sum_nonneg (fun q _ => (hb q).2)
  have hr : rough z n := by
    by_contra h
    simp [h] at ha
    exact hw (by dsimp [W]; linarith)
  rw [if_pos hr] at ha
  have hcount : ((band z u n).card : ℝ) ≤ ∑ q ∈ band z u n, b q := by
    have hm : ∀ q ∈ band z u n, (1:ℝ) ≤ b q := by
      intro q hq
      have hd := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).2.1
      have hq' := (hb q).1
      rw [if_pos (divide hr hd)] at hq'
      exact hq'
    simpa using sum_le_sum hm
  have upper : 2 * W ≤ 2 - ((band z u n).card : ℝ) := by dsimp [W]; linarith
  have hc : (band z u n).card ≤ 1 := by
    by_contra! h
    have h2 : (2 : ℝ) ≤ (band z u n).card := by exact_mod_cast (show 2 ≤ _ from h)
    linarith
  by_cases h1 : cardFactors n = 1
  · have hn' := cardFactors_eq_one_iff_prime.mp h1
    have hf : flag (n.Prime ∧ z ≤ n) = 1 := by simp [flag, hn', hr.2 n hn' (dvd_refl n)]
    have wle : W ≤ 1 := by dsimp [W]; linarith
    linarith
  obtain ⟨k, hk⟩ := ho
  obtain ⟨hc', hcase⟩ := singleton hu hn hr (by omega) hc
  rw [hc', Nat.cast_one] at upper
  rcases hcase with h | h
  · have : flag (p3 z u n) = 1 := by unfold flag; exact if_pos h
    linarith
  · have : flag (badSquare z u n) = 1 := by unfold flag; exact if_pos h
    linarith

end ChenParityBound

open ChenParityBound in
theorem Conjectures.Goldbach.BlueChenSignedFiniteBridge : (by
  classical
  exact
    let rough := fun z m : ℕ => m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p
    let band := fun z₀ z₁ m : ℕ => m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)
    let p3 := fun z₀ z₁ m : ℕ => rough z₀ m ∧ ArithmeticFunction.cardFactors m=3 ∧ (band z₀ z₁ m).card=1 ∧ ∀ q ∈ band z₀ z₁ m, ¬ q^2 ∣ m
    let sq := fun z₀ z₁ m : ℕ => rough z₀ m ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q^2 ∣ m
    ∀ N z₀ z₁ : ℕ, 2 ≤ z₀ → z₀ ≤ z₁ → N < z₁^3 →
    let P := (Finset.range N).filter Nat.Prime
    ∀ (wm : ℕ → ℝ) (wp : ℕ → ℕ → ℝ),
    (∀ p ∈ P, wm p ≤ if rough z₀ (N-p) then (1:ℝ) else 0) →
    (∀ p ∈ P, ∀ q, (if rough z₀ ((N-p)/q) then (1:ℝ) else 0) ≤ wp p q ∧ 0 ≤ wp p q) →
    let W := fun p => wm p-(1/2:ℝ)*∑ q ∈ band z₀ z₁ (N-p), wp p q
    let M := ∑ p ∈ P, W p
    let L := ∑ p ∈ P, W p*(-1:ℝ)^ArithmeticFunction.cardFactors (N-p)
    let T := ((P.filter (fun p => p3 z₀ z₁ (N-p))).card:ℝ)
    let E := ((P.filter (fun p => sq z₀ z₁ (N-p))).card:ℝ)
    M-L ≤ 2*((P.filter (fun p => (N-p).Prime ∧ z₀ ≤ N-p)).card:ℝ)+T+E) := by
  classical
  intro r B T E N z u hz hzu hn P wm wp hm hp W M L t e
  have h := Finset.sum_le_sum (s := P) (fun p hmem =>
    point (z := z) (u := u) (n := N-p) (by omega)
      ((Nat.sub_le N p).trans_lt hn) (wm p) (wp p) (hm p hmem) (hp p hmem))
  simpa only [M, L, W, t, e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    flag, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using h
