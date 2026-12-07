import Mathlib
import Conjectures.Goldbach.ChowlaMajorArcBilinearForm
import Conjectures.Goldbach.ChowlaMinorArcDeterminantForm

open scoped BigOperators Classical

namespace FordDivisorParityProof

/-! ## Section 1: Generalized Divisor Function `tauK` and Möbius Power `muK` -/

noncomputable def tauK (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun n => if n = 1 then 1 else 0)
    (fun _ prev n => ∑ d ∈ n.divisors, prev (n / d))
    k

noncomputable def muK (k : ℕ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ)
    (fun n => if n = 1 then 1 else 0)
    (fun _ prev n => ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * prev (n / d))
    k

private lemma tauK_zero (n : ℕ) : tauK 0 n = if n = 1 then 1 else 0 := rfl

private lemma tauK_succ (k n : ℕ) :
    tauK (k + 1) n = ∑ d ∈ n.divisors, tauK k (n / d) := rfl

private lemma muK_zero (n : ℕ) : muK 0 n = if n = 1 then 1 else 0 := rfl

private lemma muK_succ (k n : ℕ) :
    muK (k + 1) n = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * muK k (n / d) := rfl

private lemma tauK_apply_zero (k : ℕ) : tauK k 0 = 0 := by
  cases k with
  | zero => simp [tauK_zero]
  | succ k => simp [tauK_succ]

private lemma muK_apply_zero (k : ℕ) : muK k 0 = 0 := by
  cases k with
  | zero => simp [muK_zero]
  | succ k => simp [muK_succ]

private lemma tauK_apply_one (k : ℕ) : tauK k 1 = 1 := by
  induction k with
  | zero => simp [tauK_zero]
  | succ k ih => simp [tauK_succ, ih]

private lemma muK_apply_one (k : ℕ) : muK k 1 = 1 := by
  induction k with
  | zero => simp [muK_zero]
  | succ k ih => simp [muK_succ, ih]

private lemma tauK_one (n : ℕ) : tauK 1 n = if n = 0 then 0 else 1 := by
  by_cases hn : n = 0
  · subst hn; simp [tauK_apply_zero]
  · rw [tauK_succ]
    simp only [hn, ↓reduceIte]
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩
    rw [Finset.sum_eq_single n]
    · simp [tauK_zero, Nat.div_self (Nat.pos_of_ne_zero hn)]
    · intro d hd hne
      rw [tauK_zero]
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdiv_ne : n / d ≠ 1 := by
        intro h1
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h1, mul_one] at hmul
        exact hne hmul
      simp [hdiv_ne]
    · intro hnot; exact absurd hmem hnot

private lemma tauK_two (n : ℕ) : tauK 2 n = n.divisors.card := by
  by_cases hn : n = 0
  · subst hn; simp [tauK_apply_zero]
  · rw [tauK_succ]
    have hcongr : ∀ d ∈ n.divisors, tauK 1 (n / d) = 1 := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
        (Nat.pos_of_mem_divisors hd)
      simp [tauK_one, Nat.ne_of_gt hpos]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one]

private lemma muK_one (n : ℕ) : muK 1 n = ArithmeticFunction.moebius n := by
  by_cases hn : n = 0
  · subst hn; simp [muK_apply_zero]
  · rw [muK_succ]
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩
    rw [Finset.sum_eq_single n]
    · simp [muK_zero, Nat.div_self (Nat.pos_of_ne_zero hn)]
    · intro d hd hne
      rw [muK_zero]
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdiv_ne : n / d ≠ 1 := by
        intro h1
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h1, mul_one] at hmul
        exact hne hmul
      simp [hdiv_ne]
    · intro hnot; exact absurd hmem hnot

private lemma tauK_prime (k p : ℕ) (hp : p.Prime) : tauK k p = k := by
  induction k with
  | zero =>
    rw [tauK_zero]
    have : p ≠ 1 := hp.ne_one
    simp [this]
  | succ k ih =>
    rw [tauK_succ, Nat.Prime.divisors hp, Finset.sum_pair hp.ne_one.symm]
    rw [Nat.div_self hp.pos, Nat.div_one, tauK_apply_one, ih]

private lemma divisors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hdvd, _⟩
    obtain ⟨d₁, d₂, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hdvd
    exact ⟨(d₁, d₂), ⟨⟨hd1, ha⟩, ⟨hd2, hb⟩⟩, rfl⟩
  · rintro ⟨⟨d₁, d₂⟩, ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, rfl⟩
    exact ⟨mul_dvd_mul hd1 hd2, mul_ne_zero ha hb⟩

private lemma injOn_mul_divisors_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(a.divisors ×ˢ b.divisors) := by
  intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
  rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hx1, hy1⟩
  rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hx2, hy2⟩
  have hcop1 : Nat.Coprime x₁ y₂ :=
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx1)).coprime_dvd_right (Nat.dvd_of_mem_divisors hy2)
  have hcop2 : Nat.Coprime x₂ y₁ :=
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx2)).coprime_dvd_right (Nat.dvd_of_mem_divisors hy1)
  have hx : x₁ = x₂ := Nat.dvd_antisymm
    (hcop1.dvd_of_dvd_mul_right ⟨y₁, heq.symm⟩)
    (hcop2.dvd_of_dvd_mul_right ⟨y₂, heq⟩)
  subst hx
  have hy : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hx1) heq
  subst hy; rfl

private lemma tauK_mul_of_coprime (k : ℕ) :
    ∀ {a b : ℕ}, Nat.Coprime a b → tauK k (a * b) = tauK k a * tauK k b := by
  induction k with
  | zero =>
    intro a b _
    simp only [tauK_zero]
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · subst ha; subst hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · have hab : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
      simp [ha, hb, hab]
  | succ k ih =>
    intro a b hcop
    rw [tauK_succ, tauK_succ, tauK_succ]
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    rw [divisors_mul_of_coprime ha hb, Finset.sum_image (injOn_mul_divisors_of_coprime hcop),
      Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ hd1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd2 => ?_
    have h1 := Nat.dvd_of_mem_divisors hd1
    have h2 := Nat.dvd_of_mem_divisors hd2
    have hdiv_eq : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
      have hq1 := Nat.mul_div_cancel' h1
      have hq2 := Nat.mul_div_cancel' h2
      have hpos : 0 < d₁ * d₂ := Nat.mul_pos (Nat.pos_of_mem_divisors hd1) (Nat.pos_of_mem_divisors hd2)
      apply Nat.div_eq_of_eq_mul_right hpos
      calc a * b = (d₁ * (a / d₁)) * (d₂ * (b / d₂)) := by rw [hq1, hq2]
        _ = (d₁ * d₂) * ((a / d₁) * (b / d₂)) := by ring
    have hcop_q : Nat.Coprime (a / d₁) (b / d₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1)).coprime_dvd_right (Nat.div_dvd_of_dvd h2)
    rw [hdiv_eq, ih hcop_q]

private lemma muK_mul_of_coprime (k : ℕ) :
    ∀ {a b : ℕ}, Nat.Coprime a b → muK k (a * b) = muK k a * muK k b := by
  induction k with
  | zero =>
    intro a b _
    simp only [muK_zero]
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · subst ha; subst hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · have hab : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
      simp [ha, hb, hab]
  | succ k ih =>
    intro a b hcop
    rw [muK_succ, muK_succ, muK_succ]
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    rw [divisors_mul_of_coprime ha hb, Finset.sum_image (injOn_mul_divisors_of_coprime hcop),
      Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ hd1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd2 => ?_
    have h1 := Nat.dvd_of_mem_divisors hd1
    have h2 := Nat.dvd_of_mem_divisors hd2
    have hcop_d : Nat.Coprime d₁ d₂ := (hcop.coprime_dvd_left h1).coprime_dvd_right h2
    have hdiv_eq : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
      have hq1 := Nat.mul_div_cancel' h1
      have hq2 := Nat.mul_div_cancel' h2
      have hpos : 0 < d₁ * d₂ := Nat.mul_pos (Nat.pos_of_mem_divisors hd1) (Nat.pos_of_mem_divisors hd2)
      apply Nat.div_eq_of_eq_mul_right hpos
      calc a * b = (d₁ * (a / d₁)) * (d₂ * (b / d₂)) := by rw [hq1, hq2]
        _ = (d₁ * d₂) * ((a / d₁) * (b / d₂)) := by ring
    have hcop_q : Nat.Coprime (a / d₁) (b / d₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1)).coprime_dvd_right (Nat.div_dvd_of_dvd h2)
    rw [hdiv_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d, ih hcop_q]
    ring

private lemma tauK_prod_distinct_primes (k : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    tauK k (∏ p ∈ s, p) = k ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [tauK_apply_one]
  | @insert p t hp ih =>
    have hpP : p.Prime := hs p (Finset.mem_insert_self p t)
    have htP : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpP (htP q hq)).mpr (fun heq => hp (heq ▸ hq))
    rw [Finset.prod_insert hp, tauK_mul_of_coprime k hcop, tauK_prime k p hpP, ih htP,
      Finset.card_insert_of_notMem hp, pow_succ']

private lemma sum_divisors_comm {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ d ∈ n.divisors, f d (n / d) = ∑ d ∈ n.divisors, f (n / d) d := by
  by_cases hn : n = 0
  · subst hn; simp
  · refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩
    · intro d₁ hd1 d₂ hd2 heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd1)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd2)
      have hpos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        (Nat.dvd_of_mem_divisors hd1)) (Nat.pos_of_mem_divisors hd1)
      have hmul : d₁ * (n / d₁) = d₂ * (n / d₁) := by rw [h1, heq, h2]
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    · intro d hd
      refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn
    · intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn]

private lemma dirichlet_conv_assoc {R : Type*} [CommSemiring R] (f g h : ℕ → R) (n : ℕ) :
    (∑ d ∈ n.divisors, (∑ a ∈ d.divisors, f a * g (d / a)) * h (n / d)) =
      ∑ a ∈ n.divisors, f a * (∑ b ∈ (n / a).divisors, g b * h ((n / a) / b)) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, a⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hd, ha⟩
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have had : a ∣ d := Nat.dvd_of_mem_divisors ha
      have han : a ∣ n := dvd_trans had hdn
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
      refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨han, hn⟩, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
      · obtain ⟨c, hc⟩ := hdn
        obtain ⟨b, hb⟩ := had
        refine ⟨c, ?_⟩
        have hda : d / a = b := by rw [hb, Nat.mul_div_cancel_left b ha_pos]
        have hna : n / a = b * c := by
          rw [hc, hb, mul_assoc, Nat.mul_div_cancel_left (b * c) ha_pos]
        rw [hda, hna]
      · exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn_pos han) ha_pos)
    · intro ⟨d₁, a₁⟩ hp1 ⟨d₂, a₂⟩ hp2 heq
      rcases Finset.mem_sigma.mp hp1 with ⟨_, ha1⟩
      rcases Finset.mem_sigma.mp hp2 with ⟨_, ha2⟩
      have ha_eq : a₁ = a₂ := congrArg Sigma.fst heq
      subst ha_eq
      have hdiv_eq : d₁ / a₁ = d₂ / a₁ := by
        simpa using congrArg Sigma.snd heq
      have hd_eq : d₁ = d₂ := by
        calc d₁ = a₁ * (d₁ / a₁) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha1)).symm
          _ = a₁ * (d₂ / a₁) := by rw [hdiv_eq]
          _ = d₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha2)
      subst hd_eq; rfl
    · intro ⟨a, b⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨ha, hb⟩
      have han : a ∣ n := Nat.dvd_of_mem_divisors ha
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
      have hbna : b ∣ n / a := Nat.dvd_of_mem_divisors hb
      have habn : a * b ∣ n := by
        obtain ⟨c, hc⟩ := hbna
        exact ⟨c, by rw [← Nat.mul_div_cancel' han, hc, mul_assoc]⟩
      have hab0 : a * b ≠ 0 := mul_ne_zero (Nat.ne_of_gt ha_pos) (Nat.ne_of_gt (Nat.pos_of_mem_divisors hb))
      refine ⟨⟨a * b, a⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨habn, hn⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right a b, hab0⟩⟩, ?_⟩
      ext
      · rfl
      · dsimp only
        rw [Nat.mul_div_cancel_left b ha_pos]
    · intro ⟨d, a⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hd, ha⟩
      have had : a ∣ d := Nat.dvd_of_mem_divisors ha
      have hdiv2 : (n / a) / (d / a) = n / d := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' had]
      rw [hdiv2, mul_assoc]

private lemma tauK_add (a b n : ℕ) :
    ∑ d ∈ n.divisors, tauK a d * tauK b (n / d) = tauK (a + b) n := by
  induction a generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; simp [tauK_apply_zero]
    · rw [zero_add]
      have hmem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn
      rw [Finset.sum_eq_single 1]
      · simp [tauK_zero]
      · intro d _ hne; simp [tauK_zero, hne]
      · intro hnot; exact absurd hmem hnot
  | succ a ih =>
    rw [Nat.succ_add, tauK_succ]
    have hstep : ∀ d ∈ n.divisors, tauK (a + 1) d = ∑ x ∈ d.divisors, (1 : ℕ) * tauK a (d / x) := by
      intro d _; rw [tauK_succ]; simp
    calc
      ∑ d ∈ n.divisors, tauK (a + 1) d * tauK b (n / d)
          = ∑ d ∈ n.divisors, (∑ x ∈ d.divisors, (1 : ℕ) * tauK a (d / x)) * tauK b (n / d) :=
            Finset.sum_congr rfl fun d hd => by rw [hstep d hd]
      _ = ∑ x ∈ n.divisors, (1 : ℕ) * ∑ y ∈ (n / x).divisors, tauK a y * tauK b ((n / x) / y) :=
            dirichlet_conv_assoc (fun _ => (1 : ℕ)) (tauK a) (tauK b) n
      _ = ∑ x ∈ n.divisors, tauK (a + b) (n / x) := by
            refine Finset.sum_congr rfl fun x _ => by rw [one_mul, ih (n / x)]

private lemma tauK_mul_le (k : ℕ) : ∀ a b : ℕ, tauK k (a * b) ≤ tauK k a * tauK k b := by
  induction k with
  | zero =>
    intro a b
    simp only [tauK_zero]
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · subst ha; subst hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · have hab : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
      simp [hab]
  | succ k ih =>
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [tauK_apply_zero]
    by_cases hb : b = 0
    · subst hb; simp [tauK_apply_zero]
    rw [tauK_succ, tauK_succ, tauK_succ]
    have hmap : ∀ d ∈ (a * b).divisors,
        ∃ p ∈ a.divisors ×ˢ b.divisors, p.1 * p.2 = d := by
      intro d hd
      obtain ⟨d₁, d₂, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
      exact ⟨(d₁, d₂), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1, ha⟩,
        Nat.mem_divisors.mpr ⟨hd2, hb⟩⟩, rfl⟩
    have hstep1 : ∑ d ∈ (a * b).divisors, tauK k (a * b / d) ≤
        ∑ p ∈ a.divisors ×ˢ b.divisors, tauK k (a * b / (p.1 * p.2)) := by
      classical
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := a.divisors ×ˢ b.divisors)
        (t := (a * b).divisors)
        (g := fun p : ℕ × ℕ => p.1 * p.2)
        (f := fun p : ℕ × ℕ => tauK k (a * b / (p.1 * p.2)))
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1)
            (Nat.dvd_of_mem_divisors h2), mul_ne_zero ha hb⟩)
      rw [← hfib]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨p₀, hp₀, hpeq⟩ := hmap d hd
      have hmem : p₀ ∈ (a.divisors ×ˢ b.divisors).filter (fun p => p.1 * p.2 = d) :=
        Finset.mem_filter.mpr ⟨hp₀, hpeq⟩
      calc
        tauK k (a * b / d) = tauK k (a * b / (p₀.1 * p₀.2)) := by rw [hpeq]
        _ ≤ ∑ p ∈ (a.divisors ×ˢ b.divisors).filter (fun p => p.1 * p.2 = d),
              tauK k (a * b / (p.1 * p.2)) :=
            Finset.single_le_sum (f := fun p : ℕ × ℕ => tauK k (a * b / (p.1 * p.2)))
              (fun _ _ => Nat.zero_le _) hmem
    refine hstep1.trans ?_
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_le_sum fun d₁ hd1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d₂ hd2 => ?_
    have h1 := Nat.dvd_of_mem_divisors hd1
    have h2 := Nat.dvd_of_mem_divisors hd2
    have hpos : 0 < d₁ * d₂ := Nat.mul_pos (Nat.pos_of_mem_divisors hd1) (Nat.pos_of_mem_divisors hd2)
    have hdiv_eq : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
      apply Nat.div_eq_of_eq_mul_right hpos
      calc a * b = (d₁ * (a / d₁)) * (d₂ * (b / d₂)) := by
            rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
        _ = d₁ * d₂ * ((a / d₁) * (b / d₂)) := by ring
    rw [hdiv_eq]
    exact ih (a / d₁) (b / d₂)

private lemma tauK_mul_tauK_le (a b n : ℕ) : tauK a n * tauK b n ≤ tauK (a * b) n := by
  induction a generalizing n with
  | zero =>
    rw [zero_mul, tauK_zero]
    by_cases hn : n = 1
    · subst hn; simp [tauK_apply_one]
    · simp [hn]
  | succ a ih =>
    by_cases hn : n = 0
    · subst hn; simp [tauK_apply_zero]
    rw [tauK_succ, Finset.sum_mul]
    have hstep : ∑ d ∈ n.divisors, tauK a (n / d) * tauK b n ≤
        ∑ d ∈ n.divisors, tauK b d * tauK (a * b) (n / d) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hmul : tauK b n ≤ tauK b d * tauK b (n / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
        exact tauK_mul_le b d (n / d)
      calc
        tauK a (n / d) * tauK b n
            ≤ tauK a (n / d) * (tauK b d * tauK b (n / d)) := Nat.mul_le_mul_left _ hmul
        _ = tauK b d * (tauK a (n / d) * tauK b (n / d)) := by ring
        _ ≤ tauK b d * tauK (a * b) (n / d) := Nat.mul_le_mul_left _ (ih (n / d))
    refine hstep.trans_eq ?_
    rw [tauK_add b (a * b) n]
    congr 1
    ring

private lemma tauK_pow_le (k m n : ℕ) (hn : 1 ≤ n) : tauK k n ^ m ≤ tauK (k ^ m) n := by
  induction m with
  | zero =>
    have hn0 : n ≠ 0 := by omega
    simp [tauK_one, hn0]
  | succ m ih =>
    rw [pow_succ', pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans (tauK_mul_tauK_le k (k ^ m) n)

private lemma abs_muK_le_tauK (k n : ℕ) : |(muK k n : ℝ)| ≤ (tauK k n : ℝ) := by
  induction k generalizing n with
  | zero =>
    simp only [muK_zero, tauK_zero]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [muK_succ, tauK_succ, Int.cast_sum, Nat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [Int.cast_mul, abs_mul]
    have hm1 : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      · by_cases hsf : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
          push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
    calc
      |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |(muK k (n / d) : ℝ)|
          ≤ 1 * (tauK k (n / d) : ℝ) :=
            mul_le_mul hm1 (ih (n / d)) (abs_nonneg _) zero_le_one
      _ = (tauK k (n / d) : ℝ) := one_mul _

private lemma tauK_conv_muK (k n : ℕ) :
    ∑ d ∈ n.divisors, (tauK k d : ℤ) * muK k (n / d) = if n = 1 then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; simp
    · by_cases hn1 : n = 1
      · subst hn1; simp [tauK_zero, muK_zero]
      · simp only [hn1, ↓reduceIte]
        refine Finset.sum_eq_zero fun d hd => ?_
        by_cases hd1 : d = 1
        · subst hd1; simp [tauK_zero, muK_zero, hn1]
        · simp [tauK_zero, hd1]
  | succ k ih =>
    have hstep1 : ∀ d ∈ n.divisors, (tauK (k + 1) d : ℤ) =
        ∑ a ∈ d.divisors, (1 : ℤ) * (tauK k (d / a) : ℤ) := by
      intro d _; rw [tauK_succ, Nat.cast_sum]; simp
    have h1 : (∑ d ∈ n.divisors, (tauK (k + 1) d : ℤ) * muK (k + 1) (n / d)) =
        ∑ a ∈ n.divisors, ∑ b ∈ (n / a).divisors, (tauK k b : ℤ) * muK (k + 1) ((n / a) / b) := by
      calc
        ∑ d ∈ n.divisors, (tauK (k + 1) d : ℤ) * muK (k + 1) (n / d)
            = ∑ d ∈ n.divisors, (∑ a ∈ d.divisors, (1 : ℤ) * (tauK k (d / a) : ℤ)) * muK (k + 1) (n / d) :=
              Finset.sum_congr rfl fun d hd => by rw [hstep1 d hd]
        _ = ∑ a ∈ n.divisors, (1 : ℤ) * ∑ b ∈ (n / a).divisors, (tauK k b : ℤ) * muK (k + 1) ((n / a) / b) :=
              dirichlet_conv_assoc (fun _ => (1 : ℤ)) (fun x => (tauK k x : ℤ)) (muK (k + 1)) n
        _ = _ := Finset.sum_congr rfl fun a _ => one_mul _
    rw [h1]
    have hinner : ∀ m : ℕ, (∑ b ∈ m.divisors, (tauK k b : ℤ) * muK (k + 1) (m / b)) =
        (ArithmeticFunction.moebius m : ℤ) := by
      intro m
      have hcomm : ∑ b ∈ m.divisors, (tauK k b : ℤ) * muK (k + 1) (m / b) =
          ∑ d ∈ m.divisors, (∑ a ∈ d.divisors, (ArithmeticFunction.moebius a : ℤ) * muK k (d / a)) *
            (tauK k (m / d) : ℤ) := by
        rw [sum_divisors_comm m (fun b c => (tauK k b : ℤ) * muK (k + 1) c)]
        refine Finset.sum_congr rfl fun d _ => by rw [muK_succ, mul_comm]
      rw [hcomm, dirichlet_conv_assoc (fun a => (ArithmeticFunction.moebius a : ℤ)) (muK k) (fun x => (tauK k x : ℤ)) m]
      have hsub : ∀ a ∈ m.divisors, ∑ b ∈ (m / a).divisors, muK k b * (tauK k ((m / a) / b) : ℤ) =
          if m / a = 1 then 1 else 0 := by
        intro a _
        rw [sum_divisors_comm (m / a) (fun b c => muK k b * (tauK k c : ℤ))]
        have := ih (m / a)
        simpa [mul_comm] using this
      rw [Finset.sum_congr rfl fun a ha => by rw [hsub a ha]]
      by_cases hm : m = 0
      · subst hm; simp
      · have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, hm⟩
        rw [Finset.sum_eq_single m]
        · simp [Nat.div_self (Nat.pos_of_ne_zero hm)]
        · intro a ha hne
          have hdvd := Nat.dvd_of_mem_divisors ha
          have hne1 : m / a ≠ 1 := fun h1 => hne (by have := Nat.mul_div_cancel' hdvd; rw [h1, mul_one] at this; exact this)
          simp [hne1]
        · intro hnot; exact absurd hmem hnot
    rw [Finset.sum_congr rfl fun a _ => hinner (n / a)]
    rw [sum_divisors_comm n (fun _ c => (ArithmeticFunction.moebius c : ℤ))]
    by_cases hn : n = 0
    · subst hn; simp
    · have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      have hrew : ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
          ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
        rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hpos : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
          (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd))
        simp [ArithmeticFunction.zeta_apply, hpos]
      exact hrew.symm.trans h


private lemma harmonic_le_log_add_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (max N 1 : ℝ) + 1 := by
  induction N with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk2.ne' hk1.ne']
        have hinv : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk2 hk1)
        rw [inv_div, hinv] at hlog
        exact hlog
      have hmax1 : max ((k + 1 : ℕ) : ℝ) 1 = ((k + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1))
      have hmax2 : max ((k + 1 + 1 : ℕ) : ℝ) 1 = ((k + 2 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))
      rw [hmax1] at ih
      rw [hmax2]
      linarith

private lemma sum_tauK_le (k N : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Icc 1 N, (tauK k n : ℝ) ≤ (N : ℝ) * (Real.log (max N 1 : ℝ) + 1) ^ (k - 1) := by
  induction k, hk using Nat.le_induction generalizing N with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one]
    have h1 : ∀ n ∈ Finset.Icc 1 N, (tauK 1 n : ℝ) = 1 := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [tauK_one, hn0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hstep : ∑ n ∈ Finset.Icc 1 N, (tauK (m + 1) n : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / d), (tauK m q : ℝ) := by
      have h1 : ∑ n ∈ Finset.Icc 1 N, (tauK (m + 1) n : ℝ) =
          ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (tauK m (n / d) : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => by rw [tauK_succ, Nat.cast_sum]
      rw [h1, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨n, d⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd hn1 hdn).trans hnN⟩,
          Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd_pos, Nat.div_le_div_right hnN⟩⟩
      · intro ⟨n₁, d₁⟩ hp1 ⟨n₂, d₂⟩ hp2 heq
        have hd1 := (Finset.mem_sigma.mp hp1).2
        have hd2 := (Finset.mem_sigma.mp hp2).2
        have hde : d₁ = d₂ := congrArg Sigma.fst heq
        subst hde
        have hqe : n₁ / d₁ = n₂ / d₁ := by simpa using congrArg Sigma.snd heq
        have hne : n₁ = n₂ := by
          calc n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd1)).symm
            _ = d₁ * (n₂ / d₁) := by rw [hqe]
            _ = n₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd2)
        subst hne; rfl
      · intro ⟨d, q⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hd, hq⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqN : q ≤ N / d := (Finset.mem_Icc.mp hq).2
        have hdqN : d * q ≤ N := by
          calc d * q ≤ d * (N / d) := Nat.mul_le_mul_left d hqN
            _ ≤ N := Nat.mul_div_le N d
        refine ⟨⟨d * q, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hq1, hdqN⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right d q, Nat.ne_of_gt (Nat.mul_pos hd1 hq1)⟩⟩, ?_⟩
        ext
        · rfl
        · dsimp only; rw [Nat.mul_div_cancel_left q hd1]
      · intro _ _; rfl
    rw [hstep]
    have hlog_nn : 0 ≤ Real.log (max N 1 : ℝ) + 1 := by
      have : (1 : ℝ) ≤ max (N : ℝ) 1 := le_max_right _ _
      linarith [Real.log_nonneg this]
    calc
      ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / d), (tauK m q : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * (Real.log (max (N / d : ℕ) 1 : ℝ) + 1) ^ (m - 1) :=
            Finset.sum_le_sum fun d _ => ih (N / d)
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ)) * (Real.log (max N 1 : ℝ) + 1) ^ (m - 1) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
            have hmax : (max (N / d : ℕ) 1 : ℝ) ≤ (max N 1 : ℝ) := by
              have h1 : (N / d : ℕ) ≤ N := Nat.div_le_self N d
              exact max_le_max_right 1 (by exact_mod_cast h1)
            have hlog_le : Real.log (max (N / d : ℕ) 1 : ℝ) + 1 ≤ Real.log (max N 1 : ℝ) + 1 := by
              have h1 : (0 : ℝ) < (max (N / d : ℕ) 1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
              linarith [Real.log_le_log h1 hmax]
            have hnn_d : 0 ≤ Real.log (max (N / d : ℕ) 1 : ℝ) + 1 := by
              have : (1 : ℝ) ≤ (max (N / d : ℕ) 1 : ℝ) := le_max_right _ _
              linarith [Real.log_nonneg this]
            exact mul_le_mul hdiv (pow_le_pow_left₀ hnn_d hlog_le (m - 1)) (by positivity) (by positivity)
      _ = (N : ℝ) * (Real.log (max N 1 : ℝ) + 1) ^ (m - 1) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (N : ℝ) * (Real.log (max N 1 : ℝ) + 1) ^ (m - 1) * (Real.log (max N 1 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_le_log_add_one N) (by positivity)
      _ = (N : ℝ) * (Real.log (max N 1 : ℝ) + 1) ^ m := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]

private lemma prod_rpow_eq {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (r : ℝ) :
    (∏ x ∈ S, f x) ^ r = ∏ x ∈ S, (f x) ^ r := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

private lemma divisors_card_div_rpow_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ M * (n : ℝ) ^ δ := by
  have h2δ : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  set c : ℝ := (2 : ℝ) ^ δ - 1
  have hc_pos : 0 < c := by linarith
  set B : ℝ := max 1 (1 / c)
  have hB1 : 1 ≤ B := le_max_left _ _
  set P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  refine ⟨B ^ P₀, one_le_pow₀ hB1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard_prod : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
      Nat.card_divisors hn0
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hn_prod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have h1 : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self hn0).symm
      conv_lhs => rw [h1]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
    rw [hfac, prod_rpow_eq _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
  have hratio : (n.divisors.card : ℝ) / (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    rw [hcard_prod, hn_prod, Finset.prod_div_distrib]
  have hfactor_le : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) ≤
        if p < P₀ then B else 1 := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    set e := n.factorization p
    have hpow_pos : (0 : ℝ) < ((p : ℝ) ^ δ) ^ e := by positivity
    split_ifs with hlt
    · have hbase : 1 + c ≤ (p : ℝ) ^ δ := by
        have : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
        linarith
      have hbern : 1 + (e : ℝ) * c ≤ ((p : ℝ) ^ δ) ^ e := by
        have h1 : 1 + (e : ℝ) * c ≤ (1 + c) ^ e := one_add_mul_le_pow (by linarith) e
        exact h1.trans (pow_le_pow_left₀ (by linarith) hbase e)
      rw [div_le_iff₀ hpow_pos]
      have hB_ge_inv : 1 / c ≤ B := le_max_right _ _
      have hBc : 1 ≤ B * c := by
        have := mul_le_mul_of_nonneg_right hB_ge_inv hc_pos.le
        rwa [one_div_mul_cancel hc_pos.ne'] at this
      calc
        (e : ℝ) + 1 ≤ B * 1 + (e : ℝ) * (B * c) := by nlinarith
        _ = B * (1 + (e : ℝ) * c) := by ring
        _ ≤ B * ((p : ℝ) ^ δ) ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)
    · have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have : Nat.ceil ((2 : ℝ) ^ (1 / δ)) ≤ p := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have hbase2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
      rw [div_le_one hpow_pos]
      have he2 : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) e
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
        linarith
      exact he2.trans (pow_le_pow_left₀ (by norm_num) hbase2 e)
  have hprod_le : (n.divisors.card : ℝ) / (n : ℝ) ^ δ ≤ B ^ P₀ := by
    rw [hratio]
    calc
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p)
          ≤ ∏ p ∈ n.primeFactors, (if p < P₀ then B else 1) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hfactor_le
      _ = ∏ p ∈ n.primeFactors.filter (fun p => p < P₀), B := by
            rw [← Finset.prod_filter]
      _ = B ^ (n.primeFactors.filter (fun p => p < P₀)).card := by
            rw [Finset.prod_const]
      _ ≤ B ^ P₀ := by
            refine pow_le_pow_right₀ hB1 ?_
            have hsub : n.primeFactors.filter (fun p => p < P₀) ⊆ Finset.range P₀ := fun p hp =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) δ)] at hprod_le

private lemma tauK_le_divisors_pow (k n : ℕ) : tauK k n ≤ n.divisors.card ^ k := by
  induction k generalizing n with
  | zero =>
    rw [tauK_zero, pow_zero]
    split_ifs <;> norm_num
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp [tauK_apply_zero]
    rw [tauK_succ, pow_succ']
    calc
      ∑ d ∈ n.divisors, tauK k (n / d)
          ≤ ∑ d ∈ n.divisors, (n / d).divisors.card ^ k := Finset.sum_le_sum fun d _ => ih (n / d)
      _ ≤ ∑ _d ∈ n.divisors, n.divisors.card ^ k := by
            refine Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left ?_ k
            refine Finset.card_le_card fun x hx => Nat.mem_divisors.mpr ⟨?_, hn⟩
            exact dvd_trans (Nat.dvd_of_mem_divisors hx) (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = n.divisors.card * n.divisors.card ^ k := by rw [Finset.sum_const, smul_eq_mul]

private lemma tauK_div_rpow_le (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → (tauK k n : ℝ) ≤ M * (n : ℝ) ^ δ := by
  cases k with
  | zero =>
    refine ⟨1, le_refl 1, fun n hn => ?_⟩
    rw [tauK_zero, one_mul]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hn) hδ.le
    split_ifs <;> simp <;> linarith
  | succ k =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨M₀, hM₀, hbd⟩ := divisors_card_div_rpow_le (δ / ((k + 1 : ℕ) : ℝ)) (div_pos hδ hk_pos)
    refine ⟨M₀ ^ (k + 1), one_le_pow₀ hM₀, fun n hn => ?_⟩
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      (tauK (k + 1) n : ℝ) ≤ ((n.divisors.card : ℝ)) ^ (k + 1) := by
            exact_mod_cast tauK_le_divisors_pow (k + 1) n
      _ ≤ (M₀ * (n : ℝ) ^ (δ / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hbd n hn) (k + 1)
      _ = M₀ ^ (k + 1) * ((n : ℝ) ^ (δ / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) := mul_pow _ _ _
      _ = M₀ ^ (k + 1) * (n : ℝ) ^ δ := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_nn,
              div_mul_cancel₀ δ hk_pos.ne']

private noncomputable def factorizationSet (k r : ℕ) : Finset (Fin k → Fin (r + 1)) :=
  Finset.univ.filter fun m => (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = r

private lemma tauK_eq_card_factorizationSet (k r : ℕ) :
    tauK k r = (factorizationSet k r).card := by
  induction k generalizing r with
  | zero =>
    rw [tauK_zero, factorizationSet]
    by_cases hr : r = 1
    · subst hr
      have h1 : (Finset.univ.filter fun m : Fin 0 → Fin 2 =>
          (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = 1) = Finset.univ := by
        ext m; simp
      rw [h1]; simp
    · have h1 : (Finset.univ.filter fun m : Fin 0 → Fin (r + 1) =>
          (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = r) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro _; rw [Finset.univ_eq_empty, Finset.prod_empty]; exact Ne.symm hr
      rw [h1]; simp [hr]
  | succ k ih =>
    by_cases hr : r = 0
    · subst hr
      rw [tauK_apply_zero, factorizationSet]
      have hemp : (Finset.univ.filter fun m : Fin (k + 1) → Fin 1 =>
          (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = 0) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hpos, _⟩
        have := hpos 0
        have := (m 0).isLt
        omega
      rw [hemp, Finset.card_empty]
    · rw [tauK_succ]
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      have hsum_card : ∑ d ∈ r.divisors, tauK k (r / d) =
          (r.divisors.sigma fun d => factorizationSet k (r / d)).card := by
        rw [Finset.card_sigma]
        exact Finset.sum_congr rfl fun d _ => ih (r / d)
      rw [hsum_card]
      refine Finset.card_bij
        (fun p hp =>
          let hd := (Finset.mem_sigma.mp hp).1
          Fin.cons ⟨p.1, Nat.lt_succ_of_le (Nat.le_of_dvd hr_pos (Nat.dvd_of_mem_divisors hd))⟩
            (fun i => ⟨(p.2 i : ℕ), Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (p.2 i).isLt).trans (Nat.div_le_self r p.1))⟩))
        ?_ ?_ ?_
      · intro ⟨d, m⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hd, hm⟩
        rcases Finset.mem_filter.mp hm with ⟨_, hpos, hprod⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact Nat.pos_of_mem_divisors hd
          · intro j; exact hpos j
        · rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact (congrArg (d * ·) hprod).trans (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
      · intro ⟨d₁, m₁⟩ hp1 ⟨d₂, m₂⟩ hp2 heq
        have hd_eq : d₁ = d₂ := by
          have h0 := congrArg (fun f : Fin (k + 1) → Fin (r + 1) => (f 0 : ℕ)) heq
          simpa using h0
        subst hd_eq
        congr 1
        funext i
        have hi := congrArg (fun f : Fin (k + 1) → Fin (r + 1) => (f i.succ : ℕ)) heq
        exact Fin.ext (by simpa using hi)
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨_, hpos, hprod⟩
        have hprod' : (f 0 : ℕ) * ∏ i : Fin k, (f i.succ : ℕ) = r := by
          simpa [Fin.prod_univ_succ] using hprod
        have hdvd : (f 0 : ℕ) ∣ r := ⟨∏ i : Fin k, (f i.succ : ℕ), hprod'.symm⟩
        have hdiv_eq : r / (f 0 : ℕ) = ∏ i : Fin k, (f i.succ : ℕ) :=
          Nat.div_eq_of_eq_mul_right (hpos 0) hprod'.symm
        have hle_i : ∀ i : Fin k, (f i.succ : ℕ) ≤ r / (f 0 : ℕ) := by
          intro i
          rw [hdiv_eq]
          have hne0 : 0 < ∏ j : Fin k, (f j.succ : ℕ) := Finset.prod_pos fun j _ => hpos j.succ
          exact Nat.le_of_dvd hne0 (Finset.dvd_prod_of_mem (fun j : Fin k => (f j.succ : ℕ)) (Finset.mem_univ i))
        let m : Fin k → Fin (r / (f 0 : ℕ) + 1) := fun i => ⟨(f i.succ : ℕ), Nat.lt_succ_of_le (hle_i i)⟩
        refine ⟨⟨(f 0 : ℕ), m⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hpos i.succ, hdiv_eq.symm⟩⟩, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · exact Fin.ext (by simp)
        · intro j; exact Fin.ext (by simp [m])

/-! ## Section 2: Mertens Bounds, Symmetric 2D Brun Pure Sieve, and All-Exceptional Branch -/

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow_self n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos h1
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hstep : Real.log ((k + 1 : ℕ).factorial : ℝ) =
        Real.log (k + 1 : ℝ) + Real.log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul hk1_pos.ne' hfac_pos.ne']
    have hlog_diff : (k : ℝ) * (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have hdiv : Real.log ((k + 1 : ℝ) / (k : ℝ)) ≤ (k + 1 : ℝ) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv hk_pos.le
      have hsimp : (k : ℝ) * ((k + 1 : ℝ) / (k : ℝ) - 1) = 1 := by
        field_simp [hk_pos.ne']; ring
      linarith
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith

private lemma primorial_le_four_pow (n : ℕ) :
    (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p) ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      by_cases heven : Even (k + 3)
      · have hnotp : ¬ Nat.Prime (k + 3) := by
          intro hp
          obtain ⟨m, hm⟩ := heven
          have h2 : 2 ∣ k + 3 := ⟨m, by omega⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
          omega
        have hsub : (Finset.Icc 1 (k + 3)).filter Nat.Prime =
            (Finset.Icc 1 (k + 2)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have heq : p = k + 3 := by omega
            exact hnotp (heq ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        exact (ih (k + 2) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · obtain ⟨m, hm⟩ : ∃ m, k + 3 = 2 * m + 1 := by
          refine ⟨(k + 3) / 2, ?_⟩
          have hmod : (k + 3) % 2 = 1 := by
            by_contra h0; apply heven; exact ⟨(k + 3) / 2, by omega⟩
          omega
        have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
            (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · left; exact ⟨⟨h1, hle⟩, hp⟩
            · right; exact ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
          omega
        rw [hm, hsplit, Finset.prod_union hdisj]
        have hlow : (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣
            Nat.choose (2 * m + 1) m := by
          refine Finset.prod_primes_dvd _ ?_ ?_
          · intro p hp; exact (Finset.mem_filter.mp hp).2.prime
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hIoc, hpPrime⟩
            rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
            have hfac_eq := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
            have hsub_eq : 2 * m + 1 - m = m + 1 := by omega
            rw [hsub_eq] at hfac_eq
            have hdvd_num : p ∣ (2 * m + 1).factorial := hpPrime.dvd_factorial.mpr hhi
            rw [← hfac_eq] at hdvd_num
            have hndvd1 : ¬ p ∣ m.factorial := by rw [hpPrime.dvd_factorial]; omega
            have hndvd2 : ¬ p ∣ (m + 1).factorial := by rw [hpPrime.dvd_factorial]; omega
            have h1 := (hpPrime.dvd_mul.mp hdvd_num).resolve_right hndvd2
            exact (hpPrime.dvd_mul.mp h1).resolve_right hndvd1
        have hchoose_pos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
        have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
          have hsum := Nat.sum_range_choose (2 * m + 1)
          have hmem1 : m ∈ Finset.range (2 * m + 2) := by simp only [Finset.mem_range]; omega
          have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := by simp only [Finset.mem_range]; omega
          have hpair : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
              ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i := by
            have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            calc
              Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1)
                  = ∑ i ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) i := by
                    rw [Finset.sum_pair (by omega : m ≠ m + 1)]
              _ ≤ ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i :=
                    Finset.sum_le_sum_of_subset hsub
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            have hsub_eq : 2 * m + 1 - m = m + 1 := by omega
            rwa [hsub_eq] at this
          rw [hsym, hsum] at hpair
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ', pow_mul]; norm_num
          omega
        have hhigh : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ≤ 4 ^ m :=
          (Nat.le_of_dvd hchoose_pos hdvd).trans hchoose_le
        calc
          (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p)
              ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hlow hhigh
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

private lemma theta_le_two_mul (n : ℕ) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) ≤ 2 * (n : ℝ) := by
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => Nat.Prime.pos (Finset.mem_filter.mp hp).2)
  have hlog_prod : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) =
      Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp; exact_mod_cast Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2
  have hle : ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    push_cast; linarith
  calc
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ))
        = Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := hlog_prod
    _ ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hle
    _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n
    _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg n)
    _ = 2 * (n : ℝ) := by ring

private lemma log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  linarith

private lemma sum_log_div_sq_tail (n : ℕ) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8 := by
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIcc, hpPrime⟩
    exact Finset.mem_Icc.mpr ⟨hpPrime.two_le, (Finset.mem_Icc.mp hIcc).2⟩
  have hnn : ∀ m ∈ Finset.Icc 2 n, 0 ≤ Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hle1 : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn m hm)
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2N : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2N
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ m - 1 := by omega
      exact_mod_cast this
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsq1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hsq_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    have hdiff_id : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
      calc
        _ = Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
        _ = (m : ℝ) - ((m - 1 : ℕ) : ℝ) := by rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le]
        _ = 1 := by rw [hcast]; ring
    have hinv_diff : 1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
        1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) := by
      have h1 : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
          1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
        field_simp [hsq_pos.ne', hsq1_pos.ne', hsum_pos.ne']; linarith
      rw [h1]
      apply one_div_le_one_div_of_le (by positivity)
      have hprod : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc
          Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
              ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hsq_le hsq_pos.le
          _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have hsum : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
      nlinarith [mul_le_mul hprod hsum (by positivity) (by positivity)]
    have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := log_le_two_sqrt (m : ℝ) hm_pos
    have hden : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
    have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) / 2)) := by
      refine div_le_div₀ (by positivity) hlog (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hden hm_pos.le
    have hstep2 : (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) / 2)) =
        4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hm_pos.ne', hsq_pos.ne']; nlinarith
    have hstep3 : 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) =
        8 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) := by ring
    linarith
  have hteles : ∀ N : ℕ,
      (∑ m ∈ Finset.Icc 2 N,
        (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) ≤ 1 := by
    intro N
    by_cases hN : N < 2
    · have hE : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hE, Finset.sum_empty]; norm_num
    · have hsum_eq : ∀ M : ℕ, 1 ≤ M →
          (∑ m ∈ Finset.Icc 2 (M + 1),
            (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) =
          1 - 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          have h2 : Finset.Icc 2 2 = {2} := by decide
          rw [h2, Finset.sum_singleton]; norm_num
        | succ r hr ihr =>
          have hIr : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp only [Finset.mem_Icc]; omega
          rw [hIr, Finset.sum_insert hnm, ihr]
          have hsub1 : r + 2 - 1 = r + 1 := by omega
          rw [hsub1]; ring
      have hNeq : N = (N - 1) + 1 := by omega
      rw [hNeq, hsum_eq (N - 1) (by omega)]
      have : (0 : ℝ) ≤ 1 / Real.sqrt (((N - 1) + 1 : ℕ) : ℝ) := by positivity
      linarith
  calc
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := hle1
    _ ≤ ∑ m ∈ Finset.Icc 2 n,
          8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := Finset.sum_le_sum hterm
    _ = 8 * ∑ m ∈ Finset.Icc 2 n,
          (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (hteles n) (by norm_num)
    _ = 8 := by ring

private lemma factorization_factorial_bounds (n p : ℕ) (hp : Nat.Prime p) (hpn : p ≤ n) :
    ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) ∧
    (n.factorial.factorization p : ℝ) ≤
      (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hlt : n < p ^ (n + 1) := by
    calc
      n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
  have hlog_lt : Nat.log p n < n + 1 := Nat.log_lt_of_lt_pow (by have := hp.two_le; omega) hlt
  have : Fact p.Prime := ⟨hp⟩
  have hleg : n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i := by
    rw [Nat.factorization_def _ hp]
    exact multiplicity_factorial hlog_lt
  have h1mem : 1 ∈ Finset.Ico 1 (n + 1) := by simp only [Finset.mem_Ico]; have := hp.two_le; omega
  constructor
  · rw [hleg]
    have hle : n / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i :=
      Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
    rw [pow_one] at hle; exact_mod_cast hle
  · rw [hleg, Nat.cast_sum]
    have hsplit : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hp.two_le; omega
    have hnm : 1 ∉ Finset.Ico 2 (n + 1) := by simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnm, pow_one]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hfirst : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
    have htail : (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) ≤
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hle_sum : (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) ≤
          ∑ i ∈ Finset.Ico 2 (n + 1), (n : ℝ) / (p : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have h := (Nat.cast_div_le (m := n) (n := p ^ i) (α := ℝ))
        simpa [Nat.cast_pow] using h
      have hgeom : (∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i) ≤
          1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
        have hsub : Finset.Ico 2 (n + 1) ⊆ (Finset.range (n + 1)).image (fun k => k + 2) := by
          intro i hi
          rcases Finset.mem_Ico.mp hi with ⟨h2, hhi⟩
          exact Finset.mem_image.mpr ⟨i - 2, Finset.mem_range.mpr (by omega), by omega⟩
        calc
          (∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i)
              ≤ ∑ i ∈ (Finset.range (n + 1)).image (fun k => k + 2), ((1 : ℝ) / (p : ℝ)) ^ i :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / (p : ℝ)) ^ (k + 2) := by
                rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
          _ = ((1 : ℝ) / (p : ℝ)) ^ 2 * ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / (p : ℝ)) ^ k := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_add, mul_comm]
          _ ≤ ((1 : ℝ) / (p : ℝ)) ^ 2 * (1 / (1 - (1 : ℝ) / (p : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [geom_sum_eq hr_lt.ne]
                have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
                have heq : (((1 : ℝ) / (p : ℝ)) ^ (n + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
                    (1 - ((1 : ℝ) / (p : ℝ)) ^ (n + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
                  rw [← neg_div_neg_eq]; ring
                rw [heq]
                refine div_le_div_of_nonneg_right ?_ hpos.le
                have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (n + 1) := by positivity
                linarith
          _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
      calc
        (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ))
            ≤ ∑ i ∈ Finset.Ico 2 (n + 1), (n : ℝ) / (p : ℝ) ^ i := hle_sum
        _ = (n : ℝ) * ∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [one_div_pow, mul_one_div]
        _ ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)
        _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    linarith

private lemma log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial.factorization.prod (fun p k => p ^ k) = n.factorial :=
    Nat.prod_factorization_pow_eq_self hfac_ne
  have hsupp : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩; exact ⟨⟨hp.one_lt.le, hp.dvd_factorial.mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨hp, hp.dvd_factorial.mpr hle, hfac_ne⟩
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) ^ (n.factorial.factorization p) := by
    conv_lhs => rw [← hprod]
    rw [Finsupp.prod, Nat.support_factorization, hsupp, Nat.cast_prod]
    apply Finset.prod_congr rfl; intro p _; rw [Nat.cast_pow]
  rw [hcast, Real.log_prod]
  · apply Finset.sum_congr rfl; intro p _; rw [Real.log_pow]
  · intro p hp
    have hpPrime := (Finset.mem_filter.mp hp).2
    exact pow_ne_zero _ (by exact_mod_cast hpPrime.ne_zero)

private noncomputable def mertens1 (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma mertens1_abs_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    |mertens1 n - Real.log (n : ℝ)| ≤ 10 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hleg := log_factorial_eq_sum_factorization n
  have hlow_fac := log_factorial_ge n hn
  have hhi_fac := log_factorial_le n
  have hsum_upper : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * mertens1 n + 8 * (n : ℝ) := by
    rw [hleg]
    calc
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ))
          ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpPrime := (Finset.mem_filter.mp hp).2
            have hbd := (factorization_factorial_bounds n p hpPrime (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).2
            have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hpPrime.one_lt.le)
            exact mul_le_mul_of_nonneg_right hbd hlog_nn
      _ = (n : ℝ) * mertens1 n +
            (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            simp only [mertens1, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ (n : ℝ) * mertens1 n + (n : ℝ) * 8 := by
            linarith [mul_le_mul_of_nonneg_left (sum_log_div_sq_tail n) hn_pos.le]
      _ = (n : ℝ) * mertens1 n + 8 * (n : ℝ) := by ring
  have hsum_lower : (n : ℝ) * mertens1 n - 2 * (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [hleg]
    have hdiff : (n : ℝ) * mertens1 n -
        (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
      simp only [mertens1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      have hpPrime := (Finset.mem_filter.mp hp).2
      have hbd := (factorization_factorial_bounds n p hpPrime (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).1
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpPrime.one_lt.le)
      have hfloor : (n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ) ≤ 1 := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
        have hlt : n < (n / p + 1) * p := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hpPrime.pos
          nlinarith
        have hltR : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; linarith
      have h1 : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) -
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) =
          ((n : ℝ) / (p : ℝ) - (n.factorial.factorization p : ℝ)) * Real.log (p : ℝ) := by ring
      rw [h1]; nlinarith
    linarith [theta_le_two_mul n]
  rw [abs_le]
  constructor
  · have h2 : (n : ℝ) * (Real.log (n : ℝ) - 10) ≤ (n : ℝ) * mertens1 n := by nlinarith
    have := le_of_mul_le_mul_left h2 hn_pos; linarith
  · have h2 : (n : ℝ) * mertens1 n ≤ (n : ℝ) * (Real.log (n : ℝ) + 10) := by nlinarith
    have := le_of_mul_le_mul_left h2 hn_pos; linarith

private lemma mertens1_succ_sub (m : ℕ) (hm : 1 ≤ m) :
    mertens1 m - mertens1 (m - 1) =
      if Nat.Prime m then Real.log (m : ℝ) / (m : ℝ) else 0 := by
  unfold mertens1
  have hI : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hI, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by intro h; exact hnm (Finset.mem_filter.mp h).1)]; ring
  · ring

private lemma sum_by_parts_Ioc (f g : ℕ → ℝ) (a b : ℕ) (hab : a < b) :
    (∑ m ∈ Finset.Ioc a b, (f m - f (m - 1)) * g m) =
      f b * g b - f a * g (a + 1) +
        ∑ m ∈ Finset.Ioo a b, f m * (g m - g (m + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ioo a (a + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty]
    simp only [Nat.add_sub_cancel]; ring
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnm1 : k + 1 ∉ Finset.Ioc a k := by simp only [Finset.mem_Ioc]; omega
    have hIoo : Finset.Ioo a (k + 1) = insert k (Finset.Ioo a k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnm2 : k ∉ Finset.Ioo a k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoc, Finset.sum_insert hnm1, hIoo, Finset.sum_insert hnm2, ih]
    simp only [Nat.add_sub_cancel]; ring

private lemma tele_inv_log (N₁ N₂ : ℕ) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂,
      (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) =
    1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ) := by
  induction N₂, hN using Nat.le_induction with
  | base =>
    have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty]; ring
  | succ k hk ih =>
    have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hIoo, Finset.sum_insert (by simp only [Finset.mem_Ioo]; omega), ih]; ring

private lemma tele_loglog (N₁ N₂ : ℕ) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂,
      (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) =
    Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
  induction N₂, hN using Nat.le_induction with
  | base =>
    have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty]; ring
  | succ k hk ih =>
    have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hIoo, Finset.sum_insert (by simp only [Finset.mem_Ioo]; omega), ih]; ring

private lemma tele_rec_le_one (N₁ N₂ : ℕ) (hN₁ : 3 ≤ N₁) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 := by
  have hEq : (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) =
      1 / (N₁ : ℝ) - 1 / ((N₂ - 1 : ℕ) : ℝ) := by
    induction N₂, hN using Nat.le_induction with
    | base =>
      have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [hE, Finset.sum_empty, Nat.succ_sub_one]; ring
    | succ k hk ih =>
      have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [hIoo, Finset.sum_insert (by simp only [Finset.mem_Ioo]; omega), ih, Nat.succ_sub_one]; ring
  rw [hEq]
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have h1 : 1 / (N₁ : ℝ) ≤ 1 := by rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
  have h2 : (0 : ℝ) ≤ 1 / ((N₂ - 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma log_mul_inv_diff_bounds (N₁ m : ℕ) (hN₁ : 3 ≤ N₁) (hmN1 : N₁ < m) :
    Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) -
      (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤
      Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ∧
    Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlm1 : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
  constructor
  · have hlm_ge : Real.log (N₁ : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log hN1_pos (by exact_mod_cast hmN1.le)
    have hlm1_ge : 1 ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 1)
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) (he.trans h3)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlm1 hlm)
    rw [Real.log_div hlm1.ne' hlm.ne'] at h1
    have hdiff_log : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', Nat.cast_add, Nat.cast_one] at h
      have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
      rw [Nat.cast_add, Nat.cast_one]; linarith only [h, h2]
    have hdiff_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      linarith [Real.log_le_log hm_pos (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ m + 1))]
    have hgap : (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) - 1) -
        Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
          (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by field_simp [hlm.ne', hlm1.ne']
    have hsq_le : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 ≤
        1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        have : 1 ≤ m - 1 := by omega
        exact_mod_cast this
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hrec : 1 / ((m : ℝ) ^ 2) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
        have hEq : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']; linarith
        rw [hEq]
        apply one_div_le_one_div_of_le (by positivity)
        rw [hcast]; nlinarith
      calc
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by nlinarith
        _ = 1 / ((m : ℝ) ^ 2) := by ring
        _ ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := hrec
    have hden_ge : Real.log (N₁ : ℝ) ≤ Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by nlinarith
    have hdiv_le : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
        (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
        (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
      calc
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
            (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))
            ≤ (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) /
                (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hsq_le (by positivity)
        _ ≤ (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) / Real.log (N₁ : ℝ) :=
              div_le_div_of_nonneg_left (by linarith [sq_nonneg (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))])
                hlogN1_pos hden_ge
        _ = (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by ring
    linarith only [h1, hgap, hdiv_le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hlm hlm1)
    rw [Real.log_div hlm.ne' hlm1.ne'] at h1
    have h2 : Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
        1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) := by field_simp [hlm.ne', hlm1.ne']
    linarith only [h1, h2]

private lemma reciprocal_prime_sum_interval (N₁ N₂ : ℕ) (hN₁ : 3 ≤ N₁) (hN : N₁ < N₂) :
    Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) - 25 / Real.log (N₁ : ℝ) ≤
      (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) + 25 / Real.log (N₁ : ℝ) := by
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hlogN1p1_pos : 0 < Real.log ((N₁ + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₁ + 1))
  have hlogN2_pos : 0 < Real.log (N₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₂))
  have hlog_mono_1 : Real.log (N₁ : ℝ) ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
    Real.log_le_log hN1_pos (by exact_mod_cast (by omega : N₁ ≤ N₁ + 1))
  have hsum_eq : (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ m ∈ Finset.Ioc N₁ N₂, (mertens1 m - mertens1 (m - 1)) * (1 / Real.log (m : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_gt : N₁ < m := (Finset.mem_Ioc.mp hm).1
    rw [mertens1_succ_sub m (by omega)]
    split_ifs with hp
    · have hlm : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
      field_simp [hlm]
    · simp
  rw [hsum_eq, sum_by_parts_Ioc mertens1 (fun m => 1 / Real.log (m : ℝ)) N₁ N₂ hN]
  have htele_inv := tele_inv_log N₁ N₂ hN
  have htele_loglog := tele_loglog N₁ N₂ hN
  have htele_rec := tele_rec_le_one N₁ N₂ hN₁ hN
  have hm1_N1 := abs_le.mp (mertens1_abs_sub_log_le N₁ (by omega))
  have hm1_N2 := abs_le.mp (mertens1_abs_sub_log_le N₂ (by omega))
  have hlog_step_N1 : Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ) ≤ 1 / (N₁ : ℝ) := by
    have hN1p_pos : (0 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hN1p_pos hN1_pos)
    rw [Real.log_div hN1p_pos.ne' hN1_pos.ne', Nat.cast_add, Nat.cast_one] at h1
    have h2 : ((N₁ : ℝ) + 1) / (N₁ : ℝ) - 1 = 1 / (N₁ : ℝ) := by field_simp [hN1_pos.ne']; ring
    rw [Nat.cast_add, Nat.cast_one]; linarith only [h1, h2]
  have hll_N1 : Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) - Real.log (Real.log (N₁ : ℝ)) ≤
      1 / Real.log (N₁ : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlogN1p1_pos hlogN1_pos)
    rw [Real.log_div hlogN1p1_pos.ne' hlogN1_pos.ne'] at h1
    have h2 : Real.log ((N₁ + 1 : ℕ) : ℝ) / Real.log (N₁ : ℝ) - 1 =
        (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log (N₁ : ℝ) := by
      field_simp [hlogN1_pos.ne']
    have h3 : 1 / (N₁ : ℝ) ≤ 1 := by rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
    calc
      Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) - Real.log (Real.log (N₁ : ℝ))
          ≤ (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log (N₁ : ℝ) := by linarith only [h1, h2]
      _ ≤ (1 / (N₁ : ℝ)) / Real.log (N₁ : ℝ) := div_le_div_of_nonneg_right hlog_step_N1 hlogN1_pos.le
      _ ≤ 1 / Real.log (N₁ : ℝ) := div_le_div_of_nonneg_right h3 hlogN1_pos.le
  have hterm_diff_nn : ∀ m ∈ Finset.Ioo N₁ N₂,
      0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    have hm1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hle : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ m + 1))
    linarith only [one_div_le_one_div_of_le hlm hle]
  have hinv_le : 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ 1 / Real.log (N₁ : ℝ) :=
    one_div_le_one_div_of_le hlogN1_pos hlog_mono_1
  have hinv_pos : 0 < 1 / Real.log (N₁ : ℝ) := one_div_pos.mpr hlogN1_pos
  have hten1 : 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) = 10 * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by ring
  have hten2 : 10 / Real.log (N₂ : ℝ) = 10 * (1 / Real.log (N₂ : ℝ)) := by ring
  have hten3 : 25 / Real.log (N₁ : ℝ) = 25 * (1 / Real.log (N₁ : ℝ)) := by ring
  constructor
  · have hsum_lb :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
            (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) -
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) ≤
        ∑ m ∈ Finset.Ioo N₁ N₂,
          mertens1 m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmN1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
      have hmbd := (abs_le.mp (mertens1_abs_sub_log_le m (by omega))).1
      have hdnn := hterm_diff_nn m hm
      have hml := (log_mul_inv_diff_bounds N₁ m hN₁ hmN1).1
      nlinarith only [hmbd, hdnn, hml]
    have hsplit_lb :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
            (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) -
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) =
        (∑ m ∈ Finset.Ioo N₁ N₂, (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) -
        (1 / Real.log (N₁ : ℝ)) * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) -
        10 * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit_lb, htele_loglog, htele_inv] at hsum_lb
    have hrec_mul : (1 / Real.log (N₁ : ℝ)) *
        (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 / Real.log (N₁ : ℝ) := by
      nlinarith only [htele_rec, hinv_pos]
    have hN2_end : 1 - 10 / Real.log (N₂ : ℝ) ≤ mertens1 N₂ * (1 / Real.log (N₂ : ℝ)) := by
      have h1 : Real.log (N₂ : ℝ) - 10 ≤ mertens1 N₂ := by linarith only [hm1_N2.1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log (N₂ : ℝ))
      have h3 : (Real.log (N₂ : ℝ) - 10) * (1 / Real.log (N₂ : ℝ)) = 1 - 10 / Real.log (N₂ : ℝ) := by
        field_simp [hlogN2_pos.ne']
      linarith only [h2, h3]
    have hN1_end : mertens1 N₁ * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) ≤
        1 + 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
      have h1 : mertens1 N₁ ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) + 10 := by linarith only [hm1_N1.2, hlog_mono_1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ))
      have h3 : (Real.log ((N₁ + 1 : ℕ) : ℝ) + 10) * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) =
          1 + 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by field_simp [hlogN1p1_pos.ne']
      linarith only [h2, h3]
    linarith only [hsum_lb, hrec_mul, hN2_end, hN1_end, hll_N1, hinv_le, hinv_pos, hten1, hten2, hten3]
  · have hsum_ub :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          mertens1 m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) ≤
        ∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmN1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
      have hmbd := (abs_le.mp (mertens1_abs_sub_log_le m (by omega))).2
      have hdnn := hterm_diff_nn m hm
      have hmu := (log_mul_inv_diff_bounds N₁ m hN₁ hmN1).2
      nlinarith only [hmbd, hdnn, hmu]
    have hsplit_ub :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) =
        (∑ m ∈ Finset.Ioo N₁ N₂, (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) +
        10 * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit_ub, htele_loglog, htele_inv] at hsum_ub
    have hN2_end : mertens1 N₂ * (1 / Real.log (N₂ : ℝ)) ≤ 1 + 10 / Real.log (N₂ : ℝ) := by
      have h1 : mertens1 N₂ ≤ Real.log (N₂ : ℝ) + 10 := by linarith only [hm1_N2.2]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log (N₂ : ℝ))
      have h3 : (Real.log (N₂ : ℝ) + 10) * (1 / Real.log (N₂ : ℝ)) = 1 + 10 / Real.log (N₂ : ℝ) := by
        field_simp [hlogN2_pos.ne']
      linarith only [h2, h3]
    have hN1_end : 1 - 1 / Real.log (N₁ : ℝ) - 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
        mertens1 N₁ * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
      have h1 : Real.log (N₁ : ℝ) - 10 ≤ mertens1 N₁ := by linarith only [hm1_N1.1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ))
      have h3 : (Real.log (N₁ : ℝ) - 10) * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) =
          1 - (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) -
            10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by field_simp [hlogN1p1_pos.ne']; ring
      have h4 : (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
          1 / Real.log (N₁ : ℝ) := by
        have hN1_ge1 : (1 : ℝ) / (N₁ : ℝ) ≤ 1 := by
          rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
        calc
          (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ)
              ≤ (1 / (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hlog_step_N1 hlogN1p1_pos.le
          _ ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hN1_ge1 hlogN1p1_pos.le
          _ ≤ 1 / Real.log (N₁ : ℝ) := hinv_le
      linarith only [h2, h3, h4]
    have hll_mono : Real.log (Real.log (N₁ : ℝ)) ≤ Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) :=
      Real.log_le_log hlogN1_pos hlog_mono_1
    linarith only [hsum_ub, hN2_end, hN1_end, hll_mono, hinv_le, hinv_pos, hten1, hten2, hten3]

private lemma reciprocal_prime_sum_Icc_bounds (N : ℕ) (hN : 4 ≤ N) :
    Real.log (Real.log (N : ℝ)) - 30 ≤ (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log (N : ℝ)) + 30 := by
  have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
      (Finset.Icc 1 3).filter Nat.Prime ∪ (Finset.Ioc 3 N).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h3 : p ≤ 3
      · left; exact ⟨⟨h1, h3⟩, hp⟩
      · right; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 3).filter Nat.Prime) ((Finset.Ioc 3 N).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsmall : ∑ p ∈ (Finset.Icc 1 3).filter Nat.Prime, (1 : ℝ) / (p : ℝ) = 5 / 6 := by
    have hset : (Finset.Icc 1 3).filter Nat.Prime = {2, 3} := by decide
    rw [hset, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]; norm_num
  have hrec := reciprocal_prime_sum_interval 3 N (le_refl 3) (by omega)
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (3 : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog3_le2 : Real.log (3 : ℝ) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hll3_nn : 0 ≤ Real.log (Real.log (3 : ℝ)) := Real.log_nonneg hlog3_ge1
  have hll3_le1 : Real.log (Real.log (3 : ℝ)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log (3 : ℝ)); linarith
  have h25 : 25 / Real.log (3 : ℝ) ≤ 25 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [hsmall]
  constructor <;> linarith [hrec.1, hrec.2]

private lemma interval_reciprocal_prime_bounds (lam : ℝ) (hlam : 100 ≤ lam) :
    Real.log 2 - 55 / lam ≤
      (∑ p ∈ (Finset.Ioc ⌊Real.exp lam⌋₊ ⌊Real.exp (2 * lam)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Ioc ⌊Real.exp lam⌋₊ ⌊Real.exp (2 * lam)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log 2 + 55 / lam := by
  set N₁ := ⌊Real.exp lam⌋₊
  set N₂ := ⌊Real.exp (2 * lam)⌋₊
  have hexp_ge : 100 ≤ Real.exp lam := by have := Real.add_one_le_exp lam; linarith
  have hexp2_ge : Real.exp lam * Real.exp lam = Real.exp (2 * lam) := by
    rw [← Real.exp_add]; congr 1; ring
  have hN1_le : (N₁ : ℝ) ≤ Real.exp lam := Nat.floor_le (Real.exp_pos lam).le
  have hN1_gt : Real.exp lam - 1 < (N₁ : ℝ) := Nat.sub_one_lt_floor (Real.exp lam)
  have hN2_le : (N₂ : ℝ) ≤ Real.exp (2 * lam) := Nat.floor_le (Real.exp_pos (2 * lam)).le
  have hN2_gt : Real.exp (2 * lam) - 1 < (N₂ : ℝ) := Nat.sub_one_lt_floor (Real.exp (2 * lam))
  have hN1_ge3 : 3 ≤ N₁ := Nat.le_floor (by linarith : (3 : ℝ) ≤ Real.exp lam)
  have hN1_lt_N2 : N₁ < N₂ := by
    have hlt : ((N₁ + 1 : ℕ) : ℝ) ≤ Real.exp (2 * lam) := by push_cast; nlinarith
    have h1 : N₁ + 1 ≤ N₂ := Nat.le_floor hlt; omega
  have hN1_half : Real.exp lam / 2 ≤ (N₁ : ℝ) := by linarith
  have hN2_half : Real.exp (2 * lam) / 2 ≤ (N₂ : ℝ) := by nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlogN1_le : Real.log (N₁ : ℝ) ≤ lam := by
    calc Real.log (N₁ : ℝ) ≤ Real.log (Real.exp lam) := Real.log_le_log (by linarith) hN1_le
      _ = lam := Real.log_exp lam
  have hlogN1_ge : lam - 1 ≤ Real.log (N₁ : ℝ) := by
    have h1 : lam - Real.log 2 ≤ Real.log (N₁ : ℝ) := by
      calc lam - Real.log 2 = Real.log (Real.exp lam / 2) := by
            rw [Real.log_div (Real.exp_pos lam).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₁ : ℝ) := Real.log_le_log (by positivity) hN1_half
    linarith
  have hlogN2_le : Real.log (N₂ : ℝ) ≤ 2 * lam := by
    calc Real.log (N₂ : ℝ) ≤ Real.log (Real.exp (2 * lam)) := Real.log_le_log (by nlinarith) hN2_le
      _ = 2 * lam := Real.log_exp (2 * lam)
  have hlogN2_ge : 2 * lam - 1 ≤ Real.log (N₂ : ℝ) := by
    have h1 : 2 * lam - Real.log 2 ≤ Real.log (N₂ : ℝ) := by
      calc 2 * lam - Real.log 2 = Real.log (Real.exp (2 * lam) / 2) := by
            rw [Real.log_div (Real.exp_pos (2 * lam)).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₂ : ℝ) := Real.log_le_log (by positivity) hN2_half
    linarith
  have h25_le : 25 / Real.log (N₁ : ℝ) ≤ 50 / lam := by
    have hhalf : lam / 2 ≤ Real.log (N₁ : ℝ) := by linarith
    calc 25 / Real.log (N₁ : ℝ) ≤ 25 / (lam / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hhalf
      _ = 50 / lam := by ring
  have hll_upper : Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) ≤ Real.log 2 + 2 / lam := by
    have h1 : Real.log (Real.log (N₂ : ℝ)) ≤ Real.log (2 * lam) := Real.log_le_log (by linarith) hlogN2_le
    have h2 : Real.log (lam - 1) ≤ Real.log (Real.log (N₁ : ℝ)) := Real.log_le_log (by linarith) hlogN1_ge
    have h3 : Real.log (2 * lam) - Real.log (lam - 1) = Real.log 2 + Real.log (lam / (lam - 1)) := by
      rw [Real.log_mul (by norm_num) (by linarith), Real.log_div (by linarith) (by linarith)]; ring
    have h4 : Real.log (lam / (lam - 1)) ≤ 2 / lam := by
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < lam) (by linarith : 0 < lam - 1))
      have hb : lam / (lam - 1) - 1 = 1 / (lam - 1) := by field_simp [(show lam - 1 ≠ 0 by linarith)]; ring
      have hc : 1 / (lam - 1) ≤ 2 / lam := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    linarith
  have hll_lower : Real.log 2 - 2 / lam ≤ Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) := by
    have h1 : Real.log (2 * lam - 1) ≤ Real.log (Real.log (N₂ : ℝ)) := Real.log_le_log (by linarith) hlogN2_ge
    have h2 : Real.log (Real.log (N₁ : ℝ)) ≤ Real.log lam := Real.log_le_log (by linarith) hlogN1_le
    have h3 : Real.log (2 * lam - 1) - Real.log lam = Real.log 2 - Real.log ((2 * lam) / (2 * lam - 1)) := by
      rw [Real.log_div (by linarith) (by linarith), Real.log_mul (by norm_num) (by linarith)]; ring
    have h4 : Real.log ((2 * lam) / (2 * lam - 1)) ≤ 2 / lam := by
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 2 * lam) (by linarith : 0 < 2 * lam - 1))
      have hb : (2 * lam) / (2 * lam - 1) - 1 = 1 / (2 * lam - 1) := by
        field_simp [(show 2 * lam - 1 ≠ 0 by linarith)]; ring
      have hc : 1 / (2 * lam - 1) ≤ 2 / lam := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    linarith
  have hrec := reciprocal_prime_sum_interval N₁ N₂ hN1_ge3 hN1_lt_N2
  have h52 : 50 / lam + 2 / lam ≤ 55 / lam := by
    have : 50 / lam + 2 / lam = 52 / lam := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  constructor <;> linarith only [hrec.1, hrec.2, hll_lower, hll_upper, h25_le, h52]

private lemma excised_primes_sum_le (H : ℕ) (hH : 4 ≤ H) (u : ℝ) (hu : 1 ≤ u) :
    (∑ p ∈ (Finset.Icc 1 H).filter (fun p => Nat.Prime p ∧ p ∣ H ∧ Real.exp u < (p : ℝ)),
      (1 : ℝ) / (p : ℝ)) ≤ (Real.log (H : ℝ) / u) * Real.exp (-u) := by
  set E := (Finset.Icc 1 H).filter (fun p => Nat.Prime p ∧ p ∣ H ∧ Real.exp u < (p : ℝ))
  have hprod_dvd : (∏ p ∈ E, p) ∣ H := by
    refine Finset.prod_primes_dvd H ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1.prime
    · intro p hp; exact (Finset.mem_filter.mp hp).2.2.1
  have hprod_le : ((∏ p ∈ E, p : ℕ) : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < H) hprod_dvd
  have hcard_bound : (E.card : ℝ) * u ≤ Real.log (H : ℝ) := by
    have h1 : (Real.exp u) ^ E.card ≤ ((∏ p ∈ E, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos u).le) ?_
      intro p hp; exact (Finset.mem_filter.mp hp).2.2.2.le
    have h2 : Real.exp ((E.card : ℝ) * u) ≤ (H : ℝ) := by
      rw [mul_comm, Real.exp_mul, Real.rpow_natCast]; exact h1.trans hprod_le
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hcard_le : (E.card : ℝ) ≤ Real.log (H : ℝ) / u := by rwa [le_div_iff₀ (by linarith)]
  calc
    (∑ p ∈ E, (1 : ℝ) / (p : ℝ)) ≤ ∑ _p ∈ E, Real.exp (-u) := by
      apply Finset.sum_le_sum; intro p hp
      have hgt : Real.exp u < (p : ℝ) := (Finset.mem_filter.mp hp).2.2.2
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos u) hgt.le
    _ = (E.card : ℝ) * Real.exp (-u) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (H : ℝ) / u) * Real.exp (-u) := mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le

private lemma tail_series_bound (Λ : ℝ) (r M : ℕ) (hΛ_nn : 0 ≤ Λ) (hr : 5 * Λ ≤ (2 * r : ℝ)) :
    (∑ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ)) ≤ 3 * ((3 : ℝ) / 5) ^ (2 * r) := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hterm : ∀ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ) ≤ ((3 : ℝ) / 5) ^ m := by
    intro m hm
    have hm_gt : 2 * r < m := (Finset.mem_Ioc.mp hm).1
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hst : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) := by
      have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (m + 1)
      have hsingle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := hsingle.trans hexp
      rwa [div_le_iff₀ hfac_pos] at hle
    have hexp_eq : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
    have hfac_ge : ((m : ℝ) / 3) ^ m ≤ (m.factorial : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc
        (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (m.factorial : ℝ) := by rwa [← hexp_eq]
        _ ≤ 3 ^ m * (m.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos 1).le he m) hfac_pos.le
        _ = (m.factorial : ℝ) * 3 ^ m := by ring
    have h5Λ : 5 * Λ ≤ (m : ℝ) := by
      have : (2 * r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_gt.le
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hratio : Λ / ((m : ℝ) / 3) ≤ 3 / 5 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc
      Λ ^ m / (m.factorial : ℝ) ≤ Λ ^ m / ((m : ℝ) / 3) ^ m :=
        div_le_div_of_nonneg_left (pow_nonneg hΛ_nn m) (by positivity) hfac_ge
      _ = (Λ / ((m : ℝ) / 3)) ^ m := (div_pow _ _ _).symm
      _ ≤ ((3 : ℝ) / 5) ^ m := pow_le_pow_left₀ (by positivity) hratio m
  calc
    (∑ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ))
        ≤ ∑ m ∈ Finset.Ioc (2 * r) M, ((3 : ℝ) / 5) ^ m := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ (Finset.range (M + 1)).image (fun k => k + (2 * r + 1)), ((3 : ℝ) / 5) ^ m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm
          rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
          exact Finset.mem_image.mpr ⟨m - (2 * r + 1), Finset.mem_range.mpr (by omega), by omega⟩
    _ = ∑ k ∈ Finset.range (M + 1), ((3 : ℝ) / 5) ^ (k + (2 * r + 1)) := by
          rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    _ = ((3 : ℝ) / 5) ^ (2 * r + 1) * ∑ k ∈ Finset.range (M + 1), ((3 : ℝ) / 5) ^ k := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_add, mul_comm]
    _ ≤ ((3 : ℝ) / 5) ^ (2 * r + 1) * (5 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (3 : ℝ) / 5 ≠ 1)]
          have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ (M + 1) := by positivity
          have heq : (((3 : ℝ) / 5) ^ (M + 1) - 1) / ((3 : ℝ) / 5 - 1) =
              (5 / 2) * (1 - ((3 : ℝ) / 5) ^ (M + 1)) := by ring
          linarith
    _ ≤ 3 * ((3 : ℝ) / 5) ^ (2 * r) := by
          rw [pow_succ]
          have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ (2 * r) := by positivity
          linarith

private lemma card_subsets_lt (B m : ℕ) :
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card ≤ m * (B + 1) ^ m := by
  have hsub : (Finset.range B).powerset.filter (fun S => S.card < m) ⊆
      (Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hpow, hlt⟩
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr hlt,
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hpow, rfl⟩⟩
  calc
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card
        ≤ ((Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range m, ((Finset.range B).powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range m, B.choose j := by
          apply Finset.sum_congr rfl; intro j _; rw [Finset.card_powersetCard, Finset.card_range]
    _ ≤ ∑ _j ∈ Finset.range m, (B + 1) ^ m := by
          apply Finset.sum_le_sum; intro j hj
          have hjlt : j < m := Finset.mem_range.mp hj
          calc B.choose j ≤ B ^ j := Nat.choose_le_pow B j
            _ ≤ (B + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ B) j
            _ ≤ (B + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos B) hjlt.le
    _ = m * (B + 1) ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma alt_sum_choose (m k : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ)) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (m.choose (r + 1) : ℝ) = ((m - 1).choose r : ℝ) + ((m - 1).choose (r + 1) : ℝ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Nat.choose_succ_succ]
      push_cast; ring
    rw [hpascal, pow_succ]; ring

private lemma bonferroni_even_upper {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) :
    (if s = ∅ then (1 : ℝ) else 0) ≤
      ∑ t ∈ s.powerset.filter (fun t => t.card ≤ 2 * r), (-1 : ℝ) ^ t.card := by
  by_cases hs : s = ∅
  · subst hs
    have h1 : (∅ : Finset α).powerset.filter (fun t => t.card ≤ 2 * r) = {∅} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
        and_iff_left_iff_imp]
      intro rfl; simp
    rw [h1, Finset.sum_singleton]; simp
  · rw [ite_eq_right (fun h => (hs h).elim)]
    have hset : s.powerset.filter (fun t => t.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => s.powersetCard j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨ht, hcard⟩; exact ⟨t.card, by omega, ht, rfl⟩
      · rintro ⟨j, hj, ht, hcard⟩; exact ⟨ht, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ) (fun j => s.powersetCard j) := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro t hti htj
      exact hij ((Finset.mem_powersetCard.mp hti).2.symm.trans (Finset.mem_powersetCard.mp htj).2)
    rw [hset, Finset.sum_biUnion hdisj]
    have hsimp : (∑ j ∈ Finset.range (2 * r + 1), ∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) =
        ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * (s.card.choose j : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      have hin : (∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) = ∑ _t ∈ s.powersetCard j, (-1 : ℝ) ^ j := by
        apply Finset.sum_congr rfl; intro t ht; rw [(Finset.mem_powersetCard.mp ht).2]
      rw [hin, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hsimp, alt_sum_choose s.card (2 * r)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)), pow_mul]
    norm_num

private lemma elem_symm_le_pow_div_fact {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) (hf : ∀ x ∈ P, 0 ≤ f x) (m : ℕ) :
    (∑ D ∈ P.powersetCard m, ∏ x ∈ D, f x) ≤ (∑ x ∈ P, f x) ^ m / (m.factorial : ℝ) := by
  induction P using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ k =>
      have hE : (∅ : Finset α).powersetCard (k + 1) = ∅ := by
        ext D; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hc⟩; simp at hc
      rw [hE, Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.succ_ne_zero k), zero_div]
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    cases m with
    | zero => simp
    | succ k =>
      have hsplit : (insert a s).powersetCard (k + 1) =
          s.powersetCard (k + 1) ∪ (s.powersetCard k).image (insert a) := by
        ext D
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases haD : a ∈ D
          · right
            refine ⟨D.erase a, ⟨?_, ?_⟩, Finset.insert_erase haD⟩
            · intro x hx
              have hxD := Finset.mem_of_mem_erase hx
              exact (Finset.mem_insert.mp (hsub hxD)).resolve_left (Finset.ne_of_mem_erase hx)
            · rw [Finset.card_erase_of_mem haD, hcard]; omega
          · left
            refine ⟨?_, hcard⟩
            intro x hx
            exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h => haD (h ▸ hx))
        · rintro (⟨hsub, hcard⟩ | ⟨E, ⟨hsub, hcard⟩, rfl⟩)
          · exact ⟨hsub.trans (Finset.subset_insert a s), hcard⟩
          · have haE : a ∉ E := fun h => ha (hsub h)
            exact ⟨Finset.insert_subset_insert a hsub, by rw [Finset.card_insert_of_notMem haE, hcard]⟩
      have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
        rw [Finset.disjoint_left]; intro D hD1 hD2
        rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hD1).1 (Finset.mem_insert_self a E))
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
      · have himg : (∑ E ∈ s.powersetCard k, ∏ x ∈ insert a E, f x) =
            f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro E hE
          have haE : a ∉ E := fun h => ha ((Finset.mem_powersetCard.mp hE).1 h)
          rw [Finset.prod_insert haE]
        rw [himg, Finset.sum_insert ha]
        set S := ∑ x ∈ s, f x
        have hS_nn : 0 ≤ S := Finset.sum_nonneg hfs
        have hih1 := ih hfs (k + 1)
        have hih2 := ih hfs k
        have hbinom : S ^ (k + 1) + (k + 1 : ℝ) * f a * S ^ k ≤ (f a + S) ^ (k + 1) := by
          rw [add_comm (f a) S, add_pow]
          have hpair2 : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hpair2
            (f := fun m => S ^ m * f a ^ (k + 1 - m) * ((k + 1).choose m : ℝ))
            (fun i _ _ => by positivity)
          rw [Finset.sum_pair (by omega : k ≠ k + 1)] at hle2
          have hch1 : (k + 1).choose k = k + 1 := by rw [Nat.choose_symm_add]; simp
          have hch2 : (k + 1).choose (k + 1) = 1 := Nat.choose_self (k + 1)
          have hsub1 : k + 1 - k = 1 := by omega
          have hsub2 : k + 1 - (k + 1) = 0 := by omega
          rw [hch1, hch2, hsub1, hsub2] at hle2
          simp only [pow_one, pow_zero, Nat.cast_one, Nat.cast_add, mul_one] at hle2
          have hrw : S ^ k * f a * ((k : ℝ) + 1) + S ^ (k + 1) =
              S ^ (k + 1) + ((k : ℝ) + 1) * f a * S ^ k := by ring
          linarith only [hle2, hrw]
        have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
        have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        calc
          (∑ D ∈ s.powersetCard (k + 1), ∏ x ∈ D, f x) + f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x
              ≤ S ^ (k + 1) / ((k + 1).factorial : ℝ) + f a * (S ^ k / (k.factorial : ℝ)) := by
                linarith [mul_le_mul_of_nonneg_left hih2 hfa]
          _ = (S ^ (k + 1) + (k + 1 : ℝ) * f a * S ^ k) / ((k + 1).factorial : ℝ) := by
                rw [hfac]; field_simp [hkfac_pos.ne', (show (k + 1 : ℝ) ≠ 0 by positivity)]
          _ ≤ (f a + S) ^ (k + 1) / ((k + 1).factorial : ℝ) := div_le_div_of_nonneg_right hbinom hfac_pos.le
      · intro E₁ hE₁ E₂ hE₂ heq
        have ha1 : a ∉ E₁ := fun h => ha ((Finset.mem_powersetCard.mp hE₁).1 h)
        have ha2 : a ∉ E₂ := fun h => ha ((Finset.mem_powersetCard.mp hE₂).1 h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this

private lemma prod_one_sub_eq_powerset {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ) :
    (∏ x ∈ P, (1 - f x)) = ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * (∏ x ∈ D, f x) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have himg : (∑ D ∈ s.powerset, (-1 : ℝ) ^ (insert a D).card * ∏ x ∈ insert a D, f x) =
            -f a * ∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * ∏ x ∈ D, f x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro D hD
          have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
          rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD, pow_succ]; ring
        rw [himg]; ring
      · intro D₁ hD₁ D₂ hD₂ heq
        have ha1 : a ∉ D₁ := fun h => ha (Finset.mem_powerset.mp hD₁ h)
        have ha2 : a ∉ D₂ := fun h => ha (Finset.mem_powerset.mp hD₂ h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]; intro D hD1 hD2
      rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a E))

private lemma count_Ioo_mod_approx (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Finset.Ioo 0 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 2 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hupper : ((Finset.Ioo 0 X).filter (fun n => n % d = r)).card ≤ X / d + 1 := by
    have hinj : Set.InjOn (fun n => n / d) (((Finset.Ioo 0 X).filter (fun n => n % d = r)) : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxr : x % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hyr : y % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      calc x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
        _ = d * (y / d) + y % d := by rw [hxy, hxr, hyr]
        _ = y := Nat.div_add_mod y d
    have hmap : Set.MapsTo (fun n => n / d)
        (((Finset.Ioo 0 X).filter (fun n => n % d = r)) : Set ℕ) ((Finset.range (X / d + 1)) : Set ℕ) := by
      intro x hx
      have hxlt : x < X := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxlt.le)))
    simpa using Finset.card_le_card_of_injOn (fun n => n / d) hmap hinj
  have hlower : X / d - 1 ≤ ((Finset.Ioo 0 X).filter (fun n => n % d = r)).card := by
    have hinj : Set.InjOn (fun q => (q + 1) * d + r) ((Finset.range (X / d - 1)) : Set ℕ) := by
      intro x _ y _ hxy
      dsimp only at hxy
      have h1 : (x + 1) * d = (y + 1) * d := Nat.add_right_cancel hxy
      have h2 := Nat.eq_of_mul_eq_mul_right hd h1; omega
    have hmap : Set.MapsTo (fun q => (q + 1) * d + r) ((Finset.range (X / d - 1)) : Set ℕ)
        (((Finset.Ioo 0 X).filter (fun n => n % d = r)) : Set ℕ) := by
      intro q hq
      have hqlt : q < X / d - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hq)
      have hltX : (q + 1) * d + r < X := by
        have h1 : (q + 2) * d ≤ (X / d) * d := Nat.mul_le_mul_right d (by omega)
        have h2 : (X / d) * d ≤ X := Nat.div_mul_le_self X d; nlinarith
      have hpos : 0 < (q + 1) * d + r := by nlinarith
      have hmod : ((q + 1) * d + r) % d = r := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpos, hltX⟩, hmod⟩)
    simpa using Finset.card_le_card_of_injOn (fun q => (q + 1) * d + r) hmap hinj
  have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hdiv_ge : (X : ℝ) / (d : ℝ) - 1 ≤ ((X / d : ℕ) : ℝ) := by
    have hlt : X < (X / d + 1) * d := by
      have := Nat.div_add_mod X d; have := Nat.mod_lt X hd; nlinarith
    have hltR : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hdR]; linarith
  have hupperR : (((Finset.Ioo 0 X).filter (fun n => n % d = r)).card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hupper
  have hlowerR : ((X / d : ℕ) : ℝ) - 1 ≤ (((Finset.Ioo 0 X).filter (fun n => n % d = r)).card : ℝ) := by
    by_cases h0 : X / d = 0
    · rw [h0]; simp; linarith
    · have : ((X / d - 1 : ℕ) : ℝ) = ((X / d : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
      rw [← this]; exact_mod_cast hlower
  rw [abs_le]; constructor <;> linarith

private lemma unique_affine_bad_residue_general (H a q : ℕ) (hq : Nat.Prime q) (ha : ¬ q ∣ a) :
    ∃ r₀ : ℕ, r₀ < q ∧ (¬ q ∣ H → r₀ ≠ 0) ∧ ∀ m : ℕ, (a * m) % q = H % q ↔ m % q = r₀ := by
  have : Fact q.Prime := ⟨hq⟩
  have haZ : (a : ZMod q) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a q).mp h)
  let z : ZMod q := (a : ZMod q)⁻¹ * (H : ZMod q)
  refine ⟨z.val, ZMod.val_lt z, ?_, ?_⟩
  · intro hH h0
    have hHZ : (H : ZMod q) ≠ 0 := fun h => hH ((ZMod.natCast_eq_zero_iff H q).mp h)
    exact mul_ne_zero (inv_ne_zero haZ) hHZ ((ZMod.val_eq_zero z).mp h0)
  · intro m
    have hmod1 : (a * m) % q = H % q ↔ ((a * m : ℕ) : ZMod q) = (H : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff (a * m) H q).symm
    have hmod2 : m % q = z.val ↔ (m : ZMod q) = (z.val : ZMod q) := by
      have hlt : z.val % q = z.val := Nat.mod_eq_of_lt (ZMod.val_lt z)
      have hiff : m % q = z.val % q ↔ (m : ZMod q) = (z.val : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff m z.val q).symm
      rwa [hlt] at hiff
    rw [hmod1, hmod2, ZMod.natCast_zmod_val, Nat.cast_mul]
    constructor
    · intro h
      calc (m : ZMod q) = (a : ZMod q)⁻¹ * ((a : ZMod q) * (m : ZMod q)) := by
              rw [← mul_assoc, inv_mul_cancel₀ haZ, one_mul]
        _ = (a : ZMod q)⁻¹ * (H : ZMod q) := by rw [h]
    · intro h; rw [h]; dsimp only [z]; rw [← mul_assoc, mul_inv_cancel₀ haZ, one_mul]

private lemma bad_residues_card_affine_symm (H a : ℕ) (P₂ D : Finset ℕ)
    (hD : ∀ q ∈ D, Nat.Prime q ∧ ¬ q ∣ a ∧ (q ∈ P₂ → ¬ q ∣ H)) :
    let d := ∏ q ∈ D, q
    ((Finset.range d).filter
      (fun m => ∀ q ∈ D, (a * m) % q = H % q ∨ (q ∈ P₂ ∧ m % q = 0))).card =
      ∏ q ∈ D, (if q ∈ P₂ then 2 else 1) := by
  induction D using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.notMem_empty, false_implies, implies_true, Finset.filter_true, Finset.card_range]
  | @insert p s hp ih =>
    intro d
    have hp_cond := hD p (Finset.mem_insert_self p s)
    have hs_cond : ∀ q ∈ s, Nat.Prime q ∧ ¬ q ∣ a ∧ (q ∈ P₂ → ¬ q ∣ H) :=
      fun q hq => hD q (Finset.mem_insert_of_mem hq)
    have ihs := ih hs_cond
    dsimp only at ihs
    set ds := ∏ q ∈ s, q
    have hd_eq : d = p * ds := Finset.prod_insert hp
    have hcop : Nat.Coprime p ds :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_cond.1 (hs_cond q hq).1).mpr (fun heq => hp (heq ▸ hq))
    have hds_pos : 0 < ds := Finset.prod_pos (fun q hq => (hs_cond q hq).1.pos)
    have hp_pos : 0 < p := hp_cond.1.pos
    let S_p : Finset ℕ := (Finset.range p).filter (fun r => (a * r) % p = H % p ∨ (p ∈ P₂ ∧ r = 0))
    have hSp_card : S_p.card = if p ∈ P₂ then 2 else 1 := by
      obtain ⟨r₀, hr0_lt, hr0_ne_of, hr0_iff⟩ := unique_affine_bad_residue_general H a p hp_cond.1 hp_cond.2.1
      by_cases hp2 : p ∈ P₂
      · have hr0_ne : r₀ ≠ 0 := hr0_ne_of (hp_cond.2.2 hp2)
        have hSp_eq : S_p = {r₀, 0} := by
          ext r
          simp only [S_p, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton, hp2, true_and]
          constructor
          · rintro ⟨hr_lt, haff | rfl⟩
            · left; have := (hr0_iff r).mp haff; rwa [Nat.mod_eq_of_lt hr_lt] at this
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨hr0_lt, Or.inl ((hr0_iff _).mpr (Nat.mod_eq_of_lt hr0_lt))⟩
            · exact ⟨hp_pos, Or.inr rfl⟩
        simp only [hp2, ↓reduceIte, hSp_eq, Finset.card_pair hr0_ne]
      · have hSp_eq : S_p = {r₀} := by
          ext r
          simp only [S_p, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hp2, false_and, or_false]
          constructor
          · rintro ⟨hr_lt, haff⟩
            have := (hr0_iff r).mp haff; rwa [Nat.mod_eq_of_lt hr_lt] at this
          · rintro rfl; exact ⟨hr0_lt, (hr0_iff _).mpr (Nat.mod_eq_of_lt hr0_lt)⟩
        simp only [hp2, ↓reduceIte, hSp_eq, Finset.card_singleton]
    let S_s : Finset ℕ :=
      (Finset.range ds).filter (fun b => ∀ q ∈ s, (a * b) % q = H % q ∨ (q ∈ P₂ ∧ b % q = 0))
    have hbij : ((Finset.range d).filter
        (fun m => ∀ q ∈ insert p s, (a * m) % q = H % q ∨ (q ∈ P₂ ∧ m % q = 0))).card =
        (S_p ×ˢ S_s).card := by
      refine Finset.card_bij (fun m _ => (m % p, m % ds)) ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨_, hcond⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · have hcp := hcond p (Finset.mem_insert_self p s)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hp_pos), ?_⟩
          rcases hcp with haff | ⟨hp2, h0⟩
          · left; rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          · right; exact ⟨hp2, h0⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hds_pos), ?_⟩
          intro q hq
          have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hq
          rw [Nat.mod_mod_of_dvd m hqdvd]
          rcases hcond q (Finset.mem_insert_of_mem hq) with haff | ⟨hq2, h0⟩
          · left; rw [Nat.mul_mod, Nat.mod_mod_of_dvd m hqdvd, ← Nat.mul_mod]; exact haff
          · right; exact ⟨hq2, h0⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have hlt1 : m₁ < p * ds := hd_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1
        have hlt2 : m₂ < p * ds := hd_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1
        have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
        exact hm
      · intro ⟨r, b⟩ hrb
        rcases Finset.mem_product.mp hrb with ⟨hr, hb⟩
        rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr_cond⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_cond⟩
        obtain ⟨m, hm_p, hm_ds⟩ := Nat.chineseRemainder hcop r b
        refine ⟨m % (p * ds), ?_, ?_⟩
        · have hlt_d : m % (p * ds) < d := by rw [hd_eq]; exact Nat.mod_lt m (Nat.mul_pos hp_pos hds_pos)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_d, ?_⟩
          intro q hq
          have hmp : m % p = r := by
            rw [Nat.ModEq] at hm_p; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)] at hm_p
          have hmds : m % ds = b := by
            rw [Nat.ModEq] at hm_ds; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at hm_ds
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · rw [Nat.mod_mod_of_dvd m (dvd_mul_right q ds), hmp]
            rcases hr_cond with haff | ⟨hp2, h0⟩
            · left
              have hr_mod : r % q = r := Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)
              rw [Nat.mul_mod, Nat.mod_mod_of_dvd m (dvd_mul_right q ds), hmp, ← hr_mod, ← Nat.mul_mod]
              exact haff
            · right; exact ⟨hp2, h0⟩
          · have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hqs
            have hmmod : (m % (p * ds)) % q = b % q := by
              rw [Nat.mod_mod_of_dvd m (dvd_mul_of_dvd_right hqdvd p), ← Nat.mod_mod_of_dvd m hqdvd, hmds]
            rw [hmmod]
            rcases hb_cond q hqs with haff | ⟨hq2, h0⟩
            · left; rw [Nat.mul_mod, hmmod, ← Nat.mul_mod]; exact haff
            · right; exact ⟨hq2, h0⟩
        · ext
          · dsimp only; rw [Nat.mod_mod_of_dvd m (dvd_mul_right p ds)]
            rw [Nat.ModEq] at hm_p; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)] at hm_p
          · dsimp only; rw [Nat.mod_mod_of_dvd m (dvd_mul_left ds p)]
            rw [Nat.ModEq] at hm_ds; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at hm_ds
    rw [hbij, Finset.card_product, hSp_card, ihs, Finset.prod_insert hp]

private lemma count_divisible_approx_affine_symm (X H a : ℕ)
    (hX : ∀ m ∈ Finset.Ioo 0 X, a * m < H) (P₂ D : Finset ℕ)
    (hD : ∀ q ∈ D, Nat.Prime q ∧ ¬ q ∣ a ∧ (q ∈ P₂ → ¬ q ∣ H)) :
    let ν : ℕ → ℝ := fun q => if q ∈ P₂ then 2 else 1
    |(((Finset.Ioo 0 X).filter
        (fun m => ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))).card : ℝ) -
      (X : ℝ) * (∏ q ∈ D, ν q / (q : ℝ))| ≤ 2 * (∏ q ∈ D, ν q) := by
  intro ν
  set d := ∏ q ∈ D, q
  have hd_pos : 0 < d := Finset.prod_pos (fun q hq => (hD q hq).1.pos)
  let bad := (Finset.range d).filter
    (fun m => ∀ q ∈ D, (a * m) % q = H % q ∨ (q ∈ P₂ ∧ m % q = 0))
  have hbad_card : bad.card = ∏ q ∈ D, (if q ∈ P₂ then 2 else 1) :=
    bad_residues_card_affine_symm H a P₂ D hD
  have hiff : ∀ m ∈ Finset.Ioo 0 X,
      (∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m)) ↔ m % d ∈ bad := by
    intro m hm
    have hltH : a * m < H := hX m hm
    simp only [bad, Finset.mem_filter, Finset.mem_range, Nat.mod_lt m hd_pos, true_and]
    refine forall₂_congr fun q hq => ?_
    have hqdvd : q ∣ d := Finset.dvd_prod_of_mem _ hq
    rw [Nat.mod_mod_of_dvd m hqdvd, Nat.mul_mod, Nat.mod_mod_of_dvd m hqdvd, ← Nat.mul_mod]
    have hq_pos : 0 < q := (hD q hq).1.pos
    have hsub_iff : q ∣ (H - a * m) ↔ (a * m) % q = H % q := by
      have hEq : H = a * m + (H - a * m) := (Nat.add_sub_of_le hltH.le).symm
      constructor
      · intro hdiv; obtain ⟨k, hk⟩ := hdiv; rw [hEq, hk, Nat.add_mul_mod_self_left]
      · intro hmod
        have hadd := Nat.add_mod (a * m) (H - a * m) q
        rw [← hEq, ← hmod] at hadd
        have hlt1 : (a * m) % q < q := Nat.mod_lt (a * m) hq_pos
        have hlt2 : (H - a * m) % q < q := Nat.mod_lt (H - a * m) hq_pos
        have h0 : (H - a * m) % q = 0 := by
          by_contra hne
          by_cases hltq : (a * m) % q + (H - a * m) % q < q
          · rw [Nat.mod_eq_of_lt hltq] at hadd; omega
          · have hsublt : (a * m) % q + (H - a * m) % q - q < q := by omega
            have hmodsub : ((a * m) % q + (H - a * m) % q) % q =
                (a * m) % q + (H - a * m) % q - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsublt]
            rw [hmodsub] at hadd; omega
        exact Nat.dvd_of_mod_eq_zero h0
    constructor
    · rintro (h1 | ⟨hq2, h2⟩)
      · left; exact hsub_iff.mp h1
      · right; exact ⟨hq2, Nat.mod_eq_zero_of_dvd h2⟩
    · rintro (h1 | ⟨hq2, h2⟩)
      · left; exact hsub_iff.mpr h1
      · right; exact ⟨hq2, Nat.dvd_of_mod_eq_zero h2⟩
  have hpart : ((Finset.Ioo 0 X).filter
      (fun m => ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))).card =
      ∑ r ∈ bad, ((Finset.Ioo 0 X).filter (fun m => m % d = r)).card := by
    rw [Finset.filter_congr hiff]
    have hbi : (Finset.Ioo 0 X).filter (fun m => m % d ∈ bad) =
        bad.biUnion (fun r => (Finset.Ioo 0 X).filter (fun m => m % d = r)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hm, hr⟩; exact ⟨m % d, hr, hm, rfl⟩
      · rintro ⟨r, hr, hm, heq⟩; exact ⟨hm, heq ▸ hr⟩
    rw [hbi, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    exact hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)
  have hbad_cast : (bad.card : ℝ) = ∏ q ∈ D, ν q := by
    rw [hbad_card, Nat.cast_prod]
    apply Finset.prod_congr rfl; intro q _; dsimp only [ν]; split_ifs <;> norm_num
  have hprod_eq : (X : ℝ) * (∏ q ∈ D, ν q / (q : ℝ)) = ∑ _r ∈ bad, (X : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hbad_cast, Finset.prod_div_distrib, Nat.cast_prod]; ring
  rw [hpart, Nat.cast_sum, hprod_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ bad, ((((Finset.Ioo 0 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ))|
        ≤ ∑ r ∈ bad, |(((Finset.Ioo 0 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ bad, (2 : ℝ) :=
          Finset.sum_le_sum fun r hr => count_Ioo_mod_approx X d r hd_pos
            (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = 2 * (∏ q ∈ D, ν q) := by rw [Finset.sum_const, nsmul_eq_mul, hbad_cast]; ring

private lemma brun_pure_sieve_affine_symm (X H a r : ℕ)
    (hX : ∀ m ∈ Finset.Ioo 0 X, a * m < H) (Q₁ P₂ : Finset ℕ)
    (hQ : ∀ q ∈ Q₁, Nat.Prime q ∧ ¬ q ∣ a ∧ (q ∈ P₂ → ¬ q ∣ H)) :
    let ν : ℕ → ℝ := fun q => if q ∈ P₂ then 2 else 1
    let Λ : ℝ := ∑ q ∈ Q₁, ν q / (q : ℝ)
    (((Finset.Ioo 0 X).filter
      (fun m => ∀ q ∈ Q₁, ¬ (q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m)))).card : ℝ) ≤
      (X : ℝ) * Real.exp (-Λ) +
      (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
      2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by
  intro ν Λ
  let badQ := fun m => Q₁.filter (fun q => q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))
  have h1 : (((Finset.Ioo 0 X).filter
      (fun m => ∀ q ∈ Q₁, ¬ (q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m)))).card : ℝ) =
      ∑ m ∈ Finset.Ioo 0 X, if badQ m = ∅ then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    apply Finset.filter_congr; intro m _; simp [badQ, Finset.filter_eq_empty_iff]
  have h2 : (∑ m ∈ Finset.Ioo 0 X, if badQ m = ∅ then (1 : ℝ) else 0) ≤
      ∑ m ∈ Finset.Ioo 0 X,
        ∑ D ∈ (badQ m).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card :=
    Finset.sum_le_sum (fun m _ => bonferroni_even_upper (badQ m) r)
  have hswap :
      (∑ m ∈ Finset.Ioo 0 X,
        ∑ D ∈ (badQ m).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card) =
      ∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card *
          (((Finset.Ioo 0 X).filter
            (fun m => ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))).card : ℝ) := by
    trans (∑ m ∈ Finset.Ioo 0 X, ∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        if ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m) then (-1 : ℝ) ^ D.card else 0)
    · apply Finset.sum_congr rfl; intro m _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext D; simp only [badQ, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun q hq => (Finset.mem_filter.mp (hsub hq)).1, hcard⟩,
          fun q hq => (Finset.mem_filter.mp (hsub hq)).2⟩
      · rintro ⟨⟨hsub, hcard⟩, hdiv⟩
        exact ⟨fun q hq => Finset.mem_filter.mpr ⟨hsub hq, hdiv q hq⟩, hcard⟩
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro D _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let f : ℕ → ℝ := fun q => ν q / (q : ℝ)
  have hf_nn : ∀ q ∈ Q₁, 0 ≤ f q := fun q hq => by
    dsimp only [f, ν]
    have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hQ q hq).1.pos
    split_ifs <;> positivity
  have happrox :
      (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card *
          (((Finset.Ioo 0 X).filter
            (fun m => ∀ q ∈ D, q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m))).card : ℝ)) ≤
      (X : ℝ) * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) +
      2 * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro D hDmem
    have hDsub : D ⊆ Q₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDc := count_divisible_approx_affine_symm X H a hX P₂ D (fun q hq => hQ q (hDsub hq))
    have hnu_le : (∏ q ∈ D, ν q) ≤ (2 : ℝ) ^ D.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun q _ => by dsimp only [ν]; split_ifs <;> norm_num) ?_
      intro q _; dsimp only [ν]; split_ifs <;> norm_num
    have hdiff := abs_le.mp hDc
    rcases Nat.even_or_odd D.card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hsign : (-1 : ℝ) ^ D.card = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
      rw [hsign]; linarith
    · have hsign : (-1 : ℝ) ^ D.card = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
      rw [hsign]; linarith
  have hmain_split :
      (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) ≤
      (∏ q ∈ Q₁, (1 - f q)) + ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ) := by
    rw [prod_one_sub_eq_powerset Q₁ f]
    have hpart := (Finset.sum_filter_add_sum_filter_not Q₁.powerset (fun D => D.card ≤ 2 * r)
      (fun D => (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q))).symm
    have htail : -(∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) ≤
        ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ) := by
      have hset : Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r) =
          (Finset.Ioc (2 * r) Q₁.card).biUnion (fun j => Q₁.powersetCard j) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ioc,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, hgt⟩; exact ⟨D.card, ⟨by omega, Finset.card_le_card hsub⟩, hsub, rfl⟩
        · rintro ⟨j, ⟨hj1, _⟩, hsub, hcard⟩; exact ⟨hsub, by omega⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Ioc (2 * r) Q₁.card : Set ℕ) (fun j => Q₁.powersetCard j) := by
        intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left]
        intro D hDi hDj
        exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
      calc
        -(∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q))
            ≤ |∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)| :=
              neg_le_abs _
        _ ≤ ∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r), |(-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r), ∏ q ∈ D, f q := by
              apply Finset.sum_congr rfl; intro D hD
              have hsub : D ⊆ Q₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Finset.prod_nonneg (fun q hq => hf_nn q (hsub hq)))]
        _ = ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, ∑ D ∈ Q₁.powersetCard j, ∏ q ∈ D, f q := by
              rw [hset, Finset.sum_biUnion hdisj]
        _ ≤ ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ) :=
              Finset.sum_le_sum fun j _ => elem_symm_le_pow_div_fact Q₁ f hf_nn j
    linarith
  have hprod_le_exp : (∏ q ∈ Q₁, (1 - f q)) ≤ Real.exp (-Λ) := by
    have hnn : ∀ q ∈ Q₁, 0 ≤ 1 - f q := fun q hq => by
      dsimp only [f, ν]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hQ q hq).1.two_le
      split_ifs
      · have : (2 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hq2; linarith
      · have : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
    have hstep : (∏ q ∈ Q₁, (1 - f q)) ≤ ∏ q ∈ Q₁, Real.exp (-f q) := by
      refine Finset.prod_le_prod₀ hnn ?_
      intro q _; have := Real.add_one_le_exp (-f q); linarith
    rwa [← Real.exp_sum, Finset.sum_neg_distrib] at hstep
  have herr_sum : (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) ≤
      ∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j := by
    have hset : Q₁.powerset.filter (fun D => D.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => Q₁.powersetCard j) := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hcard⟩; exact ⟨D.card, by omega, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, hcard⟩; exact ⟨hsub, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ) (fun j => Q₁.powersetCard j) := by
      intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left]
      intro D hDi hDj
      exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
    rw [hset, Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum; intro j _
    have hin : (∑ D ∈ Q₁.powersetCard j, (2 : ℝ) ^ D.card) =
        ((Q₁.card.choose j : ℕ) : ℝ) * (2 : ℝ) ^ j := by
      have hc : (∑ D ∈ Q₁.powersetCard j, (2 : ℝ) ^ D.card) = ∑ _D ∈ Q₁.powersetCard j, (2 : ℝ) ^ j :=
        Finset.sum_congr rfl fun D hD => by rw [(Finset.mem_powersetCard.mp hD).2]
      rw [hc, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [hin, mul_pow, mul_comm ((2 : ℝ) ^ j)]
    have hch : (Q₁.card.choose j : ℝ) ≤ (Q₁.card : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow Q₁.card j
    exact mul_le_mul_of_nonneg_right hch (by positivity)
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  calc
    (((Finset.Ioo 0 X).filter
        (fun m => ∀ q ∈ Q₁, ¬ (q ∣ (H - a * m) ∨ (q ∈ P₂ ∧ q ∣ m)))).card : ℝ)
        ≤ (X : ℝ) * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) +
          2 * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) := by
            rw [h1]; exact (h2.trans_eq hswap).trans happrox
    _ ≤ (X : ℝ) * ((∏ q ∈ Q₁, (1 - f q)) + ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by
            linarith [mul_le_mul_of_nonneg_left hmain_split hX_nn, herr_sum]
    _ ≤ (X : ℝ) * (Real.exp (-Λ) + ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by
            linarith [mul_le_mul_of_nonneg_left hprod_le_exp hX_nn]
    _ = (X : ℝ) * Real.exp (-Λ) +
          (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by ring

private noncomputable def wExp (m : ℕ) : ℝ :=
  ∏ q ∈ m.primeFactors, Real.exp ((1 : ℝ) / (q : ℝ))

private lemma wExp_pos (m : ℕ) : 0 < wExp m :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma wExp_mul_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    wExp (a * b) ≤ wExp a * wExp b := by
  unfold wExp
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  have h1 : a.primeFactors ∪ b.primeFactors = a.primeFactors ∪ (b.primeFactors \ a.primeFactors) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [h1, Finset.prod_union disjoint_sdiff_self_right]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hsplit : b.primeFactors = (b.primeFactors \ a.primeFactors) ∪ (b.primeFactors ∩ a.primeFactors) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdisj : Disjoint (b.primeFactors \ a.primeFactors) (b.primeFactors ∩ a.primeFactors) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  conv_rhs => rw [hsplit, Finset.prod_union hdisj]
  refine le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_
  exact one_le_prod_real _ _ fun q _ => Real.one_le_exp (by positivity)

private lemma wExp_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    wExp (∏ i ∈ s, f i) ≤ ∏ i ∈ s, wExp (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [wExp]
  | @insert a t ha ih =>
    have hfa : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 1 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod1 : 1 ≤ ∏ i ∈ t, f i := Finset.one_le_prod hft
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (wExp_mul_le (f a) (∏ i ∈ t, f i) hfa hprod1).trans
      (mul_le_mul_of_nonneg_left (ih hft) (wExp_pos _).le)

private lemma sum_wExp_div_le_euler (H : ℕ) (hH : 1 ≤ H) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ m ∈ (Finset.Icc 1 H).filter (fun m => m.primeFactors ⊆ P), wExp m / (m : ℝ) ≤
      ∏ p ∈ P, (1 + Real.exp ((1 : ℝ) / (p : ℝ)) / ((p : ℝ) - 1)) := by
  induction P using Finset.induction_on with
  | empty =>
    have hset : (Finset.Icc 1 H).filter (fun m => m.primeFactors ⊆ ∅) = {1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hm1, _⟩, hemp⟩
        by_contra hmne
        have hp := Nat.minFac_prime hmne
        have hmem : m.minFac ∈ m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      · rintro rfl; exact ⟨⟨le_refl 1, hH⟩, by simp⟩
    rw [hset, Finset.sum_singleton, Finset.prod_empty]; simp [wExp]
  | @insert p s hp ih =>
    have hpP : p.Prime := hP p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    rw [Finset.prod_insert hp]
    set A := (Finset.Icc 1 H).filter (fun m => m.primeFactors ⊆ insert p s)
    set B := (Finset.Icc 1 H).filter (fun m => m.primeFactors ⊆ s)
    have hmaps : ∀ m ∈ A, (m.factorization p, m / p ^ (m.factorization p)) ∈
        Finset.range (H + 1) ×ˢ B := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hIcc, hsub⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨hm1, hmH⟩
      have hm0 : m ≠ 0 := by omega
      set e := m.factorization p
      have he_le : e ≤ H := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hpP.two_le e
        have h3 : p ^ e ≤ m := Nat.le_of_dvd hm1 (Nat.ordProj_dvd m p)
        omega
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      set m' := m / p ^ e
      have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm1 hpe_dvd) (pow_pos hpP.pos e)
      have hm'_le : m' ≤ H := (Nat.div_le_self m (p ^ e)).trans hmH
      have hnot_p_dvd : ¬ p ∣ m' := by
        intro hdiv
        have hpe1 : p ^ (e + 1) ∣ m := by
          obtain ⟨k, hk⟩ := hdiv
          refine ⟨k, ?_⟩
          calc m = p ^ e * m' := (Nat.mul_div_cancel' hpe_dvd).symm
            _ = p ^ e * (p * k) := by rw [hk]
            _ = p ^ (e + 1) * k := by rw [pow_succ]; ring
        have hle := (hpP.pow_dvd_iff_le_factorization hm0).mp hpe1
        omega
      have hm'_pf : m'.primeFactors ⊆ s := by
        intro q hq
        have hqP := Nat.prime_of_mem_primeFactors hq
        have hqdm' := Nat.dvd_of_mem_primeFactors hq
        have hqdm : q ∣ m := dvd_trans hqdm' (Nat.div_dvd_of_dvd hpe_dvd)
        have hq_in : q ∈ insert p s := hsub (Nat.mem_primeFactors.mpr ⟨hqP, hqdm, hm0⟩)
        rcases Finset.mem_insert.mp hq_in with rfl | hqs
        · exact absurd hqdm' hnot_p_dvd
        · exact hqs
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le⟩, hm'_pf⟩⟩
    have hinj : Set.InjOn (fun m => (m.factorization p, m / p ^ (m.factorization p))) (A : Set ℕ) := by
      intro m₁ hm1 m₂ hm2 heq
      have he : m₁.factorization p = m₂.factorization p := congrArg Prod.fst heq
      have hq : m₁ / p ^ (m₁.factorization p) = m₂ / p ^ (m₂.factorization p) := congrArg Prod.snd heq
      calc m₁ = p ^ (m₁.factorization p) * (m₁ / p ^ (m₁.factorization p)) :=
              (Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ p)).symm
        _ = p ^ (m₂.factorization p) * (m₂ / p ^ (m₂.factorization p)) := by rw [hq, he]
        _ = m₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ p)
    have hterm_eq : ∀ m ∈ A,
        wExp m / (m : ℝ) =
          ((if m.factorization p = 0 then (1 : ℝ) else Real.exp ((1 : ℝ) / (p : ℝ)) / (p : ℝ) ^ (m.factorization p))) *
            (wExp (m / p ^ (m.factorization p)) / ((m / p ^ (m.factorization p) : ℕ) : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hm0 : m ≠ 0 := by omega
      set e := m.factorization p
      set m' := m / p ^ e
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hmul_eq : p ^ e * m' = m := Nat.mul_div_cancel' hpe_dvd
      have hnot_p_dvd : ¬ p ∣ m' := by
        intro hdiv
        have hpe1 : p ^ (e + 1) ∣ m := by
          obtain ⟨k, hk⟩ := hdiv
          refine ⟨k, ?_⟩
          calc m = p ^ e * m' := hmul_eq.symm
            _ = p ^ e * (p * k) := by rw [hk]
            _ = p ^ (e + 1) * k := by rw [pow_succ]; ring
        have hle := (hpP.pow_dvd_iff_le_factorization hm0).mp hpe1
        omega
      have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hpP.ne_zero
      have hm'0 : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul_eq; exact hm0 hmul_eq.symm
      by_cases he0 : e = 0
      · simp [he0, m']
      · simp only [he0, ↓reduceIte]
        have hpf : m.primeFactors = insert p m'.primeFactors := by
          rw [← hmul_eq, Nat.primeFactors_mul hpe0 hm'0, Nat.primeFactors_pow p he0, hpP.primeFactors]
          simp
        have hp_not_m' : p ∉ m'.primeFactors := fun hmem => hnot_p_dvd (Nat.dvd_of_mem_primeFactors hmem)
        have hw : wExp m = Real.exp ((1 : ℝ) / (p : ℝ)) * wExp m' := by
          unfold wExp; rw [hpf, Finset.prod_insert hp_not_m']
        have hmcast : (m : ℝ) = (p : ℝ) ^ e * (m' : ℝ) := by
          rw [← hmul_eq, Nat.cast_mul, Nat.cast_pow]
        rw [hw, hmcast]; ring
    have hsum_le : ∑ m ∈ A, wExp m / (m : ℝ) ≤
        (∑ e ∈ Finset.range (H + 1),
          if e = 0 then (1 : ℝ) else Real.exp ((1 : ℝ) / (p : ℝ)) / (p : ℝ) ^ e) *
        (∑ m' ∈ B, wExp m' / (m' : ℝ)) := by
      have h1 : ∑ m ∈ A, wExp m / (m : ℝ) =
          ∑ x ∈ A.image (fun m => (m.factorization p, m / p ^ (m.factorization p))),
            (if x.1 = 0 then (1 : ℝ) else Real.exp ((1 : ℝ) / (p : ℝ)) / (p : ℝ) ^ x.1) *
              (wExp x.2 / (x.2 : ℝ)) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl hterm_eq
      rw [h1, Finset.sum_mul]
      have hprod_sum : (∑ e ∈ Finset.range (H + 1),
          (if e = 0 then (1 : ℝ) else Real.exp ((1 : ℝ) / (p : ℝ)) / (p : ℝ) ^ e) *
            ∑ m' ∈ B, wExp m' / (m' : ℝ)) =
          ∑ x ∈ Finset.range (H + 1) ×ˢ B,
            (if x.1 = 0 then (1 : ℝ) else Real.exp ((1 : ℝ) / (p : ℝ)) / (p : ℝ) ^ x.1) *
              (wExp x.2 / (x.2 : ℝ)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun e _ => Finset.mul_sum _ _ _
      rw [hprod_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => ?_)
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        exact hmaps m hm
      · refine mul_nonneg ?_ (div_nonneg (wExp_pos _).le (Nat.cast_nonneg _))
        split_ifs <;> positivity
    have hgeom : (∑ e ∈ Finset.range (H + 1),
        if e = 0 then (1 : ℝ) else Real.exp ((1 : ℝ) / (p : ℝ)) / (p : ℝ) ^ e) ≤
        1 + Real.exp ((1 : ℝ) / (p : ℝ)) / ((p : ℝ) - 1) := by
      have hsplit : Finset.range (H + 1) = insert 0 ((Finset.range H).image (· + 1)) := by
        ext e; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro he
          cases e with
          | zero => left; rfl
          | succ k => right; exact ⟨k, by omega, rfl⟩
        · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [↓reduceIte]
      have himg : (∑ e ∈ (Finset.range H).image (· + 1),
          if e = 0 then (1 : ℝ) else Real.exp ((1 : ℝ) / (p : ℝ)) / (p : ℝ) ^ e) =
          Real.exp ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p : ℝ)) *
            ∑ k ∈ Finset.range H, ((1 : ℝ) / (p : ℝ)) ^ k := by
        rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ', one_div_pow]
        ring
      rw [himg]
      have hgp : ∑ k ∈ Finset.range H, ((1 : ℝ) / (p : ℝ)) ^ k ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) := by
        have hr : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        rw [geom_sum_eq hr.ne]
        have heq : (((1 : ℝ) / (p : ℝ)) ^ H - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
            (1 - ((1 : ℝ) / (p : ℝ)) ^ H) / (1 - (1 : ℝ) / (p : ℝ)) := by
          rw [← neg_div_neg_eq]; ring
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have hnn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ H := by positivity
        linarith
      have hsimp : Real.exp ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p : ℝ)) * (1 / (1 - (1 : ℝ) / (p : ℝ))) =
          Real.exp ((1 : ℝ) / (p : ℝ)) / ((p : ℝ) - 1) := by
        field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
      have hle := mul_le_mul_of_nonneg_left hgp (by positivity : 0 ≤ Real.exp ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p : ℝ)))
      linarith
    have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact hsum_le.trans (mul_le_mul hgeom (ih hsP)
      (Finset.sum_nonneg fun _ _ => div_nonneg (wExp_pos _).le (Nat.cast_nonneg _)) (by positivity))

private lemma sum_avoid_wExp_div_le (H : ℕ) (hH : 1 ≤ H) (P_S : Finset ℕ) :
    ∑ m ∈ (Finset.Icc 1 H).filter (fun m => ∀ q ∈ P_S, ¬ q ∣ m), wExp m / (m : ℝ) ≤
      3 * Real.exp 3 *
        Real.exp (∑ p ∈ ((Finset.Icc 1 H).filter Nat.Prime) \ P_S, (1 : ℝ) / (p : ℝ)) := by
  set P := ((Finset.Icc 1 H).filter Nat.Prime) \ P_S
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hsub : (Finset.Icc 1 H).filter (fun m => ∀ q ∈ P_S, ¬ q ∣ m) ⊆
      (Finset.Icc 1 H).filter (fun m => m.primeFactors ⊆ P) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hIcc, havoid⟩
    refine Finset.mem_filter.mpr ⟨hIcc, fun q hq => ?_⟩
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hmH : m ≤ H := (Finset.mem_Icc.mp hIcc).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos, (Nat.le_of_dvd hm1 hqm).trans hmH⟩, hqP⟩,
      fun hqPS => havoid q hqPS hqm⟩
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => div_nonneg (wExp_pos _).le (Nat.cast_nonneg _))).trans
    (sum_wExp_div_le_euler H hH P hP_prime)
  have h2 : ∏ p ∈ P, (1 + Real.exp ((1 : ℝ) / (p : ℝ)) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ P, ((if p = 2 then (3 : ℝ) else 1) *
        Real.exp ((1 : ℝ) / (p : ℝ) + if p = 2 then 0 else 3 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_prime p hp).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · have hpP := hP_prime p hp
      by_cases hp2 : p = 2
      · subst hp2
        simp only [↓reduceIte, add_zero]
        have hexp_half : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
          have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 4 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((1 : ℝ) / (2 : ℕ)) := Real.one_le_exp (by positivity)
        norm_num at hexp_half ⊢
        linarith
      · simp only [hp2, ↓reduceIte, one_mul]
        have hp3N : 3 ≤ p := by have := hpP.two_le; omega
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3N
        have hexp_inv : Real.exp ((1 : ℝ) / (p : ℝ)) ≤ 1 + 2 / (p : ℝ) := by
          have hneg : 1 - (1 : ℝ) / (p : ℝ) ≤ Real.exp (-((1 : ℝ) / (p : ℝ))) := by
            linarith [Real.add_one_le_exp (-((1 : ℝ) / (p : ℝ)))]
          have hpos1 : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
            linarith
          have h1 : Real.exp ((1 : ℝ) / (p : ℝ)) ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) := by
            rw [le_div_iff₀ hpos1, mul_comm]
            have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos ((1 : ℝ) / (p : ℝ))).le
            rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
          have h2 : 1 / (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 + 2 / (p : ℝ) := by
            rw [div_le_iff₀ hpos1]
            have hEq : (1 + 2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) = 1 + ((p : ℝ) - 2) / ((p : ℝ) ^ 2) := by
              field_simp [(show (p : ℝ) ≠ 0 by linarith)]; ring
            rw [hEq]
            have : (0 : ℝ) ≤ ((p : ℝ) - 2) / ((p : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
            linarith
          exact h1.trans h2
        have hfrac : Real.exp ((1 : ℝ) / (p : ℝ)) / ((p : ℝ) - 1) ≤
            (1 : ℝ) / (p : ℝ) + 3 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hid : (1 + 2 / (p : ℝ)) / ((p : ℝ) - 1) =
              (1 : ℝ) / (p : ℝ) + 3 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
          rw [← hid]
          exact div_le_div_of_nonneg_right hexp_inv (by linarith)
        have hadd := Real.add_one_le_exp ((1 : ℝ) / (p : ℝ) + 3 / ((p : ℝ) * ((p : ℝ) - 1)))
        linarith
  have hprod_split :
      (∏ p ∈ P, ((if p = 2 then (3 : ℝ) else 1) *
        Real.exp ((1 : ℝ) / (p : ℝ) + if p = 2 then 0 else 3 / ((p : ℝ) * ((p : ℝ) - 1))))) =
      (∏ p ∈ P, if p = 2 then (3 : ℝ) else 1) *
        Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) *
        Real.exp (∑ p ∈ P, if p = 2 then (0 : ℝ) else 3 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, Real.exp_add, mul_assoc]
  have h2fac : (∏ p ∈ P, if p = 2 then (3 : ℝ) else 1) ≤ 3 := by
    by_cases h2P : 2 ∈ P
    · rw [Finset.prod_eq_single 2]
      · simp
      · intro p _ hpne; simp [hpne]
      · intro hnot; exact absurd h2P hnot
    · rw [Finset.prod_eq_one (fun p hp => by have : p ≠ 2 := fun h => h2P (h ▸ hp); simp [this])]
      norm_num
  have htail3 : (∑ p ∈ P, if p = 2 then (0 : ℝ) else 3 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 3 := by
    have hsub3 : P.filter (fun p => p ≠ 2) ⊆ Finset.Icc 3 H := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpne⟩
      have hpIcc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpP).1).1
      have hpPrime := hP_prime p hpP
      exact Finset.mem_Icc.mpr ⟨by have := hpPrime.two_le; omega, (Finset.mem_Icc.mp hpIcc).2⟩
    have hrew : (∑ p ∈ P, if p = 2 then (0 : ℝ) else 3 / ((p : ℝ) * ((p : ℝ) - 1))) =
        ∑ p ∈ P.filter (fun p => p ≠ 2), 3 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by by_cases h : p = 2 <;> simp [h]
    rw [hrew]
    have hstep1 : ∑ p ∈ P.filter (fun p => p ≠ 2), 3 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ m ∈ Finset.Icc 3 H, 3 * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
      calc
        ∑ p ∈ P.filter (fun p => p ≠ 2), 3 / ((p : ℝ) * ((p : ℝ) - 1))
            ≤ ∑ m ∈ Finset.Icc 3 H, 3 / ((m : ℝ) * ((m : ℝ) - 1)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun m hm _ => ?_
              have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
              have hsub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
              positivity
        _ = ∑ m ∈ Finset.Icc 3 H, 3 * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hm3N : 3 ≤ m := (Finset.mem_Icc.mp hm).1
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
              have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
              rw [hcast]; field_simp [hm_pos.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]; ring
    have hteles3 : ∀ N : ℕ, (∑ m ∈ Finset.Icc 3 N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 := by
      intro N
      by_cases hN3 : N < 3
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
      · have hEq : ∀ M : ℕ, 2 ≤ M →
            (∑ m ∈ Finset.Icc 3 (M + 1), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) =
            1 / (2 : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base =>
            have h3 : Finset.Icc 3 3 = {3} := by decide
            rw [h3, Finset.sum_singleton]; norm_num
          | succ r hr ihr =>
            have hIr : Finset.Icc 3 (r + 2) = insert (r + 2) (Finset.Icc 3 (r + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIr, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihr]
            have : r + 2 - 1 = r + 1 := by omega
            rw [this]; ring
        have hNeq : N = (N - 1) + 1 := by omega
        rw [hNeq, hEq (N - 1) (by omega)]
        have : (0 : ℝ) ≤ 1 / (((N - 1) + 1 : ℕ) : ℝ) := by positivity
        linarith
    calc
      ∑ p ∈ P.filter (fun p => p ≠ 2), 3 / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ m ∈ Finset.Icc 3 H, 3 * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := hstep1
      _ = 3 * ∑ m ∈ Finset.Icc 3 H, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 3 * 1 := mul_le_mul_of_nonneg_left (hteles3 H) (by norm_num)
      _ = 3 := by ring
  calc
    ∑ m ∈ (Finset.Icc 1 H).filter (fun m => ∀ q ∈ P_S, ¬ q ∣ m), wExp m / (m : ℝ)
        ≤ ∏ p ∈ P, (1 + Real.exp ((1 : ℝ) / (p : ℝ)) / ((p : ℝ) - 1)) := h1
    _ ≤ (∏ p ∈ P, if p = 2 then (3 : ℝ) else 1) * Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) *
          Real.exp (∑ p ∈ P, if p = 2 then (0 : ℝ) else 3 / ((p : ℝ) * ((p : ℝ) - 1))) := h2.trans_eq hprod_split
    _ ≤ 3 * Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * Real.exp 3 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right h2fac (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr htail3) (Real.exp_pos _).le (by positivity)
    _ = 3 * Real.exp 3 * Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by ring

/-! ### Part 2C: Prime-Block Harmonic Bounds and All-Exceptional Theorem -/

private noncomputable def hitBlock (ε : ℝ) (H j n : ℕ) : Prop :=
  let L := Real.log (H : ℝ)
  ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
    Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
    p ∣ n

private noncomputable def typBlock (ε : ℝ) (K H n : ℕ) : Prop :=
  let B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  3 * K ≤ ((Finset.range B).filter (fun j => hitBlock ε H j n)).card

private noncomputable def prPj (ε : ℝ) (H j : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8))⌋₊
    ⌊Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)))⌋₊).filter
    (fun q => Nat.Prime q ∧ ¬ q ∣ H)

private noncomputable def prPS (ε : ℝ) (H B : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((Finset.range B) \ S).biUnion (prPj ε H)

private structure ExcThresholds (k K : ℕ) (ε ε' : ℝ) (H : ℕ) : Prop where
  hH4 : 4 ≤ H
  hL100 : 100 ≤ Real.log (H : ℝ)
  hll40 : 40 ≤ Real.log (Real.log (H : ℝ))
  hu100 : 100 ≤ (Real.log (H : ℝ)) ^ (ε' / 8)
  hB_ge : 3 * K + 1 ≤ ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  hPS_le_zp : 2 * (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ *
      (Real.log (H : ℝ)) ^ (ε' / 8) ≤ Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ)))
  hzp_arg : 100 ≤ Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ)))
  hzp_le_H14 : Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ)))) ≤ (H : ℝ) ^ ((1 : ℝ) / 4)
  hH_half_le : (H : ℝ) ^ ((1 : ℝ) / 2) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ)
  hMmax_ge1 : (1 : ℝ) ≤ (H : ℝ) ^ (1 - 1 / (2 * (k : ℝ)))
  hL_k10_le : (Real.log (H : ℝ)) ^ (k + 10) ≤ (H : ℝ) ^ ((1 : ℝ) / 2)
  hbrun_tail : 3 * ((3 : ℝ) / 5) ^ (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊) ≤ 3 / (Real.log (H : ℝ)) ^ (10 : ℕ)
  hbrun_rem : 2 * ((2 * (⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) + 1) *
      (2 * Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))))) ^
        (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊)) ≤ (H : ℝ) ^ (1 / (4 * (k : ℝ)))
  hrem_small : (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * (Real.log (H : ℝ) + 1) ^ k ≤
      (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ)
  hexc : (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε' / 8)) *
      Real.exp (-((Real.log (H : ℝ)) ^ (ε' / 8))) ≤ 1
  hsub_cnt : ((3 * K : ℝ) *
      (((⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K))) ≤
      (Real.log (H : ℝ)) ^ (ε' / 8)
  hlogL_le : Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ (ε / 2)

private lemma eventually_exc_thresholds_tail (k K : ℕ) (hk : 1 ≤ k) (_hK : 1 ≤ K)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ε' := ε / (2 * (k : ℝ) + 4)
    ∀ᶠ H : ℕ in Filter.atTop,
      2 * ((2 * (⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) + 1) *
        (2 * Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))))) ^
          (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊)) ≤ (H : ℝ) ^ (1 / (4 * (k : ℝ))) ∧
      (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε' / 8)) *
        Real.exp (-((Real.log (H : ℝ)) ^ (ε' / 8))) ≤ 1 ∧
      ((3 * K : ℝ) *
        (((⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K))) ≤
        (Real.log (H : ℝ)) ^ (ε' / 8) ∧
      Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ (ε / 2) := by
  intro ε'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hε'0 : 0 < ε' := by dsimp only [ε']; positivity
  have hε'1 : ε' < 1 := by dsimp only [ε']; rw [div_lt_one (by positivity)]; linarith
  have hlog : Filter.Tendsto (fun H : ℕ => Real.log (H : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun H : ℕ => Real.log (Real.log (H : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ H : ℕ in Filter.atTop, 4 ≤ H := Filter.eventually_ge_atTop 4
  have h2 : ∀ᶠ H : ℕ in Filter.atTop, (100 : ℝ) ≤ Real.log (H : ℝ) :=
    hlog.eventually (Filter.eventually_ge_atTop 100)
  have h3 : ∀ᶠ H : ℕ in Filter.atTop, (40 : ℝ) ≤ Real.log (Real.log (H : ℝ)) :=
    hloglog.eventually (Filter.eventually_ge_atTop 40)
  have h4 : ∀ᶠ H : ℕ in Filter.atTop, (100 : ℝ) ≤ (Real.log (H : ℝ)) ^ (ε' / 8) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε' / 8)).comp hlog).eventually (Filter.eventually_ge_atTop 100)
  have hlog_div_rpow : ∀ α : ℝ, 0 < α →
      ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ α := by
    intro α hα
    have ht := isLittleO_log_rpow_atTop hα
    filter_upwards [(ht.bound (show (0 : ℝ) < 1 by norm_num)), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (Real.rpow_nonneg (by linarith) α)] at hx
    exact hx
  have h10 : ∀ᶠ H : ℕ in Filter.atTop,
      2 * ((2 * (⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) + 1) *
        (2 * Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))))) ^
          (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊)) ≤ (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by
    have hLbig : ∀ᶠ H : ℕ in Filter.atTop, 10000 * (k : ℝ) ≤ Real.log (H : ℝ) :=
      hlog.eventually (Filter.eventually_ge_atTop _)
    have hll_big : ∀ᶠ H : ℕ in Filter.atTop,
        (20 * Real.log (Real.log (H : ℝ)) + 3) * (1 + Real.log 2) + Real.log (42 * Real.log (Real.log (H : ℝ)) + 10) ≤
          Real.log (H : ℝ) / (100 * (k : ℝ)) := by
      have hll_le : ∀ᶠ H : ℕ in Filter.atTop, Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) :=
        hlog.eventually (hlog_div_rpow (1 / 2) (by norm_num))
      have hroot : ∀ᶠ H : ℕ in Filter.atTop, 10000 * (k : ℝ) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog).eventually (Filter.eventually_ge_atTop _)
      filter_upwards [h2, h3, hll_le, hroot] with H hL hll hll2 hr
      have hLpos : 0 < Real.log (H : ℝ) := by linarith
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have hlog_lin : Real.log (42 * Real.log (Real.log (H : ℝ)) + 10) ≤ 42 * Real.log (Real.log (H : ℝ)) + 10 := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 42 * Real.log (Real.log (H : ℝ)) + 10)]
      have h1 : (20 * Real.log (Real.log (H : ℝ)) + 3) * (1 + Real.log 2) +
          Real.log (42 * Real.log (Real.log (H : ℝ)) + 10) ≤ 100 * Real.log (Real.log (H : ℝ)) := by
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      have h2 : 100 * Real.log (Real.log (H : ℝ)) * (100 * (k : ℝ)) ≤
          (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
        have : 100 * Real.log (Real.log (H : ℝ)) * (100 * (k : ℝ)) =
            (10000 * (k : ℝ)) * Real.log (Real.log (H : ℝ)) := by ring
        rw [this]; exact mul_le_mul hr hll2 (by linarith) (by positivity)
      have h3' : (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) = Real.log (H : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have h1m := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 100 * (k : ℝ))
      linarith
    filter_upwards [h1, h2, h3, hLbig, hll_big] with H hH4 hL hll hLk hsmall
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    set L := Real.log (H : ℝ)
    set r := ⌈10 * Real.log L⌉₊
    have hr_le : (r : ℝ) ≤ 10 * Real.log L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2r_le : (2 * (r : ℝ)) ≤ 20 * Real.log L + 2 := by linarith
    have hfac_le : 2 * (2 * (r : ℝ) + 1) ≤ 42 * Real.log L + 10 := by linarith
    have hLHS_pos : 0 < 2 * ((2 * (r : ℝ) + 1) *
        (2 * Real.exp (L / (100 * (k : ℝ) * Real.log L))) ^ (2 * r)) := by positivity
    rw [← Real.exp_log hLHS_pos, Real.rpow_def_of_pos hHpos]
    apply Real.exp_le_exp.mpr
    have hlog_lhs : Real.log (2 * ((2 * (r : ℝ) + 1) *
        (2 * Real.exp (L / (100 * (k : ℝ) * Real.log L))) ^ (2 * r))) ≤
        Real.log (42 * Real.log L + 10) +
        (2 * (r : ℝ)) * (Real.log 2 + L / (100 * (k : ℝ) * Real.log L)) := by
      have hrew : 2 * ((2 * (r : ℝ) + 1) * (2 * Real.exp (L / (100 * (k : ℝ) * Real.log L))) ^ (2 * r)) =
          (2 * (2 * (r : ℝ) + 1)) * (2 * Real.exp (L / (100 * (k : ℝ) * Real.log L))) ^ (2 * r) := by ring
      rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have h1 : Real.log (2 * (2 * (r : ℝ) + 1)) ≤ Real.log (42 * Real.log L + 10) :=
        Real.log_le_log (by positivity) hfac_le
      push_cast; linarith
    have hprod_le : (2 * (r : ℝ)) * (Real.log 2 + L / (100 * (k : ℝ) * Real.log L)) ≤
        (20 * Real.log L + 3) * (1 + Real.log 2) + 21 * L / (100 * (k : ℝ)) := by
      have h1 : (2 * (r : ℝ)) * (L / (100 * (k : ℝ) * Real.log L)) ≤
          (20 * Real.log L + 2) * (L / (100 * (k : ℝ) * Real.log L)) :=
        mul_le_mul_of_nonneg_right h2r_le (by positivity)
      have h2 : (20 * Real.log L + 2) * (L / (100 * (k : ℝ) * Real.log L)) ≤
          21 * L / (100 * (k : ℝ)) := by
        have h21 : 20 * Real.log L + 2 ≤ 21 * Real.log L := by linarith
        calc (20 * Real.log L + 2) * (L / (100 * (k : ℝ) * Real.log L))
            ≤ (21 * Real.log L) * (L / (100 * (k : ℝ) * Real.log L)) :=
              mul_le_mul_of_nonneg_right h21 (by positivity)
          _ = 21 * L / (100 * (k : ℝ)) := by field_simp [(show Real.log L ≠ 0 by linarith), hk_pos.ne']
      have h3' : (2 * (r : ℝ)) * Real.log 2 ≤ (20 * Real.log L + 3) * (1 + Real.log 2) := by
        have : 0 ≤ Real.log 2 := hlog2_pos.le
        nlinarith
      linarith
    have htot : Real.log (42 * Real.log L + 10) +
        (2 * (r : ℝ)) * (Real.log 2 + L / (100 * (k : ℝ) * Real.log L)) ≤ L * (1 / (4 * (k : ℝ))) := by
      have hsum : 21 * L / (100 * (k : ℝ)) + L / (100 * (k : ℝ)) = 22 * L / (100 * (k : ℝ)) := by ring
      have h22 : 22 * L / (100 * (k : ℝ)) ≤ L * (1 / (4 * (k : ℝ))) := by
        rw [show L * (1 / (4 * (k : ℝ))) = 25 * L / (100 * (k : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact hlog_lhs.trans htot
  have h11 : ∀ᶠ H : ℕ in Filter.atTop,
      (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε' / 8)) *
        Real.exp (-((Real.log (H : ℝ)) ^ (ε' / 8))) ≤ 1 := by
    have hexp_dom : ∀ᶠ x : ℝ in Filter.atTop, x ^ (1 : ℝ) ≤ Real.exp (x ^ (ε' / 8)) := by
      have hsub := Filter.Tendsto.comp (Real.tendsto_exp_div_pow_atTop (Nat.ceil (8 / ε') + 1))
        (tendsto_rpow_atTop (by positivity : 0 < ε' / 8))
      filter_upwards [hsub.eventually (Filter.eventually_ge_atTop 1), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hdiv : (x ^ (ε' / 8)) ^ (Nat.ceil (8 / ε') + 1) ≤ Real.exp (x ^ (ε' / 8)) := by
        have hpos : 0 < (x ^ (ε' / 8)) ^ (Nat.ceil (8 / ε') + 1) := by positivity
        dsimp only [Function.comp_apply] at hx
        rwa [one_le_div hpos] at hx
      have h1 : x ^ (1 : ℝ) ≤ (x ^ (ε' / 8)) ^ (Nat.ceil (8 / ε') + 1) := by
        rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul (by linarith)]
        refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
        have hceil : 8 / ε' ≤ (Nat.ceil (8 / ε') : ℝ) := Nat.le_ceil _
        have hmul : 1 ≤ ε' / 8 * (Nat.ceil (8 / ε') : ℝ) := by
          have := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ ε' / 8)
          rwa [show ε' / 8 * (8 / ε') = 1 by field_simp [hε'0.ne']] at this
        push_cast; nlinarith
      exact h1.trans hdiv
    filter_upwards [h2, h4, hlog.eventually hexp_dom] with H hL hu hdom
    have hLpos : 0 < Real.log (H : ℝ) := by linarith
    rw [Real.rpow_one] at hdom
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have hdiv_le : Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε' / 8) ≤ Real.log (H : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact hdiv_le.trans hdom
  have h12 : ∀ᶠ H : ℕ in Filter.atTop,
      ((3 * K : ℝ) *
        (((⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K))) ≤
        (Real.log (H : ℝ)) ^ (ε' / 8) := by
    have hpow := hlog.eventually (hlog_div_rpow (ε' / (16 * (3 * (K : ℝ) + 1))) (by positivity))
    have hconst : ∀ᶠ H : ℕ in Filter.atTop,
        (3 * (K : ℝ)) * (3 : ℝ) ^ (3 * K) ≤ (Real.log (H : ℝ)) ^ (ε' / 16) :=
      ((tendsto_rpow_atTop (by positivity : 0 < ε' / 16)).comp hlog).eventually (Filter.eventually_ge_atTop _)
    filter_upwards [h2, h3, hpow, hconst] with H hL hll hlr hc
    set L := Real.log (H : ℝ)
    have hLpos : 0 < L := by linarith
    have hB_le : (⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) + 1 ≤ 3 * Real.log L := by
      have hf : (⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) ≤
          (1 / 2 - ε' / 4) * Real.log L / Real.log 2 :=
        Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (by linarith)) hlog2_pos.le)
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have hdiv : (1 / 2 - ε' / 4) * Real.log L / Real.log 2 ≤ Real.log L := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      linarith
    have hpow1 : ((⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K) ≤
        (3 : ℝ) ^ (3 * K) * (Real.log L) ^ (3 * K) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hB_le (3 * K)
    have hpow2 : (Real.log L) ^ (3 * K) ≤ L ^ (ε' / 16) := by
      calc (Real.log L) ^ (3 * K)
          ≤ (L ^ (ε' / (16 * (3 * (K : ℝ) + 1)))) ^ (3 * K) := pow_le_pow_left₀ (by linarith) hlr (3 * K)
        _ = L ^ (ε' / (16 * (3 * (K : ℝ) + 1)) * ((3 * K : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLpos.le]
        _ ≤ L ^ (ε' / 16) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              have hnum : ((3 * K : ℕ) : ℝ) ≤ 3 * (K : ℝ) + 1 := by push_cast; linarith
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
    calc (3 * (K : ℝ)) * ((⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * K)
        ≤ (3 * (K : ℝ)) * ((3 : ℝ) ^ (3 * K) * (Real.log L) ^ (3 * K)) :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = ((3 * (K : ℝ)) * (3 : ℝ) ^ (3 * K)) * (Real.log L) ^ (3 * K) := by ring
      _ ≤ L ^ (ε' / 16) * L ^ (ε' / 16) := mul_le_mul hc hpow2 (by positivity) (by positivity)
      _ = L ^ (ε' / 8) := by rw [← Real.rpow_add hLpos]; congr 1; ring
  have h13 : ∀ᶠ H : ℕ in Filter.atTop, Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ (ε / 2) :=
    hlog.eventually (hlog_div_rpow (ε / 2) (by positivity))
  exact h10.and (h11.and (h12.and h13))

private lemma eventually_exc_thresholds (k K : ℕ) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ε' := ε / (2 * (k : ℝ) + 4)
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, ExcThresholds k K ε ε' H := by
  intro ε'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hε'0 : 0 < ε' := by dsimp only [ε']; positivity
  have hε'1 : ε' < 1 := by
    dsimp only [ε']; rw [div_lt_one (by positivity)]; linarith
  have hlog : Filter.Tendsto (fun H : ℕ => Real.log (H : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun H : ℕ => Real.log (Real.log (H : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ H : ℕ in Filter.atTop, 4 ≤ H := Filter.eventually_ge_atTop 4
  have h2 : ∀ᶠ H : ℕ in Filter.atTop, (100 : ℝ) ≤ Real.log (H : ℝ) :=
    hlog.eventually (Filter.eventually_ge_atTop 100)
  have h3 : ∀ᶠ H : ℕ in Filter.atTop, (40 : ℝ) ≤ Real.log (Real.log (H : ℝ)) :=
    hloglog.eventually (Filter.eventually_ge_atTop 40)
  have h4 : ∀ᶠ H : ℕ in Filter.atTop, (100 : ℝ) ≤ (Real.log (H : ℝ)) ^ (ε' / 8) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε' / 8)).comp hlog).eventually (Filter.eventually_ge_atTop 100)
  have h5 : ∀ᶠ H : ℕ in Filter.atTop,
      3 * K + 1 ≤ ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ := by
    have hc : 0 < (1 / 2 - ε' / 4) / Real.log 2 := div_pos (by linarith) hlog2_pos
    have ht := Filter.Tendsto.const_mul_atTop hc hloglog
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop ((3 * K + 1 : ℕ) : ℝ))] with H hH
    refine Nat.le_floor ?_
    have heq : (1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2 =
        ((1 / 2 - ε' / 4) / Real.log 2) * Real.log (Real.log (H : ℝ)) := by ring
    linarith
  have hlog_div_rpow : ∀ α : ℝ, 0 < α →
      ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ α := by
    intro α hα
    have ht := isLittleO_log_rpow_atTop hα
    filter_upwards [(ht.bound (show (0 : ℝ) < 1 by norm_num)), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (Real.rpow_nonneg (by linarith) α)] at hx
    exact hx
  have h6 : ∀ᶠ H : ℕ in Filter.atTop,
      2 * (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ *
        (Real.log (H : ℝ)) ^ (ε' / 8) ≤ Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))) ∧
      100 ≤ Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ))) := by
    have hpow : ∀ᶠ H : ℕ in Filter.atTop, 10000 * (k : ℝ) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog).eventually (Filter.eventually_ge_atTop _)
    have hll_le : ∀ᶠ H : ℕ in Filter.atTop, Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) :=
      hlog.eventually (hlog_div_rpow (1 / 4) (by norm_num))
    filter_upwards [h2, h3, hpow, hll_le] with H hL hll hpk hll4
    set L := Real.log (H : ℝ)
    have hLpos : 0 < L := by linarith
    have hB_le : (⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ) ≤
        (1 / 2 - ε' / 4) * Real.log L / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (by linarith)) hlog2_pos.le)
    have h2B : (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ ≤ L ^ (1 / 2 - ε' / 4) := by
      calc (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
          = (2 : ℝ) ^ ((⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ : ℝ)) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ ((1 / 2 - ε' / 4) * Real.log L / Real.log 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hB_le
        _ = Real.exp (((1 / 2 - ε' / 4) * Real.log L / Real.log 2) * Real.log 2) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        _ = Real.exp ((1 / 2 - ε' / 4) * Real.log L) := by congr 1; field_simp [hlog2_pos.ne']
        _ = L ^ (1 / 2 - ε' / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
    have hden_pos : 0 < 100 * (k : ℝ) * Real.log L := by positivity
    constructor
    · rw [le_div_iff₀ hden_pos]
      have h1 : 2 * (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ * L ^ (ε' / 8) *
          (100 * (k : ℝ) * Real.log L) ≤
          (200 * (k : ℝ)) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) := by
        have hstep1 := mul_le_mul_of_nonneg_right h2B (Real.rpow_nonneg hLpos.le (ε' / 8))
        have hstep2 := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 2)
        have hstep3 := mul_le_mul hstep2
          (mul_le_mul_of_nonneg_left hll4 (show (0 : ℝ) ≤ 100 * (k : ℝ) by positivity))
          (by positivity) (by positivity)
        have hrew1 : 2 * (2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ * L ^ (ε' / 8) *
            (100 * (k : ℝ) * Real.log L) =
            2 * ((2 : ℝ) ^ ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊ * L ^ (ε' / 8)) *
              (100 * (k : ℝ) * Real.log L) := by ring
        have hrew2 : 2 * (L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8)) * (100 * (k : ℝ) * L ^ ((1 : ℝ) / 4)) =
            (200 * (k : ℝ)) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) := by ring
        linarith
      have h2' : (200 * (k : ℝ)) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) ≤
          L ^ ((1 : ℝ) / 4) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) := by
        have : 200 * (k : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by linarith
        gcongr
      have h3' : L ^ ((1 : ℝ) / 4) * L ^ (1 / 2 - ε' / 4) * L ^ (ε' / 8) * L ^ ((1 : ℝ) / 4) =
          L ^ (1 - ε' / 8) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have h4' : L ^ (1 - ε' / 8) ≤ L := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 1 - ε' / 8 ≤ 1)
      linarith
    · rw [le_div_iff₀ hden_pos]
      have h1 : 100 * (100 * (k : ℝ) * Real.log L) ≤ L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
        have : 100 * (100 * (k : ℝ) * Real.log L) = (10000 * (k : ℝ)) * Real.log L := by ring
        rw [this]; exact mul_le_mul hpk hll4 (by linarith) (by positivity)
      have h2' : L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have h3' : L ^ ((1 : ℝ) / 2) ≤ L := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 : ℝ) / 2 ≤ 1)
      linarith
  have h7 : ∀ᶠ H : ℕ in Filter.atTop,
      Real.exp (Real.log (H : ℝ) / (100 * (k : ℝ) * Real.log (Real.log (H : ℝ)))) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    filter_upwards [h1, h2, h3] with H hH4 hL hll
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    rw [Real.rpow_def_of_pos hHpos]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    have : 4 ≤ 100 * (k : ℝ) * Real.log (Real.log (H : ℝ)) := by nlinarith
    nlinarith
  have h8 : ∀ᶠ H : ℕ in Filter.atTop,
      (H : ℝ) ^ ((1 : ℝ) / 2) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ) ∧
      (Real.log (H : ℝ)) ^ (k + 10) ≤ (H : ℝ) ^ ((1 : ℝ) / 2) ∧
      (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * (Real.log (H : ℝ) + 1) ^ k ≤
        (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ) := by
    have hδ : 0 < (1 : ℝ) / (8 * ((k : ℝ) + 10) ^ 2) := by positivity
    have hlr := hlog_div_rpow (1 / (8 * ((k : ℝ) + 10) ^ 2)) hδ
    have hlrN : ∀ᶠ H : ℕ in Filter.atTop, Real.log (H : ℝ) ≤ (H : ℝ) ^ (1 / (8 * ((k : ℝ) + 10) ^ 2)) :=
      tendsto_natCast_atTop_atTop.eventually hlr
    have hHbig : ∀ᶠ H : ℕ in Filter.atTop, (2 : ℝ) ^ k ≤ (H : ℝ) ^ (1 / (8 * (k : ℝ))) :=
      ((tendsto_rpow_atTop (by positivity : 0 < 1 / (8 * (k : ℝ)))).comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop _)
    filter_upwards [h1, h2, hlrN, hHbig] with H hH4 hL hlrH h2k
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have hpow_le : ∀ m : ℕ, m ≤ k + 10 → (Real.log (H : ℝ)) ^ m ≤ (H : ℝ) ^ (1 / (8 * (k : ℝ))) := by
      intro m hm
      have h1 : (Real.log (H : ℝ)) ^ m ≤ ((H : ℝ) ^ (1 / (8 * ((k : ℝ) + 10) ^ 2))) ^ m :=
        pow_le_pow_left₀ (by linarith) hlrH m
      rw [← Real.rpow_natCast ((H : ℝ) ^ _), ← Real.rpow_mul hHpos.le] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le hH1 ?_)
      have hmR : (m : ℝ) ≤ (k : ℝ) + 10 := by exact_mod_cast hm
      have hden1 : 0 < 8 * ((k : ℝ) + 10) ^ 2 := by positivity
      have hden2 : 0 < 8 * (k : ℝ) := by positivity
      rw [show 1 / (8 * ((k : ℝ) + 10) ^ 2) * (m : ℝ) = (m : ℝ) / (8 * ((k : ℝ) + 10) ^ 2) by ring,
        div_le_div_iff₀ hden1 hden2]
      nlinarith
    have hL10 := hpow_le 10 (by omega)
    have hLk10 := hpow_le (k + 10) (le_refl _)
    have hexp_18 : (1 : ℝ) / (8 * (k : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (H : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (H : ℝ)) ^ (10 : ℕ)
          ≤ (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (hL10.trans (Real.rpow_le_rpow_of_exponent_le hH1 hexp_18)) (by positivity)
        _ = (H : ℝ) := by rw [← Real.rpow_add hHpos]; norm_num
    · exact hLk10.trans (Real.rpow_le_rpow_of_exponent_le hH1 hexp_18)
    · rw [le_div_iff₀ (by positivity)]
      have hL1 : (Real.log (H : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (Real.log (H : ℝ)) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) k
      have hprod : (Real.log (H : ℝ) + 1) ^ k * (Real.log (H : ℝ)) ^ (10 : ℕ) ≤
          (2 : ℝ) ^ k * (Real.log (H : ℝ)) ^ (k + 10) := by
        rw [pow_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hL1 (by positivity)
      calc (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * (Real.log (H : ℝ) + 1) ^ k * (Real.log (H : ℝ)) ^ (10 : ℕ)
          = (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * ((Real.log (H : ℝ) + 1) ^ k * (Real.log (H : ℝ)) ^ (10 : ℕ)) := by ring
        _ ≤ (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * ((2 : ℝ) ^ k * (Real.log (H : ℝ)) ^ (k + 10)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ (H : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * ((H : ℝ) ^ (1 / (8 * (k : ℝ))) * (H : ℝ) ^ (1 / (8 * (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h2k hLk10 (by positivity) (by positivity)) (by positivity)
        _ = (H : ℝ) := by
              rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
              have hsum : 1 - 1 / (4 * (k : ℝ)) + (1 / (8 * (k : ℝ)) + 1 / (8 * (k : ℝ))) = 1 := by
                field_simp [hk_pos.ne']; ring
              rw [hsum, Real.rpow_one]
  have h9 : ∀ᶠ H : ℕ in Filter.atTop,
      3 * ((3 : ℝ) / 5) ^ (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊) ≤ 3 / (Real.log (H : ℝ)) ^ (10 : ℕ) := by
    filter_upwards [h2, h3] with H hL hll
    have hLpos : 0 < Real.log (H : ℝ) := by linarith
    have h53 : (1 : ℝ) / 2 ≤ Real.log (5 / 3 : ℝ) := by
      have h1 : Real.log (3 / 5 : ℝ) ≤ (3 / 5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log (5 / 3 : ℝ) = -Real.log (3 / 5 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      have h3 : (5 / 3 : ℝ) * (5 / 3 : ℝ) ≥ Real.exp 1 := by linarith [Real.exp_one_lt_d9]
      have h4 := Real.log_le_log (Real.exp_pos 1) h3
      rw [Real.log_exp, Real.log_mul (by norm_num) (by norm_num)] at h4
      linarith
    have hr_ge : 10 * Real.log (Real.log (H : ℝ)) ≤ (⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hpow : ((3 : ℝ) / 5) ^ (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊) ≤
        1 / (Real.log (H : ℝ)) ^ (10 : ℕ) := by
      rw [show ((3 : ℝ) / 5) ^ (2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊) =
          Real.exp (-((2 * ⌈10 * Real.log (Real.log (H : ℝ))⌉₊ : ℕ) : ℝ) * Real.log (5 / 3 : ℝ)) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
        congr 1
        have hinv : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3 : ℝ) := by rw [← Real.log_inv]; norm_num
        rw [hinv]; ring]
      rw [show (1 : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ) = Real.exp (-(10 * Real.log (Real.log (H : ℝ)))) by
        rw [Real.exp_neg, ← one_div]
        congr 1
        rw [show (10 : ℝ) * Real.log (Real.log (H : ℝ)) = Real.log ((Real.log (H : ℝ)) ^ (10 : ℕ)) by
          rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hLpos 10)]]
      apply Real.exp_le_exp.mpr
      push_cast; nlinarith
    have hmul3 := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 3)
    have h3eq : 3 * ((1 : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ)) = 3 / (Real.log (H : ℝ)) ^ (10 : ℕ) := by ring
    linarith
  have htail_ev := eventually_exc_thresholds_tail k K hk hK ε hε0 hε1
  have hall := h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and (h9.and htail_ev))))))))
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 4 H₀, le_max_left _ _, fun H hH => ?_⟩
  rcases hH₀ H ((le_max_right 4 H₀).trans hH) with
    ⟨c1, c2, c3, c4, c5, ⟨c6a, c6b⟩, c7, ⟨c8a, c8b, c8c⟩, c9, ⟨c10, c11, c12, c13⟩⟩
  have hM1 : (1 : ℝ) ≤ (H : ℝ) ^ (1 - 1 / (2 * (k : ℝ))) := by
    refine Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) ?_
    have : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  exact ⟨c1, c2, c3, c4, c5, c6a, c6b, c7, c8a, hM1, c8b, c9, c10, c8c, c11, c12, c13⟩

private lemma prPS_harmonic_bounds_exc {k K H : ℕ} {ε ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (ht : ExcThresholds k K ε ε' H) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.range ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hS_card : S.card < 3 * K) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
    (1 / 2 - ε' / 4) * Real.log L - (3 * (K : ℝ) + 4) ≤ (∑ q ∈ prPS ε' H B S, (1 : ℝ) / (q : ℝ)) ∧
    (∑ q ∈ prPS ε' H B S, (1 : ℝ) / (q : ℝ)) ≤ (1 / 2 - ε' / 4) * Real.log L + 3 := by
  intro L B
  set u := L ^ (ε' / 8)
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hu100 : 100 ≤ u := ht.hu100
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hdisj : Set.PairwiseDisjoint ((((Finset.range B) \ S : Finset ℕ)) : Set ℕ) (prPj ε' H) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hqi).1 with ⟨hi1, hi2⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hqj).1 with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hlt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ i * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ j * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      dsimp only [u, L] at hle; omega
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ i := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hgt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ j * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ i * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      dsimp only [u, L] at hle; omega
  rw [prPS, Finset.sum_biUnion hdisj]
  let rawP : ℕ → Finset ℕ := fun j =>
    (Finset.Ioc ⌊Real.exp ((2 : ℝ) ^ j * u)⌋₊ ⌊Real.exp (2 * ((2 : ℝ) ^ j * u))⌋₊).filter Nat.Prime
  let excP : ℕ → Finset ℕ := fun j => (rawP j).filter (fun q => q ∣ H)
  have hraw_split : ∀ j, (∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ)) =
      (∑ q ∈ prPj ε' H j, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) := by
    intro j
    have h1 : prPj ε' H j = (rawP j).filter (fun q => ¬ q ∣ H) := by
      ext q; simp [prPj, rawP, u, L, and_assoc]
    rw [h1, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (rawP j) (fun q => q ∣ H) (fun q => (1 : ℝ) / (q : ℝ))).symm
  have hdisj_exc : Set.PairwiseDisjoint ((((Finset.range B) \ S : Finset ℕ)) : Set ℕ) excP := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqi).1).1 with ⟨hi1, hi2⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqj).1).1 with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hlt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ i * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ j * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      omega
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ i := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hgt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ j * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ i * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      omega
  have hexc_tot_le : (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) ≤ 1 := by
    rw [← Finset.sum_biUnion hdisj_exc]
    have hsub : ((Finset.range B) \ S).biUnion excP ⊆
        (Finset.Icc 1 H).filter (fun q => Nat.Prime q ∧ q ∣ H ∧ Real.exp u < (q : ℝ)) := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
      rcases Finset.mem_filter.mp hqj with ⟨hqraw, hqdvd⟩
      rcases Finset.mem_filter.mp hqraw with ⟨hqIoc, hqP⟩
      have hq_le_H : q ≤ H := Nat.le_of_dvd (by have := ht.hH4; omega) hqdvd
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hq_gt : Real.exp u < (q : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith))
          ((Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hqIoc).1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos, hq_le_H⟩, hqP, hqdvd, hq_gt⟩
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (excised_primes_sum_le H ht.hH4 u (by linarith))).trans ht.hexc
  have hexc_tot_nn : 0 ≤ (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  have hgeom : (∑ j ∈ Finset.range B, (55 : ℝ) / ((2 : ℝ) ^ j * u)) ≤ 2 := by
    have hsum_half : (∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
      have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ B := by positivity
      have heq : (((1 : ℝ) / 2) ^ B - 1) / ((1 : ℝ) / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ B := by ring
      linarith
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j := Finset.sum_nonneg (fun _ _ => by positivity)
    have hrew : (∑ j ∈ Finset.range B, (55 : ℝ) / ((2 : ℝ) ^ j * u)) =
        (55 / u) * ∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [one_div_pow]; ring
    rw [hrew]
    have h55u : 55 / u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hgeom_sub : (∑ j ∈ (Finset.range B) \ S, (55 : ℝ) / ((2 : ℝ) ^ j * u)) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)).trans hgeom
  have hraw_lo : (((Finset.range B) \ S).card : ℝ) * Real.log 2 - 2 ≤
      ∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ) := by
    have h1 : ∑ j ∈ (Finset.range B) \ S, (Real.log 2 - 55 / ((2 : ℝ) ^ j * u)) ≤
        ∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ) := by
      apply Finset.sum_le_sum; intro j _
      have hlam : 100 ≤ (2 : ℝ) ^ j * u := by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
      exact (interval_reciprocal_prime_bounds ((2 : ℝ) ^ j * u) hlam).1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1; linarith
  have hraw_up : (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ)) ≤
      (((Finset.range B) \ S).card : ℝ) * Real.log 2 + 2 := by
    have h1 : ∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ) ≤
        ∑ j ∈ (Finset.range B) \ S, (Real.log 2 + 55 / ((2 : ℝ) ^ j * u)) := by
      apply Finset.sum_le_sum; intro j _
      have hlam : 100 ≤ (2 : ℝ) ^ j * u := by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
      exact (interval_reciprocal_prime_bounds ((2 : ℝ) ^ j * u) hlam).2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1; linarith
  have hsum_eq : (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ)) =
      (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ prPj ε' H j, (1 : ℝ) / (q : ℝ)) +
      (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hraw_split j)
  have hcard_sdiff : ((Finset.range B) \ S).card = B - S.card := by
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_range]
  have hB_le : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε' / 4) * Real.log L := by
    have hf := Nat.floor_le (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ε' / 4)
      (by linarith [ht.hll40] : (0 : ℝ) ≤ Real.log L)) hlog2_pos.le)
    have h1 := mul_le_mul_of_nonneg_right hf hlog2_pos.le
    rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at h1
  have hB_ge : (1 / 2 - ε' / 4) * Real.log L - Real.log 2 ≤ (B : ℝ) * Real.log 2 := by
    have hf := Nat.sub_one_lt_floor ((1 / 2 - ε' / 4) * Real.log L / Real.log 2)
    have h1 := mul_le_mul_of_nonneg_right hf.le hlog2_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h1; linarith
  have hcard_lo : (B : ℝ) - 3 * (K : ℝ) ≤ (((Finset.range B) \ S).card : ℝ) := by
    rw [hcard_sdiff]
    have hBge : 3 * K + 1 ≤ B := ht.hB_ge
    have hB3k : S.card ≤ B := by omega
    rw [Nat.cast_sub hB3k]
    have hSk : (S.card : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast hS_card.le
    linarith
  have hcard_up : (((Finset.range B) \ S).card : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range B)
  constructor
  · have hmul : ((B : ℝ) - 3 * (K : ℝ)) * Real.log 2 ≤ (((Finset.range B) \ S).card : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcard_lo hlog2_pos.le
    have h3k_le : 3 * (K : ℝ) * Real.log 2 ≤ 3 * (K : ℝ) := by nlinarith
    linarith
  · have hmul : (((Finset.range B) \ S).card : ℝ) * Real.log 2 ≤ (B : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcard_up hlog2_pos.le
    linarith

private lemma sieveSet_exc_card_bound (k K H M : ℕ) (hk : 1 ≤ k)
    (ε ε' : ℝ) (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (ht : ExcThresholds k K ε ε' H) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.range ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hS_lt : S.card < 3 * K) (hM_pos : 1 ≤ M) (hM_le : M ≤ H)
    (hM_avoid : ∀ q ∈ prPS ε' H ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ S, ¬ q ∣ M) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
    let z_p := Real.exp (L / (100 * (k : ℝ) * Real.log L))
    let X := (H - 1) / M + 1
    let Q_M := (Finset.Icc 1 ⌊z_p⌋₊).filter (fun q => Nat.Prime q ∧ ¬ q ∣ M)
    (((Finset.Ioo 0 X).filter (fun m =>
        ∀ q ∈ Q_M, ¬ (q ∣ (H - M * m) ∨ (q ∈ prPS ε' H B S ∧ q ∣ m)))).card : ℝ) ≤
      (400 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 6) * (H : ℝ) *
        (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * (wExp M / (M : ℝ)) +
      (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by
  intro L B z_p X Q_M
  set P₂ := prPS ε' H B S
  set r := ⌈10 * Real.log L⌉₊
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hll_pos : 0 < Real.log L := by linarith [ht.hll40]
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := ht.hH4; omega : 0 < H)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hzp_ge4 : 4 ≤ ⌊z_p⌋₊ := by
    refine Nat.le_floor ?_
    have h1 := Real.add_one_le_exp (L / (100 * (k : ℝ) * Real.log L))
    dsimp only [z_p]
    linarith [ht.hzp_arg]
  have hlog_zp_ge : L / (200 * (k : ℝ) * Real.log L) ≤ Real.log ((⌊z_p⌋₊ : ℕ) : ℝ) := by
    have hzp_ge100 : 100 ≤ z_p := by
      have h1 := Real.add_one_le_exp (L / (100 * (k : ℝ) * Real.log L))
      dsimp only [z_p]; linarith [ht.hzp_arg]
    have hgt : z_p - 1 < (⌊z_p⌋₊ : ℝ) := Nat.sub_one_lt_floor z_p
    have hhalf : z_p / 2 ≤ (⌊z_p⌋₊ : ℝ) := by linarith
    have h1 : Real.log (z_p / 2) ≤ Real.log ((⌊z_p⌋₊ : ℕ) : ℝ) := Real.log_le_log (by positivity) hhalf
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have harg := ht.hzp_arg
    have hhalf_arg : L / (200 * (k : ℝ) * Real.log L) = (L / (100 * (k : ℝ) * Real.log L)) / 2 := by ring
    linarith
  have hX_lt : ∀ m ∈ Finset.Ioo 0 X, M * m < H := by
    intro m hm
    have hm_le : m ≤ (H - 1) / M := by have := (Finset.mem_Ioo.mp hm).2; omega
    have h1 : M * m ≤ M * ((H - 1) / M) := Nat.mul_le_mul_left M hm_le
    have h2 : M * ((H - 1) / M) ≤ H - 1 := Nat.mul_div_le (H - 1) M
    have := ht.hH4; omega
  have hX_le : (X : ℝ) ≤ 2 * (H : ℝ) / (M : ℝ) := by
    have hdiv : (((H - 1) / M : ℕ) : ℝ) ≤ (H : ℝ) / (M : ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) hM_posR.le)
    have h1le : (1 : ℝ) ≤ (H : ℝ) / (M : ℝ) := by
      rw [one_le_div hM_posR]; exact_mod_cast hM_le
    have h2eq : (H : ℝ) / (M : ℝ) + (H : ℝ) / (M : ℝ) = 2 * (H : ℝ) / (M : ℝ) := by ring
    dsimp only [X]; push_cast; linarith
  have hP₂_sub : P₂ ⊆ Q_M := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
    have hjB : j < B := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
    rcases Finset.mem_filter.mp hqj with ⟨hIoc, hqP, _⟩
    have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hjB.le
    have hhi : q ≤ ⌊z_p⌋₊ := (Finset.mem_Ioc.mp hIoc).2.trans
      (Nat.floor_mono (Real.exp_le_exp.mpr (by
        have h1 := ht.hPS_le_zp
        have hu_nn : 0 ≤ L ^ (ε' / 8) := by positivity
        nlinarith)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos, hhi⟩, hqP, hM_avoid q hq⟩
  have hQ_cond : ∀ q ∈ Q_M, Nat.Prime q ∧ ¬ q ∣ M ∧ (q ∈ P₂ → ¬ q ∣ H) := by
    intro q hq
    refine ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2, fun hqP2 => ?_⟩
    rcases Finset.mem_biUnion.mp hqP2 with ⟨_, _, hqj⟩
    exact (Finset.mem_filter.mp hqj).2.2
  have hbrun := brun_pure_sieve_affine_symm X H M r hX_lt Q_M P₂ hQ_cond
  dsimp only at hbrun
  set ν : ℕ → ℝ := fun q => if q ∈ P₂ then 2 else 1
  set Λ : ℝ := ∑ q ∈ Q_M, ν q / (q : ℝ)
  have hΛ_eq : Λ = (∑ q ∈ Q_M, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ P₂, (1 : ℝ) / (q : ℝ)) := by
    have hrew : ∀ q ∈ Q_M, ν q / (q : ℝ) = (1 : ℝ) / (q : ℝ) + (if q ∈ P₂ then (1 : ℝ) / (q : ℝ) else 0) := by
      intro q _; dsimp only [ν]; split_ifs <;> ring
    rw [show Λ = ∑ q ∈ Q_M, ν q / (q : ℝ) from rfl, Finset.sum_congr rfl hrew,
      Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hP₂_sub]
  have hQM_lo : Real.log (L / (200 * (k : ℝ) * Real.log L)) - 30 -
      (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ ∑ q ∈ Q_M, (1 : ℝ) / (q : ℝ) := by
    set AllZp := (Finset.Icc 1 ⌊z_p⌋₊).filter Nat.Prime
    have hsplit_q : ∑ q ∈ AllZp, (1 : ℝ) / (q : ℝ) =
        (∑ q ∈ Q_M, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ AllZp.filter (fun q => q ∣ M), (1 : ℝ) / (q : ℝ)) := by
      have h1 : Q_M = AllZp.filter (fun q => ¬ q ∣ M) := by
        ext q; simp [Q_M, AllZp, and_assoc]
      rw [h1, add_comm]
      exact (Finset.sum_filter_add_sum_filter_not AllZp (fun q => q ∣ M) (fun q => (1 : ℝ) / (q : ℝ))).symm
    have hsubM : AllZp.filter (fun q => q ∣ M) ⊆ M.primeFactors := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqAll, hqM⟩
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hqAll).2, hqM, by omega⟩
    have hMsum_le : ∑ q ∈ AllZp.filter (fun q => q ∣ M), (1 : ℝ) / (q : ℝ) ≤
        ∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubM (fun _ _ _ => by positivity)
    have hAll_lo := (reciprocal_prime_sum_Icc_bounds ⌊z_p⌋₊ hzp_ge4).1
    have hll_ge : Real.log (L / (200 * (k : ℝ) * Real.log L)) ≤ Real.log (Real.log ((⌊z_p⌋₊ : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) hlog_zp_ge
    linarith
  have hP2_harm := prPS_harmonic_bounds_exc hε'0 hε'1 ht S hS_sub hS_lt
  dsimp only at hP2_harm
  have hQM_up : ∑ q ∈ Q_M, (1 : ℝ) / (q : ℝ) ≤ Real.log L + 30 := by
    have hzp_le_H : ⌊z_p⌋₊ ≤ H := by
      have h1 : (⌊z_p⌋₊ : ℝ) ≤ z_p := Nat.floor_le (Real.exp_pos _).le
      have h2 : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ (H : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (x := (H : ℝ))
          (by exact_mod_cast (by have := ht.hH4; omega : 1 ≤ H)) (by norm_num : (1 : ℝ) / 4 ≤ 1)
      exact_mod_cast (h1.trans ht.hzp_le_H14).trans h2
    have hsubH : Q_M ⊆ (Finset.Icc 1 H).filter Nat.Prime := fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2.trans hzp_le_H⟩, (Finset.mem_filter.mp hq).2.1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubH (fun _ _ _ => by positivity)).trans
      (reciprocal_prime_sum_Icc_bounds H ht.hH4).2
  have hΛ_up : Λ ≤ 3 * Real.log L := by
    have hll40 := ht.hll40
    have hP2u : ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) ≤ (1 / 2 - ε' / 4) * Real.log L + 3 := hP2_harm.2
    nlinarith
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun q hq => by
    dsimp only [ν]; have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hQ_cond q hq).1.pos
    split_ifs <;> positivity
  have h5Λ : 5 * Λ ≤ (2 * r : ℝ) := by
    have hr_ge : 10 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
    linarith
  have htail : (∑ j ∈ Finset.Ioc (2 * r) Q_M.card, Λ ^ j / (j.factorial : ℝ)) ≤ 3 / L ^ (10 : ℕ) :=
    (tail_series_bound Λ r Q_M.card hΛ_nn h5Λ).trans ht.hbrun_tail
  have hQM_card : (Q_M.card : ℝ) ≤ z_p := by
    have hsub1 : Q_M ⊆ Finset.Icc 1 ⌊z_p⌋₊ := Finset.filter_subset _ _
    have hc : Q_M.card ≤ ⌊z_p⌋₊ := (Finset.card_le_card hsub1).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)
  have hrem : 2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j) ≤
      (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by
    have hbase1 : 1 ≤ 2 * z_p := by
      have := Real.one_le_exp (show 0 ≤ L / (100 * (k : ℝ) * Real.log L) by positivity)
      dsimp only [z_p]; linarith
    have hsum_le : (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j) ≤
        ((2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r)) := by
      calc (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j)
          ≤ ∑ _j ∈ Finset.range (2 * r + 1), (2 * z_p) ^ (2 * r) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjle : j ≤ 2 * r := by have := Finset.mem_range.mp hj; omega
            exact (pow_le_pow_left₀ (by positivity) (by linarith) j).trans (pow_le_pow_right₀ hbase1 hjle)
        _ = ((2 * r + 1 : ℕ) : ℝ) * (2 * z_p) ^ (2 * r) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r) := by push_cast; ring
    have h2m := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
    exact h2m.trans ht.hbrun_rem
  have hexp_main : Real.exp (-Λ) ≤
      (200 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34)) * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M := by
    have hΛ_lo : Real.log (L / (200 * (k : ℝ) * Real.log L)) + (1 / 2 - ε' / 4) * Real.log L -
        (3 * (K : ℝ) + 34) - (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ Λ := by
      have hP2l : (1 / 2 - ε' / 4) * Real.log L - (3 * (K : ℝ) + 4) ≤ ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) := hP2_harm.1
      linarith [hΛ_eq, hQM_lo, hP2l]
    have hw_eq : Real.exp (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) = wExp M := by
      unfold wExp; exact Real.exp_sum _ _
    calc Real.exp (-Λ)
        ≤ Real.exp ((3 * (K : ℝ) + 34) + (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) -
            Real.log (L / (200 * (k : ℝ) * Real.log L)) - (1 / 2 - ε' / 4) * Real.log L) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (3 * (K : ℝ) + 34) * Real.exp (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) /
            (Real.exp (Real.log (L / (200 * (k : ℝ) * Real.log L))) * Real.exp ((1 / 2 - ε' / 4) * Real.log L)) := by
          rw [Real.exp_sub, Real.exp_sub, Real.exp_add, div_div]
      _ = Real.exp (3 * (K : ℝ) + 34) * wExp M /
            ((L / (200 * (k : ℝ) * Real.log L)) * L ^ (1 / 2 - ε' / 4)) := by
          rw [hw_eq, Real.exp_log (by positivity), Real.rpow_def_of_pos hLpos, mul_comm (Real.log L)]
      _ = (200 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34)) * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M := by
          field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos _).ne', hk_pos.ne', hll_pos.ne']
  have htail_le : 3 / L ^ (10 : ℕ) ≤ 3 * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M := by
    have hw1 : (1 : ℝ) ≤ wExp M := one_le_prod_real _ _ fun _ _ => Real.one_le_exp (by positivity)
    have hll1 : (1 : ℝ) ≤ Real.log L := by linarith [ht.hll40]
    have hLpow : L * L ^ (1 / 2 - ε' / 4) ≤ L ^ (10 : ℕ) := by
      rw [← Real.rpow_one_add' hLpos.le (by linarith), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by norm_num; linarith)
    have hdiv : 3 / L ^ (10 : ℕ) ≤ 3 / (L * L ^ (1 / 2 - ε' / 4)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hLpow
    have h1 : 3 / (L * L ^ (1 / 2 - ε' / 4)) ≤ 3 * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) := by
      rw [show 3 * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) =
        (3 / (L * L ^ (1 / 2 - ε' / 4))) * Real.log L by ring]
      exact le_mul_of_one_le_right (by positivity) hll1
    exact (hdiv.trans h1).trans (le_mul_of_one_le_right (by positivity) hw1)
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hwpos : 0 < wExp M := wExp_pos M
  have hcomb : Real.exp (-Λ) + (∑ j ∈ Finset.Ioc (2 * r) Q_M.card, Λ ^ j / (j.factorial : ℝ)) ≤
      (200 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 3) *
        (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M := by
    have ht' := htail.trans htail_le
    linarith
  calc (((Finset.Ioo 0 X).filter (fun m =>
          ∀ q ∈ Q_M, ¬ (q ∣ (H - M * m) ∨ (q ∈ P₂ ∧ q ∣ m)))).card : ℝ)
      ≤ (X : ℝ) * Real.exp (-Λ) + (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q_M.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j) := hbrun
    _ = (X : ℝ) * (Real.exp (-Λ) + (∑ j ∈ Finset.Ioc (2 * r) Q_M.card, Λ ^ j / (j.factorial : ℝ))) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q_M.card : ℝ)) ^ j) := by ring
    _ ≤ (2 * (H : ℝ) / (M : ℝ)) * ((200 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 3) *
          (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * wExp M) + (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by
          have h1 := mul_le_mul hX_le hcomb
            (add_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg hΛ_nn _) (Nat.cast_nonneg _)))
            (by positivity)
          linarith
    _ = (400 * (k : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 6) * (H : ℝ) *
          (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * (wExp M / (M : ℝ)) +
        (H : ℝ) ^ (1 / (4 * (k : ℝ))) := by ring


/-! ## Section 2B: Ford Middle-Window Divisor Function, GRH Prime Lower Bound & Exceptional Sieve -/

private noncomputable def tauMid (H n : ℕ) : ℕ :=
  (n.divisors.filter (fun d : ℕ => Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ))).card

private noncomputable def gMid (H n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * (tauMid H n : ℝ)

private lemma one_lt_log_of_four_le {H : ℕ} (hH : 4 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have h1 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have h3 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 h2)
  rwa [Real.log_exp] at h3

private lemma tauMid_le_tauK2 (H n : ℕ) : tauMid H n ≤ tauK 2 n := by
  unfold tauMid
  rw [tauK_two]
  exact Finset.card_filter_le _ _

private lemma abs_gMid_le_tauK2 (H n : ℕ) : |gMid H n| ≤ (tauK 2 n : ℝ) := by
  unfold gMid
  have htau0 : |(tauMid H n : ℝ)| = (tauMid H n : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_mul, htau0]
  have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  have htau : (tauMid H n : ℝ) ≤ (tauK 2 n : ℝ) := by exact_mod_cast tauMid_le_tauK2 H n
  calc |(ArithmeticFunction.moebius n : ℝ)| * (tauMid H n : ℝ)
      ≤ 1 * (tauK 2 n : ℝ) := mul_le_mul hmu htau (Nat.cast_nonneg _) zero_le_one
    _ = (tauK 2 n : ℝ) := one_mul _

private lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → ℕ) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact absurd hdvd hq.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hbd⟩ := ih h2
      exact ⟨b, Finset.mem_insert_of_mem hb, hbd⟩

private def GRHProp : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

private lemma prime_power_vonMangoldt_range_bound (H : ℕ) (hH : 4 ≤ H) :
    ∑ k ∈ (Finset.range H).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k ≤
      2 * Real.sqrt (H : ℝ) * (Real.log (H : ℝ)) ^ 2 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL1 : (1 : ℝ) < Real.log (H : ℝ) := one_lt_log_of_four_le hH
  have hLpos : 0 < Real.log (H : ℝ) := by linarith
  set S_np := (Finset.range H).filter (fun k => ¬ k.Prime ∧ IsPrimePow k)
  have hsum_eq : ∑ k ∈ (Finset.range H).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ S_np, ArithmeticFunction.vonMangoldt k := by
    symm
    refine Finset.sum_subset (fun k hk => by
      rcases Finset.mem_filter.mp hk with ⟨h1, h2, _⟩
      exact Finset.mem_filter.mpr ⟨h1, h2⟩) fun k hk hnot => ?_
    rcases Finset.mem_filter.mp hk with ⟨h1, h2⟩
    have hnotpp : ¬ IsPrimePow k := fun hpp => hnot (Finset.mem_filter.mpr ⟨h1, h2, hpp⟩)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hsum_eq]
  have hsub_img : S_np ⊆ ((Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊) ×ˢ
      (Finset.Icc 2 (Nat.log 2 H + 1))).image (fun pm => pm.1 ^ pm.2) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkH, hnotP, hpp⟩
    rw [Finset.mem_range] at hkH
    rcases (isPrimePow_nat_iff k).mp hpp with ⟨p, m, hp, hmpos, hpm⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      subst hm1; rw [pow_one] at hpm; exact hnotP (hpm ▸ hp)
    have hp2 : 2 ≤ p := hp.two_le
    have hp_sq : p ^ 2 ≤ k := by
      rw [← hpm]; exact Nat.pow_le_pow_right hp.pos hm2
    have hp_le_sqrt : p ≤ ⌊Real.sqrt (H : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [Real.le_sqrt (Nat.cast_nonneg _) hHpos.le]
      have : (p : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hp_sq
      have hkR : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast hkH.le
      nlinarith
    have hm_le_log : m ≤ Nat.log 2 H + 1 := by
      have h2m : 2 ^ m ≤ H := by
        have h1 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp2 m
        omega
      have hlt : 2 ^ m < 2 ^ (Nat.log 2 H + 1) := lt_of_le_of_lt h2m (Nat.lt_pow_succ_log_self (by norm_num) H)
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
      omega
    refine Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hp_le_sqrt⟩,
      Finset.mem_Icc.mpr ⟨hm2, hm_le_log⟩⟩, hpm⟩
  have hcard_np : (S_np.card : ℝ) ≤ 2 * Real.sqrt (H : ℝ) * Real.log (H : ℝ) := by
    have hc1 : S_np.card ≤ (((Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊) ×ˢ
        (Finset.Icc 2 (Nat.log 2 H + 1))).image (fun pm => pm.1 ^ pm.2)).card :=
      Finset.card_le_card hsub_img
    have hc2 : (((Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊) ×ˢ
        (Finset.Icc 2 (Nat.log 2 H + 1))).image (fun pm => pm.1 ^ pm.2)).card ≤
        (Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).card * (Finset.Icc 2 (Nat.log 2 H + 1)).card :=
      Finset.card_image_le.trans (by rw [Finset.card_product])
    have hc3 : (Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).card ≤ ⌊Real.sqrt (H : ℝ)⌋₊ := by
      rw [Nat.card_Icc]; omega
    have hc4 : (Finset.Icc 2 (Nat.log 2 H + 1)).card ≤ Nat.log 2 H := by
      rw [Nat.card_Icc]; omega
    have hlog2_le : (Nat.log 2 H : ℝ) ≤ 2 * Real.log (H : ℝ) := by
      have hp : ((2 ^ Nat.log 2 H : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hp
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hfl : (⌊Real.sqrt (H : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (H : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    calc (S_np.card : ℝ)
        ≤ ((⌊Real.sqrt (H : ℝ)⌋₊ * Nat.log 2 H : ℕ) : ℝ) := by
          exact_mod_cast (hc1.trans hc2).trans (Nat.mul_le_mul hc3 hc4)
      _ = (⌊Real.sqrt (H : ℝ)⌋₊ : ℝ) * (Nat.log 2 H : ℝ) := by push_cast; rfl
      _ ≤ Real.sqrt (H : ℝ) * (2 * Real.log (H : ℝ)) :=
          mul_le_mul hfl hlog2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (H : ℝ) * Real.log (H : ℝ) := by ring
  calc ∑ k ∈ S_np, ArithmeticFunction.vonMangoldt k
      ≤ ∑ _k ∈ S_np, Real.log (H : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkH : k < H := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [hLpos.le]
        · exact (ArithmeticFunction.vonMangoldt_le_log).trans
            (Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hkH.le))
    _ = (S_np.card : ℝ) * Real.log (H : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.sqrt (H : ℝ) * Real.log (H : ℝ)) * Real.log (H : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_np hLpos.le
    _ = 2 * Real.sqrt (H : ℝ) * (Real.log (H : ℝ)) ^ 2 := by ring

private lemma prime_count_lower_bound_of_GRH (hGRH : GRHProp) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
      (H : ℝ) / (4 * Real.log (H : ℝ)) ≤ (((Finset.Ioo 1 H).filter Nat.Prime).card : ℝ) := by
  obtain ⟨C, hCpos, hgrh⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  have hlog_rpow : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ ((1 : ℝ) / 8) := by
    have ht := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)
    filter_upwards [ht.bound (show (0 : ℝ) < 1 by norm_num), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    exact hx
  have hlog2_rpow : ∀ᶠ H : ℕ in Filter.atTop, Real.log (2 * (H : ℝ)) ≤ (2 * (H : ℝ)) ^ ((1 : ℝ) / 8) :=
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop).eventually hlog_rpow
  have hH_big : ∀ᶠ H : ℕ in Filter.atTop, 4 ≤ H ∧
      (C + 2) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) + 1 ≤ (H : ℝ) / 2 := by
    have ht : Filter.Tendsto (fun H : ℕ => (H : ℝ) ^ ((1 : ℝ) / 4)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 16,
      ht.eventually (Filter.eventually_ge_atTop (4 * (C + 2) * (2 : ℝ) ^ ((1 : ℝ) / 4) + 4))] with H hH16 hHpow
    refine ⟨by omega, ?_⟩
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hsplit : (H : ℝ) ^ ((3 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) = (H : ℝ) := by
      rw [← Real.rpow_add hHpos]; norm_num
    have h1 : (C + 2) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) ≤ (H : ℝ) / 4 := by
      have h2 : 4 * (C + 2) * (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hHpos.le ((3 : ℝ) / 4))
      nlinarith [hsplit]
    have h4 : (1 : ℝ) ≤ (H : ℝ) / 4 := by
      have : (16 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH16
      linarith
    linarith
  have hall := hlog2_rpow.and hH_big
  rw [Filter.eventually_atTop] at hall
  obtain ⟨H₀, hH₀⟩ := hall
  refine ⟨max 4 H₀, le_max_left _ _, fun H hH => ?_⟩
  obtain ⟨hlog2H, hH4, hH_ineq⟩ := hH₀ H (le_trans (le_max_right _ _) hH)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hLpos : 0 < Real.log (H : ℝ) := by linarith [one_lt_log_of_four_le hH4]
  have hpsi := hgrh 1 1 (H - 1) (by norm_num) (Nat.coprime_one_left 1) (by omega)
  have hrange_eq : (Finset.range (H - 1 + 1)).filter (fun k => k % 1 = 1 % 1) = Finset.range H := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Nat.mod_one, and_true]; omega
  rw [hrange_eq, Nat.totient_one, Nat.cast_one, div_one] at hpsi
  have hpsi_lo : ((H - 1 : ℕ) : ℝ) - C * Real.sqrt ((H - 1 : ℕ) : ℝ) *
      (Real.log (2 * (1 : ℝ) * ((H - 1 : ℕ) : ℝ))) ^ 2 ≤
      ∑ k ∈ Finset.range H, ArithmeticFunction.vonMangoldt k := by
    linarith [(abs_le.mp hpsi).1]
  have hsplit_p := Finset.sum_filter_add_sum_filter_not (Finset.range H) Nat.Prime
    (fun k => ArithmeticFunction.vonMangoldt k)
  have hp_set : (Finset.range H).filter Nat.Prime = (Finset.Ioo 1 H).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    exact ⟨fun ⟨hpH, hp⟩ => ⟨⟨hp.one_lt, hpH⟩, hp⟩, fun ⟨⟨_, hpH⟩, hp⟩ => ⟨hpH, hp⟩⟩
  have hpp_bd := prime_power_vonMangoldt_range_bound H hH4
  have hHm1_le : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
  have hHm1_pos : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H - 1)
  have hlog2_sq : (Real.log (2 * (1 : ℝ) * ((H - 1 : ℕ) : ℝ))) ^ 2 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) := by
    have hHm1_ge3 : (3 : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ H - 1)
    have h1 : Real.log (2 * (1 : ℝ) * ((H - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (H : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : 0 ≤ Real.log (2 * (1 : ℝ) * ((H - 1 : ℕ) : ℝ)) :=
      Real.log_nonneg (by linarith)
    calc (Real.log (2 * (1 : ℝ) * ((H - 1 : ℕ) : ℝ))) ^ 2
        ≤ ((2 * (H : ℝ)) ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ h2 (h1.trans hlog2H) 2
      _ = (2 * (H : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) hHpos.le
  have hlog_sq : (Real.log (H : ℝ)) ^ 2 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : Real.log (H : ℝ) ≤ Real.log (2 * (H : ℝ)) := Real.log_le_log hHpos (by linarith)
    calc (Real.log (H : ℝ)) ^ 2
        ≤ ((2 * (H : ℝ)) ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ hLpos.le (h1.trans hlog2H) 2
      _ = (2 * (H : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) hHpos.le
  have hsqrt_mul : Real.sqrt (H : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4)) =
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    calc (H : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4))
        = (2 : ℝ) ^ ((1 : ℝ) / 4) * ((H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hHpos]; norm_num
  have herr1 : C * Real.sqrt ((H - 1 : ℕ) : ℝ) * (Real.log (2 * (1 : ℝ) * ((H - 1 : ℕ) : ℝ))) ^ 2 ≤
      C * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) := by
    calc C * Real.sqrt ((H - 1 : ℕ) : ℝ) * (Real.log (2 * (1 : ℝ) * ((H - 1 : ℕ) : ℝ))) ^ 2
        ≤ C * Real.sqrt (H : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4)) := by
          gcongr
      _ = C * (Real.sqrt (H : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4))) := by ring
      _ = C * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4)) := by rw [hsqrt_mul]
      _ = C * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) := by ring
  have herr2 : 2 * Real.sqrt (H : ℝ) * (Real.log (H : ℝ)) ^ 2 ≤
      2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) := by
    calc 2 * Real.sqrt (H : ℝ) * (Real.log (H : ℝ)) ^ 2
        ≤ 2 * Real.sqrt (H : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
      _ = 2 * (Real.sqrt (H : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4))) := by ring
      _ = 2 * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4)) := by rw [hsqrt_mul]
      _ = 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) := by ring
  have htheta_ge : (H : ℝ) / 2 ≤
      ∑ p ∈ (Finset.Ioo 1 H).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
    have hHm1_eq : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one]
    have hsum_err : C * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) +
        2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) =
        (C + 2) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) := by ring
    rw [hp_set] at hsplit_p
    have h1 : (H : ℝ) - 1 - C * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) ≤
        ∑ k ∈ Finset.range H, ArithmeticFunction.vonMangoldt k := by
      have hpsi_lo' : (H : ℝ) - 1 - C * Real.sqrt ((H - 1 : ℕ) : ℝ) *
          (Real.log (2 * (1 : ℝ) * ((H - 1 : ℕ) : ℝ))) ^ 2 ≤
          ∑ k ∈ Finset.range H, ArithmeticFunction.vonMangoldt k := by
        rwa [← hHm1_eq]
      exact (sub_le_sub_left herr1 ((H : ℝ) - 1)).trans hpsi_lo'
    have h2 : ∑ k ∈ (Finset.range H).filter (fun x => ¬ Nat.Prime x), ArithmeticFunction.vonMangoldt k ≤
        2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) :=
      hpp_bd.trans herr2
    have h3 : (H : ℝ) - 1 - (C + 2) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((3 : ℝ) / 4) ≤
        ∑ p ∈ (Finset.Ioo 1 H).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
      have hsub : ∑ p ∈ (Finset.Ioo 1 H).filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
          (∑ k ∈ Finset.range H, ArithmeticFunction.vonMangoldt k) -
          (∑ k ∈ (Finset.range H).filter (fun x => ¬ Nat.Prime x), ArithmeticFunction.vonMangoldt k) := by
        linarith [hsplit_p]
      rw [hsub, ← hsum_err]
      linarith [h1, h2]
    linarith [h3, hH_ineq]
  have htheta_le : ∑ p ∈ (Finset.Ioo 1 H).filter Nat.Prime, ArithmeticFunction.vonMangoldt p ≤
      (((Finset.Ioo 1 H).filter Nat.Prime).card : ℝ) * Real.log (H : ℝ) := by
    calc ∑ p ∈ (Finset.Ioo 1 H).filter Nat.Prime, ArithmeticFunction.vonMangoldt p
        ≤ ∑ _p ∈ (Finset.Ioo 1 H).filter Nat.Prime, Real.log (H : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
          exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (Finset.mem_Ioo.mp hI).2.le)
      _ = (((Finset.Ioo 1 H).filter Nat.Prime).card : ℝ) * Real.log (H : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [htheta_ge, htheta_le, hHpos]

private lemma brun_pure_sieve_1d (X r : ℕ) (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q) :
    let Λ : ℝ := ∑ q ∈ P, (1 : ℝ) / (q : ℝ)
    (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ P, ¬ q ∣ d)).card : ℝ) ≤
      (X : ℝ) * Real.exp (-Λ) +
      (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) P.card, Λ ^ j / (j.factorial : ℝ)) +
      2 * (∑ j ∈ Finset.range (2 * r + 1), (P.card : ℝ) ^ j) := by
  intro Λ
  let badQ := fun d => P.filter (fun q => q ∣ d)
  have h1 : (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ P, ¬ q ∣ d)).card : ℝ) =
      ∑ d ∈ Finset.Ioo 0 X, if badQ d = ∅ then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]; congr 2
    apply Finset.filter_congr; intro d _; simp [badQ, Finset.filter_eq_empty_iff]
  have h2 : (∑ d ∈ Finset.Ioo 0 X, if badQ d = ∅ then (1 : ℝ) else 0) ≤
      ∑ d ∈ Finset.Ioo 0 X,
        ∑ D ∈ (badQ d).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card :=
    Finset.sum_le_sum fun d _ => bonferroni_even_upper (badQ d) r
  have hswap :
      (∑ d ∈ Finset.Ioo 0 X,
        ∑ D ∈ (badQ d).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) := by
    trans (∑ d ∈ Finset.Ioo 0 X, ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        if ∀ q ∈ D, q ∣ d then (-1 : ℝ) ^ D.card else 0)
    · apply Finset.sum_congr rfl; intro d _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext D; simp only [badQ, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨hsub, hc⟩ => ⟨⟨fun q hq => (Finset.mem_filter.mp (hsub hq)).1, hc⟩,
          fun q hq => (Finset.mem_filter.mp (hsub hq)).2⟩,
        fun ⟨⟨hsub, hc⟩, hdiv⟩ => ⟨fun q hq => Finset.mem_filter.mpr ⟨hsub hq, hdiv q hq⟩, hc⟩⟩
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro D _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let f : ℕ → ℝ := fun q => (1 : ℝ) / (q : ℝ)
  have hf_nn : ∀ q ∈ P, 0 ≤ f q := fun q hq => by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hP q hq).pos
    dsimp only [f]; positivity
  have hD_err : ∀ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
      |(((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) -
        (X : ℝ) * (∏ q ∈ D, f q)| ≤ 2 := by
    intro D hD
    have hDsub : D ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    have hprod_pos : 0 < ∏ q ∈ D, q := Finset.prod_pos fun q hq => (hP q (hDsub hq)).pos
    have hfilt : (Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d) =
        (Finset.Ioo 0 X).filter (fun d => d % (∏ q ∈ D, q) = 0) := by
      ext d; simp only [Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hI, hd⟩
        refine ⟨hI, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
        exact Finset.prod_primes_dvd d (fun q hq => (hP q (hDsub hq)).prime)
          (fun q hq => Nat.dvd_iff_mod_eq_zero.mpr (hd q hq))
      · rintro ⟨hI, hmod⟩
        refine ⟨hI, fun q hq => Nat.dvd_iff_mod_eq_zero.mp ?_⟩
        exact dvd_trans (Finset.dvd_prod_of_mem _ hq) (Nat.dvd_iff_mod_eq_zero.mpr hmod)
    rw [hfilt]
    have hprod_eq : (X : ℝ) * (∏ q ∈ D, f q) = (X : ℝ) / ((∏ q ∈ D, q : ℕ) : ℝ) := by
      dsimp only [f]
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod, mul_one_div]
    rw [hprod_eq]
    exact count_Ioo_mod_approx X (∏ q ∈ D, q) 0 hprod_pos hprod_pos
  have hmain_plus_err :
      (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ)) ≤
      (X : ℝ) * (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) +
      2 * (((P.powerset.filter (fun D => D.card ≤ 2 * r)).card : ℕ) : ℝ) := by
    have hdiff : ∀ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) ≤
          (-1 : ℝ) ^ D.card * ((X : ℝ) * ∏ q ∈ D, f q) + 2 := by
      intro D hD
      have hab := hD_err D hD
      have h1' : (-1 : ℝ) ^ D.card * ((((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) -
          (X : ℝ) * ∏ q ∈ D, f q) ≤ 2 := by
        set δ := (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ) - (X : ℝ) * ∏ q ∈ D, f q
        calc (-1 : ℝ) ^ D.card * δ
            ≤ |(-1 : ℝ) ^ D.card * δ| := le_abs_self _
          _ = |(-1 : ℝ) ^ D.card| * |δ| := abs_mul _ _
          _ = 1 * |δ| := by rw [abs_pow, abs_neg, abs_one, one_pow]
          _ ≤ 2 := by linarith [hab]
      linarith
    calc ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
            (-1 : ℝ) ^ D.card * (((Finset.Ioo 0 X).filter (fun d => ∀ q ∈ D, q ∣ d)).card : ℝ)
        ≤ ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
            ((-1 : ℝ) ^ D.card * ((X : ℝ) * ∏ q ∈ D, f q) + 2) := Finset.sum_le_sum hdiff
      _ = (X : ℝ) * (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
            (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) +
          2 * (((P.powerset.filter (fun D => D.card ≤ 2 * r)).card : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          congr 1
          · exact Finset.sum_congr rfl fun D _ => by ring
          · ring
  have hcard_le : (((P.powerset.filter (fun D => D.card ≤ 2 * r)).card : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range (2 * r + 1), (P.card : ℝ) ^ j := by
    have hpart : P.powerset.filter (fun D => D.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => P.powersetCard j) := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun ⟨hsub, hc⟩ => ⟨D.card, by omega, hsub, rfl⟩,
        fun ⟨j, hj, hsub, hc⟩ => ⟨hsub, by omega⟩⟩
    rw [hpart]
    have hc1 : (((Finset.range (2 * r + 1)).biUnion (fun j => P.powersetCard j)).card : ℝ) ≤
        ∑ j ∈ Finset.range (2 * r + 1), ((P.powersetCard j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hc1.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_pow P.card j
  have hprod_split :
      (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) =
      (∏ q ∈ P, (1 - f q)) -
      (∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) := by
    have hfull := prod_one_sub_eq_powerset P f
    have hsp := Finset.sum_filter_add_sum_filter_not P.powerset (fun D => D.card ≤ 2 * r)
      (fun D => (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q)
    linarith
  have hprod_le_exp : ∏ q ∈ P, (1 - f q) ≤ Real.exp (-Λ) := by
    have h1 : ∏ q ∈ P, (1 - f q) ≤ ∏ q ∈ P, Real.exp (-f q) := by
      refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q _ => by linarith [Real.add_one_le_exp (-f q)])
      dsimp only [f]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP q hq).two_le
      have : (1 : ℝ) / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    have h2 : ∏ q ∈ P, Real.exp (-f q) = Real.exp (-Λ) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    exact h1.trans_eq h2
  have htail_le :
      -(∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) ≤
      ∑ j ∈ Finset.Ioc (2 * r) P.card, Λ ^ j / (j.factorial : ℝ) := by
    have hpart : P.powerset.filter (fun D => ¬ D.card ≤ 2 * r) =
        (Finset.Ioc (2 * r) P.card).biUnion (fun j => P.powersetCard j) := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_Ioc, Finset.mem_powersetCard]
      exact ⟨fun ⟨hsub, hnot⟩ => ⟨D.card, ⟨by omega, Finset.card_le_card hsub⟩, hsub, rfl⟩,
        fun ⟨j, ⟨hj1, _⟩, hsub, hc⟩ => ⟨hsub, by omega⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Ioc (2 * r) P.card : Set ℕ) (fun j => P.powersetCard j) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro D hDi hDj
      exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
    calc -(∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q)
        ≤ |∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q| := neg_le_abs _
      _ ≤ ∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), |(-1 : ℝ) ^ D.card * ∏ q ∈ D, f q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.Ioc (2 * r) P.card, ∑ D ∈ P.powersetCard j, ∏ q ∈ D, f q := by
          rw [hpart, Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun D hD => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Finset.prod_nonneg fun q hq => hf_nn q ((Finset.mem_powersetCard.mp hD).1 hq))]
      _ ≤ ∑ j ∈ Finset.Ioc (2 * r) P.card, Λ ^ j / (j.factorial : ℝ) :=
          Finset.sum_le_sum fun j _ => elem_symm_le_pow_div_fact P f hf_nn j
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hmain_le : (X : ℝ) * (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
      (-1 : ℝ) ^ D.card * ∏ q ∈ D, f q) ≤
      (X : ℝ) * Real.exp (-Λ) + (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) P.card, Λ ^ j / (j.factorial : ℝ)) := by
    rw [hprod_split, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hprod_le_exp, htail_le]) hX_nn
  linarith [h1, h2, hswap, hmain_plus_err, hmain_le, hcard_le]

private lemma wExp_le_sum_tauK2_div (d : ℕ) (hd : 1 ≤ d) :
    wExp d ≤ ∑ k ∈ d.divisors, (tauK 2 k : ℝ) / (k : ℝ) := by
  have hexp_le : ∀ q ∈ d.primeFactors, Real.exp ((1 : ℝ) / (q : ℝ)) ≤ 1 + 2 / (q : ℝ) := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
    have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
    have hx : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hqpos (by norm_num)]; linarith
    have hinv : 1 - (1 : ℝ) / (q : ℝ) ≤ Real.exp (-((1 : ℝ) / (q : ℝ))) := by
      linarith [Real.add_one_le_exp (-((1 : ℝ) / (q : ℝ)))]
    have h1mx : (1 : ℝ) / 2 ≤ 1 - 1 / (q : ℝ) := by linarith
    rw [Real.exp_neg] at hinv
    have hle_inv : Real.exp ((1 : ℝ) / (q : ℝ)) ≤ (1 - 1 / (q : ℝ))⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos _) (by linarith)]; exact hinv
    refine hle_inv.trans ?_
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    have hprod : (1 + 2 / (q : ℝ)) * (1 - 1 / (q : ℝ)) = 1 + (1 / (q : ℝ)) * (1 - 2 / (q : ℝ)) := by ring
    have h2q : 2 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq2 hqpos.le
    have hge1 : 1 ≤ (1 + 2 / (q : ℝ)) * (1 - 1 / (q : ℝ)) := by
      rw [hprod]; nlinarith [div_nonneg zero_le_one hqpos.le]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hprod1 : wExp d ≤ ∏ q ∈ d.primeFactors, (1 + 2 / (q : ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hexp_le
  rw [Finset.prod_one_add] at hprod1
  refine hprod1.trans ?_
  let f : Finset ℕ → ℕ := fun s => ∏ q ∈ s, q
  have hmap : ∀ s ∈ d.primeFactors.powerset, f s ∈ d.divisors := by
    intro s hs
    have hsub : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
    refine Nat.mem_divisors.mpr ⟨Finset.prod_primes_dvd d
      (fun q hq => (Nat.prime_of_mem_primeFactors (hsub hq)).prime)
      (fun q hq => Nat.dvd_of_mem_primeFactors (hsub hq)), by omega⟩
  have hinj : Set.InjOn f (d.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hsub₁ : s₁ ⊆ d.primeFactors := Finset.mem_powerset.mp hs₁
    have hsub₂ : s₂ ⊆ d.primeFactors := Finset.mem_powerset.mp hs₂
    have hpf : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → (∏ q ∈ s, q).primeFactors = s := by
      intro s hsp
      ext q
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hqP, hqdvd, _⟩
        have hmem : ∀ t : Finset ℕ, q ∣ (∏ p ∈ t, p) → ∃ p ∈ t, q ∣ p := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro h; simp at h; exact absurd h hqP.ne_one
          | @insert a t ha ih =>
            intro h; rw [Finset.prod_insert ha] at h
            rcases hqP.dvd_mul.mp h with hqa | hqt
            · exact ⟨a, Finset.mem_insert_self a t, hqa⟩
            · rcases ih hqt with ⟨p, hp, hqp⟩
              exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
        rcases hmem s hqdvd with ⟨p, hp, hqp⟩
        rw [(Nat.prime_dvd_prime_iff_eq hqP (hsp p hp)).mp hqp]
        exact hp
      · intro hqs
        exact ⟨hsp q hqs, Finset.dvd_prod_of_mem _ hqs, (Finset.prod_pos fun p hp => (hsp p hp).pos).ne'⟩
    have h1 := hpf s₁ (fun q hq => Nat.prime_of_mem_primeFactors (hsub₁ hq))
    have h2 := hpf s₂ (fun q hq => Nat.prime_of_mem_primeFactors (hsub₂ hq))
    rw [← h1, ← h2]; exact congrArg Nat.primeFactors heq
  have hterm : ∀ s ∈ d.primeFactors.powerset,
      ∏ q ∈ s, (2 : ℝ) / (q : ℝ) = (tauK 2 (f s) : ℝ) / ((f s : ℕ) : ℝ) := by
    intro s hs
    have hsub : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
    have hsp : ∀ q ∈ s, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (hsub hq)
    rw [Finset.prod_div_distrib, Finset.prod_const, tauK_prod_distinct_primes 2 s hsp]
    simp only [f, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
  calc ∑ s ∈ d.primeFactors.powerset, ∏ q ∈ s, (2 : ℝ) / (q : ℝ)
      = ∑ s ∈ d.primeFactors.powerset, (tauK 2 (f s) : ℝ) / ((f s : ℕ) : ℝ) :=
        Finset.sum_congr rfl hterm
    _ = ∑ k ∈ d.primeFactors.powerset.image f, (tauK 2 k : ℝ) / (k : ℝ) :=
        (Finset.sum_image (f := fun k => (tauK 2 k : ℝ) / (k : ℝ))
          (fun s₁ hs₁ s₂ hs₂ h => hinj hs₁ hs₂ h)).symm
    _ ≤ ∑ k ∈ d.divisors, (tauK 2 k : ℝ) / (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap) fun _ _ _ => by positivity

private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / ((a : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htele : ∀ M : ℕ, 1 ≤ M →
          ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / ((a : ℝ) ^ 2) ≤ 2 - 1 / (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ihM =>
          rcases Nat.eq_zero_or_pos M with rfl | hMpos
          · simp; norm_num
          · have hI' : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI', Finset.sum_insert (by simp)]
            have hstep := ihM hMpos
            have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
            have hMp1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
            have hdiff : (1 : ℝ) / (((M + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
              push_cast
              rw [div_sub_div _ _ hMposR.ne' (by linarith)]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
      have h1 := htele (N + 1) (by omega)
      have h2 : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma sum_tauK2_div_sq_le_four (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (tauK 2 k : ℝ) / ((k : ℝ) ^ 2) ≤ 4 := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, (tauK 2 k : ℝ) / ((k : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (1 : ℝ) / ((d : ℝ) ^ 2 * ((k / d : ℕ) : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [tauK_two]
    have hterm : ∀ d ∈ k.divisors,
        (1 : ℝ) / ((d : ℝ) ^ 2 * ((k / d : ℕ) : ℝ) ^ 2) = (1 : ℝ) / ((k : ℝ) ^ 2) := by
      intro d hd
      have hdk : d * (k / d) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hR : (d : ℝ) * ((k / d : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hdk
      rw [← mul_pow, hR]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [h1]
  let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)
  have hle_prod :
      (∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (1 : ℝ) / ((d : ℝ) ^ 2 * ((k / d : ℕ) : ℝ) ^ 2)) ≤
      ∑ p ∈ S, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
    rw [Finset.sum_sigma']
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hmap : ∀ x ∈ (Finset.Icc 1 N).sigma Nat.divisors, f x ∈ S := by
      intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hxI, hxD⟩
      have hx1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hxI).1
      have hxN : x.1 ≤ N := (Finset.mem_Icc.mp hxI).2
      have hdvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hxD
      have hdpos : 1 ≤ x.2 := Nat.pos_of_mem_divisors hxD
      have hdle : x.2 ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hxN
      have hqpos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
      have hqle : x.1 / x.2 ≤ N := (Nat.div_le_self x.1 x.2).trans hxN
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, Finset.mem_Icc.mpr ⟨hqpos, hqle⟩⟩
    have hinj : Set.InjOn f (((Finset.Icc 1 N).sigma Nat.divisors : Finset _) : Set _) := by
      intro x hx y hy hxy
      rcases x with ⟨k₁, d₁⟩; rcases y with ⟨k₂, d₂⟩
      simp only [f, Prod.mk.injEq] at hxy
      rcases hxy with ⟨hd, hq⟩
      subst hd
      have hk1 : d₁ * (k₁ / d₁) = k₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx).2)
      have hk2 : d₁ * (k₂ / d₁) = k₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hy).2)
      have hkeq : k₁ = k₂ := by rw [← hk1, ← hk2, hq]
      subst hkeq; rfl
    calc ∑ x ∈ (Finset.Icc 1 N).sigma Nat.divisors, (1 : ℝ) / ((x.2 : ℝ) ^ 2 * ((x.1 / x.2 : ℕ) : ℝ) ^ 2)
        = ∑ p ∈ ((Finset.Icc 1 N).sigma Nat.divisors).image f, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2))
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ p ∈ S, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap) fun _ _ _ => by positivity
  refine hle_prod.trans ?_
  have hsq : ∑ p ∈ S, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
      (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / ((a : ℝ) ^ 2)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hsq]
  have h2 := sum_inv_sq_Icc_le_two N
  have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / ((a : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
  nlinarith

private lemma sum_tauK2_div_le_sq_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (tauK 2 k : ℝ) / (k : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ 2 := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, (tauK 2 k : ℝ) / (k : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (1 : ℝ) / ((d : ℝ) * ((k / d : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [tauK_two]
    have hterm : ∀ d ∈ k.divisors,
        (1 : ℝ) / ((d : ℝ) * ((k / d : ℕ) : ℝ)) = (1 : ℝ) / (k : ℝ) := by
      intro d hd
      have hR : (d : ℝ) * ((k / d : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      rw [hR]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [h1]
  let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)
  have hle_prod :
      (∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (1 : ℝ) / ((d : ℝ) * ((k / d : ℕ) : ℝ))) ≤
      ∑ p ∈ S, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    rw [Finset.sum_sigma']
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hmap : ∀ x ∈ (Finset.Icc 1 N).sigma Nat.divisors, f x ∈ S := by
      intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hxI, hxD⟩
      have hx1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hxI).1
      have hxN : x.1 ≤ N := (Finset.mem_Icc.mp hxI).2
      have hdvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hxD
      have hdpos : 1 ≤ x.2 := Nat.pos_of_mem_divisors hxD
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, (Nat.le_of_dvd (by omega) hdvd).trans hxN⟩,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos, (Nat.div_le_self x.1 x.2).trans hxN⟩⟩
    have hinj : Set.InjOn f (((Finset.Icc 1 N).sigma Nat.divisors : Finset _) : Set _) := by
      intro x hx y hy hxy
      rcases x with ⟨k₁, d₁⟩; rcases y with ⟨k₂, d₂⟩
      simp only [f, Prod.mk.injEq] at hxy
      rcases hxy with ⟨hd, hq⟩; subst hd
      have hk1 : d₁ * (k₁ / d₁) = k₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx).2)
      have hk2 : d₁ * (k₂ / d₁) = k₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hy).2)
      have hkeq : k₁ = k₂ := by rw [← hk1, ← hk2, hq]
      subst hkeq; rfl
    calc ∑ x ∈ (Finset.Icc 1 N).sigma Nat.divisors, (1 : ℝ) / ((x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ))
        = ∑ p ∈ ((Finset.Icc 1 N).sigma Nat.divisors).image f, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)))
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ p ∈ S, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap) fun _ _ _ => by positivity
  refine hle_prod.trans ?_
  have hsq : ∑ p ∈ S, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) =
      (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hsq]
  have hharm := harmonic_le_log_add_one N
  have hmax : max (N : ℝ) 1 = (N : ℝ) := max_eq_left (by exact_mod_cast hN)
  rw [hmax] at hharm
  have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hlog_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  nlinarith

private lemma sum_wExp_avoid_mid_swap (D_lo D_hi : ℕ) (hDlo1 : 1 ≤ D_lo) (P₂ : Finset ℕ) :
    ∑ d ∈ (Finset.Icc D_lo D_hi).filter (fun d => ∀ q ∈ P₂, ¬ q ∣ d), wExp d ≤
    ∑ k ∈ Finset.Icc 1 D_hi, ((tauK 2 k : ℝ) / (k : ℝ)) *
      (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) := by
  calc ∑ d ∈ (Finset.Icc D_lo D_hi).filter (fun d => ∀ q ∈ P₂, ¬ q ∣ d), wExp d
      ≤ ∑ d ∈ (Finset.Icc D_lo D_hi).filter (fun d => ∀ q ∈ P₂, ¬ q ∣ d),
          ∑ k ∈ d.divisors, (tauK 2 k : ℝ) / (k : ℝ) := by
        refine Finset.sum_le_sum fun d hd => wExp_le_sum_tauK2_div d ?_
        have hdlo : D_lo ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        omega
    _ = ∑ d ∈ (Finset.Icc D_lo D_hi).filter (fun d => ∀ q ∈ P₂, ¬ q ∣ d),
          ∑ k ∈ Finset.Icc 1 D_hi, if k ∣ d then (tauK 2 k : ℝ) / (k : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        have hdlo : D_lo ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hdhi : d ≤ D_hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
        have hdpos : 0 < d := by omega
        exact ⟨fun ⟨hkd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hkd hdpos, (Nat.le_of_dvd hdpos hkd).trans hdhi⟩, hkd⟩,
          fun ⟨_, hkd⟩ => ⟨hkd, hdpos.ne'⟩⟩
    _ = ∑ k ∈ Finset.Icc 1 D_hi, ((tauK 2 k : ℝ) / (k : ℝ)) *
          ((((Finset.Icc D_lo D_hi).filter (fun d => (∀ q ∈ P₂, ¬ q ∣ d) ∧ k ∣ d)).card : ℕ) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        refine congrArg (fun s : Finset ℕ => ((tauK 2 k : ℝ) / (k : ℝ)) * (s.card : ℝ)) ?_
        ext d; simp only [Finset.mem_filter]; tauto
    _ ≤ ∑ k ∈ Finset.Icc 1 D_hi, ((tauK 2 k : ℝ) / (k : ℝ)) *
          (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hcard : ((Finset.Icc D_lo D_hi).filter (fun d => (∀ q ∈ P₂, ¬ q ∣ d) ∧ k ∣ d)).card ≤
            ((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card := by
          refine Finset.card_le_card_of_injOn (fun d => d / k) ?_ ?_
          · intro d hd
            rcases Finset.mem_filter.mp hd with ⟨hI, hav, hkd⟩
            have hdlo : D_lo ≤ d := (Finset.mem_Icc.mp hI).1
            have hdhi : d ≤ D_hi := (Finset.mem_Icc.mp hI).2
            have hdpos : 0 < d := by omega
            have hdiv_pos : 0 < d / k := Nat.div_pos (Nat.le_of_dvd hdpos hkd) hkpos
            have hdiv_le : d / k ≤ D_hi / k := Nat.div_le_div_right hdhi
            dsimp only
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hdiv_pos, by omega⟩, fun q hq hqm => ?_⟩
            exact hav q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hkd))
          · intro d₁ hd₁ d₂ hd₂ heq
            dsimp only at heq
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2.2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2.2
            rw [← h1, ← h2, heq]
        exact_mod_cast hcard

private lemma sum_wExp_avoid_mid_low_part (K H D_hi M_k r : ℕ) (ε' : ℝ)
    (hH4 : 4 ≤ H) (hL100 : 100 ≤ Real.log (H : ℝ)) (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (hDhi_le : (D_hi : ℝ) ≤ 2 * Real.sqrt (H : ℝ))
    (hMk_le : (M_k : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 8))
    (hH_extra : (Real.log (H : ℝ) + 2) ^ 2 * (Real.log (H : ℝ)) ^ (10 : ℕ) ≤ (H : ℝ) ^ ((1 : ℝ) / 8))
    (hH_quarter : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ))
    (P₂ : Finset ℕ) (hP2_prime : ∀ q ∈ P₂, Nat.Prime q)
    (hcomb : Real.exp (-(∑ q ∈ P₂, (1 : ℝ) / (q : ℝ))) +
        (∑ j ∈ Finset.Ioc (2 * r) P₂.card, (∑ q ∈ P₂, (1 : ℝ) / (q : ℝ)) ^ j / (j.factorial : ℝ)) ≤
      (Real.exp (3 * (K : ℝ) + 4) + 3) / (Real.log (H : ℝ)) ^ (1 / 2 - ε' / 4))
    (hrem₂ : 2 * (∑ j ∈ Finset.range (2 * r + 1), (P₂.card : ℝ) ^ j) ≤ (H : ℝ) ^ ((1 : ℝ) / 8))
    (hsum_div : ∑ k ∈ Finset.Icc 1 D_hi, (tauK 2 k : ℝ) / (k : ℝ) ≤ (Real.log (H : ℝ) + 2) ^ 2) :
    let L := Real.log (H : ℝ)
    ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => k ≤ M_k), ((tauK 2 k : ℝ) / (k : ℝ)) *
      (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) ≤
    (12 * Real.exp (3 * (K : ℝ) + 4) + 37) * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) := by
  intro L
  set Λ₂ : ℝ := ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hLpos : 0 < L := by linarith
  have hΛ₂_nn : 0 ≤ Λ₂ := Finset.sum_nonneg fun q hq => by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hP2_prime q hq).pos
    positivity
  have hper : ∀ k ∈ (Finset.Icc 1 D_hi).filter (fun k => k ≤ M_k),
      ((tauK 2 k : ℝ) / (k : ℝ)) *
        (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) ≤
      ((tauK 2 k : ℝ) / ((k : ℝ) ^ 2)) * (3 * Real.sqrt (H : ℝ) *
        ((Real.exp (3 * (K : ℝ) + 4) + 3) / L ^ (1 / 2 - ε' / 4))) +
      ((tauK 2 k : ℝ) / (k : ℝ)) * (H : ℝ) ^ ((1 : ℝ) / 8) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkM⟩
    have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hbr := brun_pure_sieve_1d (D_hi / k + 1) r P₂ hP2_prime
    dsimp only at hbr
    have hXle : ((D_hi / k + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (H : ℝ) / (k : ℝ) := by
      have hd1 : ((D_hi / k : ℕ) : ℝ) ≤ (D_hi : ℝ) / (k : ℝ) := Nat.cast_div_le
      have hd2 : (D_hi : ℝ) / (k : ℝ) ≤ 2 * Real.sqrt (H : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hDhi_le hkR.le
      have h1le2 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) / (k : ℝ) := by
        have hkMk : (k : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 8) := (Nat.cast_le.mpr hkM).trans hMk_le
        have hH8_sqrt : (H : ℝ) ^ ((1 : ℝ) / 8) ≤ Real.sqrt (H : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
        rw [one_le_div hkR]; linarith
      have h3 : 2 * Real.sqrt (H : ℝ) / (k : ℝ) + Real.sqrt (H : ℝ) / (k : ℝ) =
          3 * Real.sqrt (H : ℝ) / (k : ℝ) := by ring
      push_cast; linarith
    have hbr2 : (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) ≤
        (3 * Real.sqrt (H : ℝ) / (k : ℝ)) * ((Real.exp (3 * (K : ℝ) + 4) + 3) / L ^ (1 / 2 - ε' / 4)) +
        (H : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 := mul_le_mul hXle hcomb
        (add_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
      have hrew : ((D_hi / k + 1 : ℕ) : ℝ) * Real.exp (-Λ₂) +
          ((D_hi / k + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) P₂.card, Λ₂ ^ j / (j.factorial : ℝ)) =
          ((D_hi / k + 1 : ℕ) : ℝ) * (Real.exp (-Λ₂) +
            (∑ j ∈ Finset.Ioc (2 * r) P₂.card, Λ₂ ^ j / (j.factorial : ℝ))) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbr2 (show 0 ≤ (tauK 2 k : ℝ) / (k : ℝ) by positivity)
    refine hmul.trans_eq ?_; ring
  have hfac_nn : 0 ≤ 3 * Real.sqrt (H : ℝ) * ((Real.exp (3 * (K : ℝ) + 4) + 3) / L ^ (1 / 2 - ε' / 4)) := by
    positivity
  have hL10_ge : L ^ (1 / 2 - ε' / 4) ≤ L ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have herr_le : (L + 2) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 8) ≤ Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) := by
    have hL10_1 : (1 : ℝ) ≤ L ^ (10 : ℕ) := one_le_pow₀ (by linarith)
    have h1 : (L + 2) ^ 2 ≤ (H : ℝ) ^ ((1 : ℝ) / 8) := by nlinarith [hH_extra, sq_nonneg (L + 2)]
    have h2 : (L + 2) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 8) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
      have hsq : (H : ℝ) ^ ((1 : ℝ) / 8) * (H : ℝ) ^ ((1 : ℝ) / 8) = (H : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hHpos]; norm_num
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hHpos.le ((1 : ℝ) / 8))).trans_eq hsq
    have h3 : Real.sqrt (H : ℝ) / L ^ (10 : ℕ) ≤ Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hLpos _) hL10_ge
    exact (h2.trans hH_quarter).trans h3
  have hs1 : ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => k ≤ M_k), (tauK 2 k : ℝ) / ((k : ℝ) ^ 2) ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
      (sum_tauK2_div_sq_le_four D_hi)
  have hs2 : ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => k ≤ M_k), (tauK 2 k : ℝ) / (k : ℝ) ≤ (L + 2) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hsum_div
  have hsum_le :
      ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => k ≤ M_k), ((tauK 2 k : ℝ) / (k : ℝ)) *
        (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) ≤
      4 * (3 * Real.sqrt (H : ℝ) * ((Real.exp (3 * (K : ℝ) + 4) + 3) / L ^ (1 / 2 - ε' / 4))) +
      (L + 2) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 8) := by
    calc ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => k ≤ M_k),
            ((tauK 2 k : ℝ) / (k : ℝ)) *
              (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ)
        ≤ ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => k ≤ M_k),
            (((tauK 2 k : ℝ) / ((k : ℝ) ^ 2)) * (3 * Real.sqrt (H : ℝ) *
              ((Real.exp (3 * (K : ℝ) + 4) + 3) / L ^ (1 / 2 - ε' / 4))) +
            ((tauK 2 k : ℝ) / (k : ℝ)) * (H : ℝ) ^ ((1 : ℝ) / 8)) := Finset.sum_le_sum hper
      _ = (∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => k ≤ M_k), (tauK 2 k : ℝ) / ((k : ℝ) ^ 2)) *
            (3 * Real.sqrt (H : ℝ) * ((Real.exp (3 * (K : ℝ) + 4) + 3) / L ^ (1 / 2 - ε' / 4))) +
          (∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => k ≤ M_k), (tauK 2 k : ℝ) / (k : ℝ)) *
            (H : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 4 * (3 * Real.sqrt (H : ℝ) * ((Real.exp (3 * (K : ℝ) + 4) + 3) / L ^ (1 / 2 - ε' / 4))) +
          (L + 2) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 8) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hs1 hfac_nn)
            (mul_le_mul_of_nonneg_right hs2 (by positivity))
  have halg : 4 * (3 * Real.sqrt (H : ℝ) * ((Real.exp (3 * (K : ℝ) + 4) + 3) / L ^ (1 / 2 - ε' / 4))) +
      Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) =
      (12 * Real.exp (3 * (K : ℝ) + 4) + 37) * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) := by ring
  linarith

private lemma sum_wExp_avoid_mid_hi_part (H D_hi M_k : ℕ) (ε' : ℝ)
    (hH4 : 4 ≤ H) (hL100 : 100 ≤ Real.log (H : ℝ)) (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (hDhi_le : (D_hi : ℝ) ≤ 2 * Real.sqrt (H : ℝ))
    (hMk_ge_half : (H : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (M_k : ℝ))
    (hH_extra : (Real.log (H : ℝ) + 2) ^ 2 * (Real.log (H : ℝ)) ^ (10 : ℕ) ≤ (H : ℝ) ^ ((1 : ℝ) / 8))
    (P₂ : Finset ℕ)
    (hsum_div : ∑ k ∈ Finset.Icc 1 D_hi, (tauK 2 k : ℝ) / (k : ℝ) ≤ (Real.log (H : ℝ) + 2) ^ 2) :
    let L := Real.log (H : ℝ)
    ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => ¬ k ≤ M_k), ((tauK 2 k : ℝ) / (k : ℝ)) *
      (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) ≤
    13 * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) := by
  intro L
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hLpos : 0 < L := by linarith
  have hper : ∀ k ∈ (Finset.Icc 1 D_hi).filter (fun k => ¬ k ≤ M_k),
      ((tauK 2 k : ℝ) / (k : ℝ)) *
        (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) ≤
      ((tauK 2 k : ℝ) / (k : ℝ)) * (6 * Real.sqrt (H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 8)) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkgt⟩
    have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hc : (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) ≤
        ((D_hi / k : ℕ) : ℝ) := by
      have h1 : ((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card ≤
          (Finset.Ioo 0 (D_hi / k + 1)).card := Finset.card_filter_le _ _
      have h2 : (Finset.Ioo 0 (D_hi / k + 1)).card = D_hi / k := by simp [Nat.card_Ioo]
      exact_mod_cast h2 ▸ h1
    have hd1 : ((D_hi / k : ℕ) : ℝ) ≤ 2 * Real.sqrt (H : ℝ) / (k : ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right hDhi_le hkR.le)
    have hkle : (H : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (k : ℝ) := by
      have : (M_k : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : M_k ≤ k)
      linarith
    have hd2 : 2 * Real.sqrt (H : ℝ) / (k : ℝ) ≤ 6 * Real.sqrt (H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [div_le_div_iff₀ hkR (by positivity)]
      nlinarith [Real.sqrt_nonneg (H : ℝ)]
    exact mul_le_mul_of_nonneg_left (hc.trans (hd1.trans hd2)) (by positivity)
  have hs : ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => ¬ k ≤ M_k), (tauK 2 k : ℝ) / (k : ℝ) ≤ (L + 2) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hsum_div
  have hstep :
      ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => ¬ k ≤ M_k), ((tauK 2 k : ℝ) / (k : ℝ)) *
        (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ) ≤
      (L + 2) ^ 2 * (6 * Real.sqrt (H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 8)) := by
    calc ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => ¬ k ≤ M_k), ((tauK 2 k : ℝ) / (k : ℝ)) *
            (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ)
        ≤ ∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => ¬ k ≤ M_k),
            ((tauK 2 k : ℝ) / (k : ℝ)) * (6 * Real.sqrt (H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 8)) :=
          Finset.sum_le_sum hper
      _ = (∑ k ∈ (Finset.Icc 1 D_hi).filter (fun k => ¬ k ≤ M_k), (tauK 2 k : ℝ) / (k : ℝ)) *
            (6 * Real.sqrt (H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 8)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (L + 2) ^ 2 * (6 * Real.sqrt (H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
  have hstep2 : (L + 2) ^ 2 * (6 * Real.sqrt (H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 8)) ≤
      6 * Real.sqrt (H : ℝ) / L ^ (10 : ℕ) := by
    rw [show (L + 2) ^ 2 * (6 * Real.sqrt (H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 8)) =
      6 * Real.sqrt (H : ℝ) * ((L + 2) ^ 2 / (H : ℝ) ^ ((1 : ℝ) / 8)) by ring]
    rw [show 6 * Real.sqrt (H : ℝ) / L ^ (10 : ℕ) = 6 * Real.sqrt (H : ℝ) * (1 / L ^ (10 : ℕ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hH_extra
  have hL10_ge : L ^ (1 / 2 - ε' / 4) ≤ L ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have h1 : 6 * Real.sqrt (H : ℝ) / L ^ (10 : ℕ) ≤ 6 * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos _) hL10_ge
  have hnn : 0 ≤ Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) := by positivity
  have h6_13 : 6 * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) ≤ 13 * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) := by
    have hdiff : 13 * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) - 6 * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) =
        7 * (Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4)) := by ring
    linarith
  exact (hstep.trans (hstep2.trans h1)).trans h6_13

private lemma sum_wExp_avoid_mid_bound (K H : ℕ) (_hK : 1 ≤ K)
    (ε ε' : ℝ) (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (ht : ExcThresholds 2 K ε ε' H)
    (hH_extra : (Real.log (H : ℝ) + 2) ^ 2 * (Real.log (H : ℝ)) ^ (10 : ℕ) ≤ (H : ℝ) ^ ((1 : ℝ) / 8))
    (hH_quarter : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ))
    (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.range ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hS_lt : S.card < 3 * K) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
    let P₂ := prPS ε' H B S
    ∑ d ∈ (Finset.Icc ⌈Real.sqrt (H : ℝ)⌉₊ ⌊2 * Real.sqrt (H : ℝ)⌋₊).filter (fun d => ∀ q ∈ P₂, ¬ q ∣ d),
        wExp d ≤
      (12 * Real.exp (3 * (K : ℝ) + 4) + 50) * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4) := by
  intro L B P₂
  set D_hi := ⌊2 * Real.sqrt (H : ℝ)⌋₊
  set D_lo := ⌈Real.sqrt (H : ℝ)⌉₊
  set M_k := ⌊(H : ℝ) ^ ((1 : ℝ) / 8)⌋₊
  set r := ⌈10 * Real.log L⌉₊
  have hH4 : 4 ≤ H := ht.hH4
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hllpos : 0 < Real.log L := by linarith [ht.hll40]
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (H : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hHpos.le]; exact_mod_cast hH4
  have hDlo_ge1 : 1 ≤ D_lo := by
    have : (1 : ℝ) ≤ (D_lo : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast this
  have hDhi_ge1 : 1 ≤ D_hi := Nat.le_floor (by norm_num; linarith)
  have hDhi_le : (D_hi : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := Nat.floor_le (by positivity)
  have hMk_ge1 : 1 ≤ M_k := by
    refine Nat.le_floor ?_
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
  have hMk_ge_half : (H : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (M_k : ℝ) := by
    have hH8_ge2 : (2 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 : (Real.log (H : ℝ) + 2) ^ 2 * (Real.log (H : ℝ)) ^ (10 : ℕ) ≥ 2 := by
        have hL100 := ht.hL100
        have : (1 : ℝ) ≤ L ^ (10 : ℕ) := one_le_pow₀ (by linarith)
        nlinarith
      linarith
    have hfl := Nat.sub_one_lt_floor ((H : ℝ) ^ ((1 : ℝ) / 8))
    linarith
  have hstep1 := sum_wExp_avoid_mid_swap D_lo D_hi hDlo_ge1 P₂
  have hP2_prime : ∀ q ∈ P₂, Nat.Prime q := fun q hq => by
    rcases Finset.mem_biUnion.mp hq with ⟨_, _, hqj⟩
    exact (Finset.mem_filter.mp hqj).2.1
  have hP2_harm := prPS_harmonic_bounds_exc hε'0 hε'1 ht S hS_sub hS_lt
  dsimp only at hP2_harm
  set Λ₂ : ℝ := ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ)
  have hΛ₂_nn : 0 ≤ Λ₂ := Finset.sum_nonneg fun q hq => by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hP2_prime q hq).pos
    positivity
  have h5Λ₂ : 5 * Λ₂ ≤ (2 * r : ℝ) := by
    have hr_ge : 10 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
    have hll40 := ht.hll40
    have hP2u := hP2_harm.2
    nlinarith
  have htail₂ : (∑ j ∈ Finset.Ioc (2 * r) P₂.card, Λ₂ ^ j / (j.factorial : ℝ)) ≤ 3 / L ^ (10 : ℕ) :=
    (tail_series_bound Λ₂ r P₂.card hΛ₂_nn h5Λ₂).trans ht.hbrun_tail
  have hP2_card_le : (P₂.card : ℝ) ≤ Real.exp (L / (100 * (2 : ℝ) * Real.log L)) := by
    set z_p := Real.exp (L / (100 * (2 : ℝ) * Real.log L))
    have hsub : P₂ ⊆ Finset.Icc 1 ⌊z_p⌋₊ := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
      have hjB : j < B := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
      rcases Finset.mem_filter.mp hqj with ⟨hIoc, hqP, _⟩
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hjB.le
      have hhi : q ≤ ⌊z_p⌋₊ := (Finset.mem_Ioc.mp hIoc).2.trans
        (Nat.floor_mono (Real.exp_le_exp.mpr (by
          have h1 := ht.hPS_le_zp
          have hu_nn : 0 ≤ L ^ (ε' / 8) := by positivity
          nlinarith)))
      exact Finset.mem_Icc.mpr ⟨hqP.pos, hhi⟩
    have hc : P₂.card ≤ ⌊z_p⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)
  have hrem₂ : 2 * (∑ j ∈ Finset.range (2 * r + 1), (P₂.card : ℝ) ^ j) ≤ (H : ℝ) ^ ((1 : ℝ) / 8) := by
    set z_p := Real.exp (L / (100 * (2 : ℝ) * Real.log L))
    have hbase1 : 1 ≤ 2 * z_p := by
      have := Real.one_le_exp (show 0 ≤ L / (100 * (2 : ℝ) * Real.log L) by positivity)
      dsimp only [z_p]; linarith
    have hsum_le : (∑ j ∈ Finset.range (2 * r + 1), (P₂.card : ℝ) ^ j) ≤
        (2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r) := by
      calc ∑ j ∈ Finset.range (2 * r + 1), (P₂.card : ℝ) ^ j
          ≤ ∑ _j ∈ Finset.range (2 * r + 1), (2 * z_p) ^ (2 * r) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjle : j ≤ 2 * r := by have := Finset.mem_range.mp hj; omega
            exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [hP2_card_le, Real.exp_pos (L / (100 * (2 : ℝ) * Real.log L))]) j).trans
              (pow_le_pow_right₀ hbase1 hjle)
        _ = ((2 * r + 1 : ℕ) : ℝ) * (2 * z_p) ^ (2 * r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r) := by push_cast; ring
    have h2m := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
    have hbr := ht.hbrun_rem
    have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    have h18 : (1 : ℝ) / (4 * (2 : ℝ)) = (1 : ℝ) / 8 := by norm_num
    rw [hcast2, h18] at hbr
    exact h2m.trans hbr
  have hexp₂ : Real.exp (-Λ₂) ≤ Real.exp (3 * (K : ℝ) + 4) / L ^ (1 / 2 - ε' / 4) := by
    calc Real.exp (-Λ₂)
        ≤ Real.exp ((3 * (K : ℝ) + 4) - (1 / 2 - ε' / 4) * Real.log L) :=
          Real.exp_le_exp.mpr (by linarith [hP2_harm.1])
      _ = Real.exp (3 * (K : ℝ) + 4) / Real.exp ((1 / 2 - ε' / 4) * Real.log L) := Real.exp_sub _ _
      _ = Real.exp (3 * (K : ℝ) + 4) / L ^ (1 / 2 - ε' / 4) := by
          rw [Real.rpow_def_of_pos hLpos, mul_comm (1 / 2 - ε' / 4) (Real.log L)]
  have htail_le : 3 / L ^ (10 : ℕ) ≤ 3 / L ^ (1 / 2 - ε' / 4) := by
    refine div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hLpos _) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by norm_num; linarith)
  have hlogDhi : Real.log (D_hi : ℝ) + 1 ≤ L + 2 := by
    have h1 : Real.log (D_hi : ℝ) ≤ Real.log (2 * Real.sqrt (H : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hDhi_ge1) hDhi_le
    have h2 : Real.log (2 * Real.sqrt (H : ℝ)) = Real.log 2 + L / 2 := by
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hHpos).ne', Real.log_sqrt hHpos.le]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hsum_div : ∑ k ∈ Finset.Icc 1 D_hi, (tauK 2 k : ℝ) / (k : ℝ) ≤ (L + 2) ^ 2 := by
    have h1 := sum_tauK2_div_le_sq_log D_hi hDhi_ge1
    have hnn : 0 ≤ Real.log (D_hi : ℝ) + 1 := by
      have : 0 ≤ Real.log (D_hi : ℝ) := Real.log_nonneg (by exact_mod_cast hDhi_ge1)
      linarith
    nlinarith
  have hsplit_k := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D_hi) (fun k => k ≤ M_k)
    (fun k => ((tauK 2 k : ℝ) / (k : ℝ)) *
      (((Finset.Ioo 0 (D_hi / k + 1)).filter (fun m => ∀ q ∈ P₂, ¬ q ∣ m)).card : ℝ))
  have hcomb : Real.exp (-Λ₂) + (∑ j ∈ Finset.Ioc (2 * r) P₂.card, Λ₂ ^ j / (j.factorial : ℝ)) ≤
      (Real.exp (3 * (K : ℝ) + 4) + 3) / L ^ (1 / 2 - ε' / 4) := by
    rw [add_div]; linarith [hexp₂, htail₂, htail_le]
  have hlow_k := sum_wExp_avoid_mid_low_part K H D_hi M_k r ε' hH4 ht.hL100 hε'0 hε'1
    hDhi_le (Nat.floor_le (by positivity)) hH_extra hH_quarter P₂ hP2_prime hcomb hrem₂ hsum_div
  dsimp only at hlow_k
  have hhi_k := sum_wExp_avoid_mid_hi_part H D_hi M_k ε' hH4 ht.hL100 hε'0 hε'1
    hDhi_le hMk_ge_half hH_extra P₂ hsum_div
  dsimp only at hhi_k
  have htot := hstep1.trans (hsplit_k.symm.le.trans (add_le_add hlow_k hhi_k))
  dsimp only [L]
  refine htot.trans_eq ?_
  ring

private lemma exceptional_ford_bound (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ε' := ε / 8
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      ∑ p ∈ (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ ¬ typBlock ε' (2 * K₀) H (H - p)),
        (tauMid H (H - p) : ℝ) ≤
        C * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) := by
  intro ε'
  set K := 2 * K₀
  have hK : 1 ≤ K := by omega
  have hε'0 : 0 < ε' := by dsimp only [ε']; positivity
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  obtain ⟨H₀_exc, hH₀_exc4, hExc⟩ := eventually_exc_thresholds 2 K (by norm_num) hK ε hε0 hε1
  obtain ⟨M_div, hMdiv1, htau_rpow⟩ := tauK_div_rpow_le 2 ((1 : ℝ) / 4) (by norm_num)
  have hlog : Filter.Tendsto (fun H : ℕ => Real.log (H : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_rpow : ∀ α : ℝ, 0 < α → ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ α := by
    intro α hα
    have ht := isLittleO_log_rpow_atTop hα
    filter_upwards [ht.bound (show (0 : ℝ) < 1 by norm_num), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (Real.rpow_nonneg (by linarith) α)] at hx
    exact hx
  have hextra : ∀ᶠ H : ℕ in Filter.atTop,
      (Real.log (H : ℝ) + 2) ^ 2 * (Real.log (H : ℝ)) ^ (10 : ℕ) ≤ (H : ℝ) ^ ((1 : ℝ) / 8) ∧
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ) ∧
      2 * Real.sqrt (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 8) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ) := by
    have hL100 : ∀ᶠ H : ℕ in Filter.atTop, (100 : ℝ) ≤ Real.log (H : ℝ) :=
      hlog.eventually (Filter.eventually_ge_atTop 100)
    have hL100_1 : ∀ᶠ H : ℕ in Filter.atTop, Real.log (H : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) :=
      tendsto_natCast_atTop_atTop.eventually (hlog_rpow (1 / 100) (by norm_num))
    have hH2 : ∀ᶠ H : ℕ in Filter.atTop, (16 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop 16)
    filter_upwards [Filter.eventually_ge_atTop 16, hL100, hL100_1, hH2] with H hH16 hL hLp hH100
    set L := Real.log (H : ℝ)
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have hL12 : L ^ (12 : ℕ) ≤ (H : ℝ) ^ ((12 : ℝ) / 100) := by
      calc L ^ (12 : ℕ) ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ (12 : ℕ) := pow_le_pow_left₀ (by linarith) hLp 12
        _ = (H : ℝ) ^ ((12 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
    have hL10 : L ^ (10 : ℕ) ≤ (H : ℝ) ^ ((10 : ℝ) / 100) := by
      calc L ^ (10 : ℕ) ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ (10 : ℕ) := pow_le_pow_left₀ (by linarith) hLp 10
        _ = (H : ℝ) ^ ((10 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
    refine ⟨?_, ?_, ?_⟩
    · have h2L : (L + 2) ^ 2 ≤ 2 * L ^ (2 : ℕ) := by nlinarith
      calc (L + 2) ^ 2 * L ^ (10 : ℕ)
          ≤ (2 * L ^ (2 : ℕ)) * L ^ (10 : ℕ) := mul_le_mul_of_nonneg_right h2L (by positivity)
        _ = 2 * L ^ (12 : ℕ) := by ring
        _ ≤ (H : ℝ) ^ ((1 : ℝ) / 200) * (H : ℝ) ^ ((12 : ℝ) / 100) := by
            have h2le : (2 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 200) := by
              have hsq : ((H : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 = (H : ℝ) ^ ((1 : ℝ) / 100) := by
                rw [← Real.rpow_natCast ((H : ℝ) ^ _), ← Real.rpow_mul hHpos.le]; norm_num
              nlinarith [Real.rpow_nonneg hHpos.le ((1 : ℝ) / 200)]
            exact mul_le_mul h2le hL12 (by positivity) (by positivity)
        _ = (H : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_add hHpos]; norm_num
    · rw [le_div_iff₀ (by positivity), Real.sqrt_eq_rpow]
      calc (H : ℝ) ^ ((1 : ℝ) / 4) * L ^ (10 : ℕ)
          ≤ (H : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((10 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left hL10 (by positivity)
        _ = (H : ℝ) ^ ((35 : ℝ) / 100) := by rw [← Real.rpow_add hHpos]; norm_num
        _ ≤ (H : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
    · rw [le_div_iff₀ (by positivity), Real.sqrt_eq_rpow]
      calc 2 * (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 8) * L ^ (10 : ℕ)
          ≤ (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 8) *
              (H : ℝ) ^ ((10 : ℝ) / 100) := by gcongr; linarith
        _ = (H : ℝ) ^ ((735 : ℝ) / 1000) := by
            rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]; norm_num
        _ ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
        _ = (H : ℝ) := Real.rpow_one _
  rw [Filter.eventually_atTop] at hextra
  obtain ⟨H₀_ex, hH₀_ex⟩ := hextra
  set C_sieve : ℝ := 400 * (2 : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 6
  set C_d : ℝ := 12 * Real.exp (3 * (K : ℝ) + 4) + 50
  set C_tot : ℝ := M_div + C_sieve * C_d + 1
  refine ⟨C_tot, by positivity, max H₀_exc H₀_ex, le_trans hH₀_exc4 (le_max_left _ _), fun H hH _ => ?_⟩
  have ht : ExcThresholds 2 K ε ε' H := by
    have hraw := hExc H (le_trans (le_max_left _ _) hH)
    have hε'_eq : ε / (2 * ((2 : ℕ) : ℝ) + 4) = ε' := by dsimp only [ε']; norm_num
    rwa [hε'_eq] at hraw
  have hCs_nn : 0 ≤ C_sieve := by dsimp only [C_sieve]; positivity
  have hCd_nn : 0 ≤ C_d := by dsimp only [C_d]; positivity
  obtain ⟨hH_extra, hH_quarter, hH_58⟩ := hH₀_ex H (le_trans (le_max_right _ _) hH)
  set L := Real.log (H : ℝ)
  set B := ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
  set z_p := Real.exp (L / (100 * (2 : ℝ) * Real.log L))
  have hH4 : 4 ≤ H := ht.hH4
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hL1 : 1 ≤ L := by linarith [ht.hL100]
  set E_exc := (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ ¬ typBlock ε' K H (H - p))
  have hsplit_p := Finset.sum_filter_add_sum_filter_not E_exc (fun p => p ≤ ⌊z_p⌋₊)
    (fun p => (tauMid H (H - p) : ℝ))
  have hsmall_p : ∑ p ∈ E_exc.filter (fun p => p ≤ ⌊z_p⌋₊), (tauMid H (H - p) : ℝ) ≤
      M_div * (H : ℝ) / L ^ (10 : ℕ) := by
    have hsub : E_exc.filter (fun p => p ≤ ⌊z_p⌋₊) ⊆ Finset.Icc 1 ⌊z_p⌋₊ := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpE, hpz⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hpE).2.1.pos, hpz⟩
    calc ∑ p ∈ E_exc.filter (fun p => p ≤ ⌊z_p⌋₊), (tauMid H (H - p) : ℝ)
        ≤ ∑ _p ∈ E_exc.filter (fun p => p ≤ ⌊z_p⌋₊), M_div * (H : ℝ) ^ ((1 : ℝ) / 4) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpH : p < H := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
          have h1 : (tauMid H (H - p) : ℝ) ≤ (tauK 2 (H - p) : ℝ) := by exact_mod_cast tauMid_le_tauK2 H (H - p)
          have h2 := htau_rpow (H - p) (by omega)
          have h3 : ((H - p : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le H p) (by norm_num)
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      _ = ((E_exc.filter (fun p => p ≤ ⌊z_p⌋₊)).card : ℝ) * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) ^ ((1 : ℝ) / 4) * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4)) := by
          have hc : ((E_exc.filter (fun p => p ≤ ⌊z_p⌋₊)).card : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
            have h1 : (E_exc.filter (fun p => p ≤ ⌊z_p⌋₊)).card ≤ ⌊z_p⌋₊ :=
              (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
            exact ((Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.exp_pos _).le)).trans ht.hzp_le_H14
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = M_div * (H : ℝ) ^ ((1 : ℝ) / 2) := by
          have h1 : (H : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) = (H : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hHpos]; norm_num
          calc (H : ℝ) ^ ((1 : ℝ) / 4) * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4))
              = M_div * ((H : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4)) := by ring
            _ = M_div * (H : ℝ) ^ ((1 : ℝ) / 2) := by rw [h1]
      _ ≤ M_div * ((H : ℝ) / L ^ (10 : ℕ)) := mul_le_mul_of_nonneg_left ht.hH_half_le (by positivity)
      _ = M_div * (H : ℝ) / L ^ (10 : ℕ) := by ring
  set AllS := (Finset.range B).powerset.filter (fun S => S.card < 3 * K)
  have hhi_p :
      ∑ p ∈ E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊), (tauMid H (H - p) : ℝ) ≤
      ∑ S ∈ AllS,
        ∑ d ∈ (Finset.Icc ⌈Real.sqrt (H : ℝ)⌉₊ ⌊2 * Real.sqrt (H : ℝ)⌋₊).filter
            (fun d => ∀ q ∈ prPS ε' H B S, ¬ q ∣ d),
          (((Finset.Ioo 0 ((H - 1) / d + 1)).filter (fun m =>
              ∀ q ∈ (Finset.Icc 1 ⌊z_p⌋₊).filter (fun q => Nat.Prime q ∧ ¬ q ∣ d),
                ¬ (q ∣ (H - d * m) ∨ (q ∈ prPS ε' H B S ∧ q ∣ m)))).card : ℝ) := by
    have h1 : ∑ p ∈ E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊), (tauMid H (H - p) : ℝ) ≤
        ∑ S ∈ AllS, ∑ p ∈ (E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊)).filter
            (fun p => ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p)),
          (tauMid H (H - p) : ℝ) := by
      have hcomm : ∑ S ∈ AllS, ∑ p ∈ (E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊)).filter
            (fun p => ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p)), (tauMid H (H - p) : ℝ) =
          ∑ p ∈ E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊),
            ((AllS.filter (fun S => ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p))).card : ℝ) *
              (tauMid H (H - p) : ℝ) := by
        calc ∑ S ∈ AllS, ∑ p ∈ (E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊)).filter
              (fun p => ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p)), (tauMid H (H - p) : ℝ)
            = ∑ S ∈ AllS, ∑ p ∈ E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊),
                if ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p) then (tauMid H (H - p) : ℝ) else 0 :=
              Finset.sum_congr rfl fun S _ => Finset.sum_filter _ _
          _ = ∑ p ∈ E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊), ∑ S ∈ AllS,
                if ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p) then (tauMid H (H - p) : ℝ) else 0 :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hcomm]
      refine Finset.sum_le_sum fun p hp => ?_
      have hnot_typ : ¬ typBlock ε' K H (H - p) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      let S_p := (Finset.range B).filter (fun j => hitBlock ε' H j (H - p))
      have hSp_in : S_p ∈ AllS.filter (fun S => ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩, ?_⟩
        · unfold typBlock at hnot_typ
          change ¬ 3 * K ≤ S_p.card at hnot_typ
          omega
        · intro q hq hqdvd
          rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
          rcases Finset.mem_sdiff.mp hj with ⟨hjB, hjnotS⟩
          have hhit : hitBlock ε' H j (H - p) := by
            rcases Finset.mem_filter.mp hqj with ⟨hIoc, hqP, hqH⟩
            rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
            exact ⟨q, hqP, hqH, (Nat.floor_lt (Real.exp_pos _).le).mp hlo,
              (Nat.le_floor_iff (Real.exp_pos _).le).mp hhi, hqdvd⟩
          exact hjnotS (Finset.mem_filter.mpr ⟨hjB, hhit⟩)
      have hcard1 : (1 : ℝ) ≤ ((AllS.filter (fun S => ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p))).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨S_p, hSp_in⟩
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hcard1
    refine h1.trans (Finset.sum_le_sum fun S _ => ?_)
    set E_S := (E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊)).filter (fun p => ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p))
    set D_mid := (Finset.Icc ⌈Real.sqrt (H : ℝ)⌉₊ ⌊2 * Real.sqrt (H : ℝ)⌋₊).filter
      (fun d => ∀ q ∈ prPS ε' H B S, ¬ q ∣ d)
    have hexpand : ∑ p ∈ E_S, (tauMid H (H - p) : ℝ) =
        ∑ d ∈ D_mid, ((E_S.filter (fun p => d ∣ (H - p))).card : ℝ) := by
      have hterm : ∀ p ∈ E_S, (tauMid H (H - p) : ℝ) =
          ∑ d ∈ D_mid, if d ∣ (H - p) then (1 : ℝ) else 0 := by
        intro p hp
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        unfold tauMid
        refine congrArg (fun s : Finset ℕ => (s.card : ℝ)) ?_
        ext d
        simp only [D_mid, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        have hpI := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        have hpH : p < H := (Finset.mem_Ioo.mp hpI).2
        have hav : ∀ q ∈ prPS ε' H B S, ¬ q ∣ (H - p) := (Finset.mem_filter.mp hp).2
        constructor
        · rintro ⟨⟨hdvd, _⟩, hlo, hhi⟩
          exact ⟨⟨⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩, fun q hq hqd => hav q hq (dvd_trans hqd hdvd)⟩, hdvd⟩
        · rintro ⟨⟨⟨hlo, hhi⟩, _⟩, hdvd⟩
          exact ⟨⟨hdvd, by omega⟩, (Nat.ceil_le.mp hlo), (Nat.le_floor_iff (by positivity)).mp hhi⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hexpand]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : 0 < d := by
      have hdlo : ⌈Real.sqrt (H : ℝ)⌉₊ ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hsq2 : (2 : ℝ) ≤ Real.sqrt (H : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hHpos.le]; exact_mod_cast hH4
      have h1 : (1 : ℝ) ≤ (⌈Real.sqrt (H : ℝ)⌉₊ : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
      have h2 : 1 ≤ ⌈Real.sqrt (H : ℝ)⌉₊ := by exact_mod_cast h1
      omega
    have hcard_le : (E_S.filter (fun p => d ∣ (H - p))).card ≤
        ((Finset.Ioo 0 ((H - 1) / d + 1)).filter (fun m =>
          ∀ q ∈ (Finset.Icc 1 ⌊z_p⌋₊).filter (fun q => Nat.Prime q ∧ ¬ q ∣ d),
            ¬ (q ∣ (H - d * m) ∨ (q ∈ prPS ε' H B S ∧ q ∣ m)))).card := by
      refine Finset.card_le_card_of_injOn (fun p => (H - p) / d) ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpES, hdp⟩
        rcases Finset.mem_filter.mp hpES with ⟨hpEgt, hav⟩
        rcases Finset.mem_filter.mp hpEgt with ⟨hpE, hp_gtz⟩
        rcases Finset.mem_filter.mp hpE with ⟨hpI, hpr, _⟩
        rcases Finset.mem_Ioo.mp hpI with ⟨hp1, hpH⟩
        have hdm : d * ((H - p) / d) = H - p := Nat.mul_div_cancel' hdp
        have hHsub : H - d * ((H - p) / d) = p := by omega
        have hmpos : 0 < (H - p) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdp) hd_pos
        have hmle : (H - p) / d ≤ (H - 1) / d := Nat.div_le_div_right (by omega)
        dsimp only
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hmpos, by omega⟩, fun q hq hor => ?_⟩
        rcases Finset.mem_filter.mp hq with ⟨hqI, hqP, _⟩
        rcases hor with hq_div_p | ⟨hqP2, hq_div_m⟩
        · rw [hHsub] at hq_div_p
          have hqp := (Nat.prime_dvd_prime_iff_eq hqP hpr).mp hq_div_p
          have hqz : q ≤ ⌊z_p⌋₊ := (Finset.mem_Icc.mp hqI).2
          exact hp_gtz (hqp ▸ hqz)
        · exact hav q hqP2 (dvd_trans hq_div_m (Nat.div_dvd_of_dvd hdp))
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hp₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hp₂).2
        have hp1H : p₁ < H := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1).2
        have hp2H : p₂ < H := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).1).1).2
        have hsub : H - p₁ = H - p₂ := by rw [← h1, ← h2, heq]
        omega
    exact_mod_cast hcard_le
  have hper_S : ∀ S ∈ AllS,
      (∑ d ∈ (Finset.Icc ⌈Real.sqrt (H : ℝ)⌉₊ ⌊2 * Real.sqrt (H : ℝ)⌋₊).filter
          (fun d => ∀ q ∈ prPS ε' H B S, ¬ q ∣ d),
        (((Finset.Ioo 0 ((H - 1) / d + 1)).filter (fun m =>
            ∀ q ∈ (Finset.Icc 1 ⌊z_p⌋₊).filter (fun q => Nat.Prime q ∧ ¬ q ∣ d),
              ¬ (q ∣ (H - d * m) ∨ (q ∈ prPS ε' H B S ∧ q ∣ m)))).card : ℝ)) ≤
      C_sieve * C_d * (H : ℝ) * (Real.log L / (L * L ^ (1 - ε' / 2))) +
        (H : ℝ) / L ^ (10 : ℕ) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hSlt⟩
    have hSsub : S ⊆ Finset.range B := Finset.mem_powerset.mp hSpow
    set D_mid := (Finset.Icc ⌈Real.sqrt (H : ℝ)⌉₊ ⌊2 * Real.sqrt (H : ℝ)⌋₊).filter
      (fun d => ∀ q ∈ prPS ε' H B S, ¬ q ∣ d)
    have hsqrt_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
    have hDmid_card : (D_mid.card : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
      have h1 : D_mid.card ≤ (Finset.Icc ⌈Real.sqrt (H : ℝ)⌉₊ ⌊2 * Real.sqrt (H : ℝ)⌋₊).card :=
        Finset.card_filter_le _ _
      have h2 : (Finset.Icc ⌈Real.sqrt (H : ℝ)⌉₊ ⌊2 * Real.sqrt (H : ℝ)⌋₊).card ≤ ⌊2 * Real.sqrt (H : ℝ)⌋₊ := by
        rw [Nat.card_Icc]
        have hsq2 : (2 : ℝ) ≤ Real.sqrt (H : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hHpos.le]; exact_mod_cast hH4
        have h1' : (1 : ℝ) ≤ (⌈Real.sqrt (H : ℝ)⌉₊ : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
        have h2' : 1 ≤ ⌈Real.sqrt (H : ℝ)⌉₊ := by exact_mod_cast h1'
        omega
      exact (Nat.cast_le.mpr (h1.trans h2)).trans (Nat.floor_le (by positivity))
    have hper_d : ∀ d ∈ D_mid,
        (((Finset.Ioo 0 ((H - 1) / d + 1)).filter (fun m =>
            ∀ q ∈ (Finset.Icc 1 ⌊z_p⌋₊).filter (fun q => Nat.Prime q ∧ ¬ q ∣ d),
              ¬ (q ∣ (H - d * m) ∨ (q ∈ prPS ε' H B S ∧ q ∣ m)))).card : ℝ) ≤
        C_sieve * (H : ℝ) * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) * (wExp d / Real.sqrt (H : ℝ)) +
          (H : ℝ) ^ ((1 : ℝ) / 8) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdav⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hdlo, hdhi⟩
      have hd_ge_sqrt : Real.sqrt (H : ℝ) ≤ (d : ℝ) := Nat.ceil_le.mp hdlo
      have hd_pos : 1 ≤ d := by
        have hsq2 : (2 : ℝ) ≤ Real.sqrt (H : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hHpos.le]; exact_mod_cast hH4
        exact_mod_cast (by linarith : (1 : ℝ) ≤ (d : ℝ))
      have hd_le_H : d ≤ H := by
        have h1 : (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := (Nat.cast_le.mpr hdhi).trans (Nat.floor_le (by positivity))
        have h2 : 2 * Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
          have hsq2 : (2 : ℝ) ≤ Real.sqrt (H : ℝ) := by
            rw [Real.le_sqrt (by norm_num) hHpos.le]; exact_mod_cast hH4
          nlinarith [Real.mul_self_sqrt hHpos.le]
        exact_mod_cast h1.trans h2
      have hsb := sieveSet_exc_card_bound 2 K H d (by norm_num) ε ε' hε'0 hε'1 ht S hSsub hSlt hd_pos hd_le_H hdav
      dsimp only at hsb
      have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      have h18 : (1 : ℝ) / (4 * (2 : ℝ)) = (1 : ℝ) / 8 := by norm_num
      rw [hcast2, h18] at hsb
      have hwdiv : wExp d / (d : ℝ) ≤ wExp d / Real.sqrt (H : ℝ) :=
        div_le_div_of_nonneg_left (wExp_pos d).le hsqrt_pos hd_ge_sqrt
      have hll_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hmul := mul_le_mul_of_nonneg_left hwdiv (show 0 ≤ C_sieve * (H : ℝ) *
        (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) by positivity)
      exact hsb.trans (add_le_add hmul le_rfl)
    have hw_sum := sum_wExp_avoid_mid_bound K H hK ε ε' hε'0 hε'1 ht hH_extra hH_quarter S hSsub hSlt
    dsimp only at hw_sum
    have hll_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
    calc ∑ d ∈ D_mid, _
        ≤ ∑ d ∈ D_mid, (C_sieve * (H : ℝ) * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) *
            (wExp d / Real.sqrt (H : ℝ)) + (H : ℝ) ^ ((1 : ℝ) / 8)) := Finset.sum_le_sum hper_d
      _ = (C_sieve * (H : ℝ) * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) / Real.sqrt (H : ℝ)) *
            (∑ d ∈ D_mid, wExp d) + (D_mid.card : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (C_sieve * (H : ℝ) * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) / Real.sqrt (H : ℝ)) *
            (C_d * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4)) +
          (2 * Real.sqrt (H : ℝ)) * (H : ℝ) ^ ((1 : ℝ) / 8) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hw_sum (by positivity))
            (mul_le_mul_of_nonneg_right hDmid_card (by positivity))
      _ ≤ C_sieve * C_d * (H : ℝ) * (Real.log L / (L * L ^ (1 - ε' / 2))) +
            (H : ℝ) / L ^ (10 : ℕ) := by
          have hpow : L ^ (1 / 2 - ε' / 4) * L ^ (1 / 2 - ε' / 4) = L ^ (1 - ε' / 2) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
          have hmain : (C_sieve * (H : ℝ) * (Real.log L / (L * L ^ (1 / 2 - ε' / 4))) / Real.sqrt (H : ℝ)) *
              (C_d * Real.sqrt (H : ℝ) / L ^ (1 / 2 - ε' / 4)) =
              C_sieve * C_d * (H : ℝ) * (Real.log L / (L * L ^ (1 - ε' / 2))) := by
            rw [← hpow]
            field_simp [hsqrt_pos.ne', hLpos.ne', (Real.rpow_pos_of_pos hLpos _).ne']
          rw [hmain]
          linarith [hH_58]
  have hAllS_card : (AllS.card : ℝ) ≤ L ^ (ε' / 8) := by
    have h1 := card_subsets_lt B (3 * K)
    have h2 : (AllS.card : ℝ) ≤ (3 * (K : ℝ)) * ((B : ℝ) + 1) ^ (3 * K) := by
      have : (AllS.card : ℝ) ≤ ((3 * K * (B + 1) ^ (3 * K) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; exact this
    exact h2.trans (by simpa [B] using ht.hsub_cnt)
  have hhi_tot :
      ∑ p ∈ E_exc.filter (fun p => ¬ p ≤ ⌊z_p⌋₊), (tauMid H (H - p) : ℝ) ≤
      (C_sieve * C_d + 1) * (H : ℝ) / L ^ (2 - ε) := by
    have hll_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hsum1 := hhi_p.trans (Finset.sum_le_sum hper_S)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hbound1 := hsum1.trans (mul_le_mul_of_nonneg_right hAllS_card (by positivity))
    have hpow_comb : L ^ (ε' / 8) * (Real.log L / (L * L ^ (1 - ε' / 2))) ≤ 1 / L ^ (2 - ε) := by
      have hll_le : Real.log L ≤ L ^ (ε / 2) := ht.hlogL_le
      have hnum : L ^ (ε' / 8) * Real.log L ≤ L ^ (ε' / 8 + ε / 2) := by
        rw [Real.rpow_add hLpos]
        exact mul_le_mul_of_nonneg_left hll_le (by positivity)
      have hden : L * L ^ (1 - ε' / 2) = L ^ (2 - ε' / 2) := by
        rw [← Real.rpow_one_add' hLpos.le (by linarith)]; congr 1; ring
      rw [mul_div_assoc', hden, div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _),
        one_mul]
      calc L ^ (ε' / 8) * Real.log L * L ^ (2 - ε)
          ≤ L ^ (ε' / 8 + ε / 2) * L ^ (2 - ε) := mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = L ^ (2 - ε / 2 + ε' / 8) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        _ ≤ L ^ (2 - ε' / 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [ε']; linarith)
    have hpow_tail : L ^ (ε' / 8) * ((H : ℝ) / L ^ (10 : ℕ)) ≤ (H : ℝ) / L ^ (2 - ε) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hLpos _)]
      have h1 : L ^ (ε' / 8) * L ^ (2 - ε) ≤ L ^ (10 : ℕ) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [ε']; norm_num; linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hHpos.le
      nlinarith
    have h1 : L ^ (ε' / 8) * (C_sieve * C_d * (H : ℝ) * (Real.log L / (L * L ^ (1 - ε' / 2)))) ≤
        C_sieve * C_d * (H : ℝ) / L ^ (2 - ε) := by
      have hrew : L ^ (ε' / 8) * (C_sieve * C_d * (H : ℝ) * (Real.log L / (L * L ^ (1 - ε' / 2)))) =
          C_sieve * C_d * (H : ℝ) * (L ^ (ε' / 8) * (Real.log L / (L * L ^ (1 - ε' / 2)))) := by ring
      have hrew2 : C_sieve * C_d * (H : ℝ) / L ^ (2 - ε) =
          C_sieve * C_d * (H : ℝ) * (1 / L ^ (2 - ε)) := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    have halg : C_sieve * C_d * (H : ℝ) / L ^ (2 - ε) + (H : ℝ) / L ^ (2 - ε) =
        (C_sieve * C_d + 1) * (H : ℝ) / L ^ (2 - ε) := by ring
    linarith [hbound1, h1, hpow_tail, halg]
  have hsmall_le : M_div * (H : ℝ) / L ^ (10 : ℕ) ≤ M_div * (H : ℝ) / L ^ (2 - ε) := by
    refine div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos _) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num; linarith)
  rw [← hsplit_p]
  have halg : M_div * (H : ℝ) / L ^ (2 - ε) + (C_sieve * C_d + 1) * (H : ℝ) / L ^ (2 - ε) =
      C_tot * (H : ℝ) / L ^ (2 - ε) := by simp only [C_tot]; ring
  linarith [hsmall_p, hsmall_le, hhi_tot, halg]

/-! ## Section 3A: GRH AP Cancellation for muK & gMid -/

private lemma q7f_half_of_GRH (hGRH : GRHProp) : GoldbachQuasiRh.q7f (1 / 2) := by
  intro Q _ χ z _ h0 h1 hz
  exact (hGRH Q χ z h0 h1 hz).le


private lemma tauK_le_of_dvd {k d n : ℕ} (hk : 1 ≤ k) (hdn : d ∣ n) (hn : 1 ≤ n) :
    tauK k d ≤ tauK k n := by
  induction k, hk using Nat.le_induction generalizing d n with
  | base =>
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn
    rw [tauK_one d, tauK_one n]
    simp [show d ≠ 0 by omega, show n ≠ 0 by omega]
  | succ m hm ih =>
    rw [tauK_succ, tauK_succ]
    calc ∑ e ∈ d.divisors, tauK m (d / e)
        ≤ ∑ e ∈ d.divisors, tauK m (n / e) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hed : e ∣ d := (Nat.mem_divisors.mp he).1
          have hen : e ∣ n := dvd_trans hed hdn
          have hdiv : d / e ∣ n / e := Nat.div_dvd_div hed hdn
          have hne_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd hn hen) (Nat.pos_of_dvd_of_pos hen hn)
          exact ih hdiv hne_pos
      _ ≤ ∑ e ∈ n.divisors, tauK m (n / e) :=
          Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd (by omega) hdn)

private lemma lseries_summable_char_muK {M : ℕ} [NeZero M] (v : DirichletCharacter ℂ M)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => v (n : ZMod M) * (muK k n : ℂ)) s := by
  set δ : ℝ := (s.re - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨C, hC1, htau⟩ := tauK_div_rpow_le k δ hδ
  have hsum_ref : Summable (fun n : ℕ => C * ((n : ℝ) ^ (1 + δ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left C
  unfold LSeriesSummable
  refine Summable.of_norm_bounded hsum_ref fun n => ?_
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte]; positivity
  · simp only [hn, ↓reduceIte]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnorm : ‖v (n : ZMod M) * (muK k n : ℂ)‖ ≤ C * (n : ℝ) ^ δ := by
      rw [norm_mul]
      have h1 : ‖v (n : ZMod M)‖ ≤ 1 := v.norm_le_one _
      have h2 : ‖(muK k n : ℂ)‖ ≤ (tauK k n : ℝ) := by
        rw [Complex.norm_intCast]
        exact_mod_cast abs_muK_le_tauK k n
      calc ‖v (n : ZMod M)‖ * ‖(muK k n : ℂ)‖
          ≤ 1 * (tauK k n : ℝ) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = (tauK k n : ℝ) := one_mul _
        _ ≤ C * (n : ℝ) ^ δ := htau n hn1
    have hpow : (n : ℝ) ^ s.re = (n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ) := by
      rw [← Real.rpow_add hnR]; congr 1; dsimp only [δ]; ring
    calc ‖v (n : ZMod M) * (muK k n : ℂ)‖ / (n : ℝ) ^ s.re
        ≤ (C * (n : ℝ) ^ δ) / ((n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ)) := by
          rw [← hpow]; exact div_le_div_of_nonneg_right hnorm (by positivity)
      _ = C * ((n : ℝ) ^ (1 + δ))⁻¹ := by
          have h1 : (n : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hnR δ).ne'
          have h2 : (n : ℝ) ^ (1 + δ) ≠ 0 := (Real.rpow_pos_of_pos hnR (1 + δ)).ne'
          field_simp [h1, h2]

private lemma lseries_char_muK_eq_qph_pow {M : ℕ} [NeZero M] (v : DirichletCharacter ℂ M)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => v (n : ZMod M) * (muK k n : ℂ)) s = (GoldbachQuasiRh.qph v s) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    unfold LSeries
    rw [tsum_eq_single 1]
    · simp [muK_zero]
    · intro n hn
      by_cases h0 : n = 0
      · subst h0; simp
      · simp [LSeries.term_of_ne_zero h0, muK_zero, hn]
  | succ k ih =>
    rw [pow_succ', ← ih, GoldbachQuasiRh.qkl v hs]
    have hf : LSeriesSummable (fun n => v (n : ZMod M) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s := by
      have h1 := lseries_summable_char_muK v 1 hs
      refine h1.congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · have hm1 : muK 1 n = ArithmeticFunction.moebius n := by
          rw [muK_succ]
          have hsum : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * muK 0 (n / d) =
              (ArithmeticFunction.moebius n : ℤ) := by
            rw [Finset.sum_eq_single n]
            · rw [Nat.div_self (Nat.pos_of_ne_zero hn), muK_zero]; simp
            · intro d hd hdn
              have hne : n / d ≠ 1 := by
                intro h1
                have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
                have : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
                rw [h1, mul_one] at this; exact hdn this.symm
              simp [muK_zero, hne]
            · intro h; exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩) h
          exact hsum
        simp [LSeries.term_of_ne_zero hn, hm1]
    have hg : LSeriesSummable (fun n => v (n : ZMod M) * (muK k n : ℂ)) s :=
      lseries_summable_char_muK v k hs
    rw [← LSeries_convolution' hf hg]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      congr 1
      rw [LSeries.convolution_def]
      dsimp only
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
        (v (a : ZMod M) * ((ArithmeticFunction.moebius a : ℤ) : ℂ)) * (v (b : ZMod M) * (muK k b : ℂ)))]
      rw [muK_succ, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hv : v (n : ZMod M) = v (d : ZMod M) * v ((n / d : ℕ) : ZMod M) := by
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, map_mul]
      rw [hv, Int.cast_mul]
      ring

private lemma sum_inv_rpow_le (X : ℕ) {α : ℝ} (hα : (3 : ℝ) / 2 ≤ α) :
    ∑ n ∈ Finset.Icc 1 X, ((n : ℝ) ^ α)⁻¹ ≤ 3 := by
  have hle_32 : ∑ n ∈ Finset.Icc 1 X, ((n : ℝ) ^ α)⁻¹ ≤
      ∑ n ∈ Finset.Icc 1 X, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 hα)
  refine hle_32.trans ?_
  induction X with
  | zero => simp
  | succ m _ =>
    rcases m with _ | m
    · simp
    · have hsplit : ∑ n ∈ Finset.Icc 1 (m + 2), ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ =
          1 + ∑ n ∈ Finset.Icc 2 (m + 2), ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        have hIcc : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]; simp
      rw [hsplit]
      have hterm : ∀ n ∈ Finset.Icc 2 (m + 2),
          ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤ 2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hs1 : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnm1_pos
        have hs2 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hsub_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hs_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by linarith)
        have hdiff_id : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
            1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
          have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
          have hsq : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
            have h1 := Real.mul_self_sqrt hn_pos.le
            have h2 := Real.mul_self_sqrt hnm1_pos.le
            nlinarith
          field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
          linarith
        have hden_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
          have hpow32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
          rw [hpow32]
          have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
            calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)
                ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hs_le hs2.le
              _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          have h2 : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
          calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))
              ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := mul_le_mul h1 h2 (by positivity) hn_pos.le
            _ = 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        rw [hdiff_id, ← one_div]
        have hmul_div : 2 * (1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)))) =
            2 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by ring
        rw [hmul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have htele : ∀ t : ℕ, 1 ≤ t →
          ∑ n ∈ Finset.Icc 2 (t + 1), (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
            1 - 1 / Real.sqrt ((t + 1 : ℕ) : ℝ) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => simp
        | succ j hj ihj =>
          have hIcc : Finset.Icc 2 (j + 1 + 1) = insert (j + 2) (Finset.Icc 2 (j + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ihj]
          have : j + 2 - 1 = j + 1 := by omega
          rw [this]; ring
      have hsum_le := (Finset.sum_le_sum hterm).trans_eq (by
        rw [← Finset.mul_sum, htele (m + 1) (by omega)])
      have hsqrt_nn : 0 ≤ 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by positivity
      linarith

private lemma norm_qph_le_three_of_two_le_re {M : ℕ} [NeZero M] (v : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 2 ≤ s.re) : ‖GoldbachQuasiRh.qph v s‖ ≤ 3 := by
  rw [GoldbachQuasiRh.qkl v (by linarith)]
  unfold LSeries
  have hsum_ref : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    refine (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).of_nonneg_of_le
      (fun n => by split_ifs <;> positivity) (fun n => by
        split_ifs
        · exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        · exact le_refl _)
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (fun n => v (n : ZMod M) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
      if n = 0 then (0 : ℝ) else ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hnum : ‖v (n : ZMod M) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_intCast]
        have h1 := v.norm_le_one (n : ZMod M)
        have h2 : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
          by_cases hsf : Squarefree n
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
        exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc ‖v (n : ZMod M) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ / (n : ℝ) ^ s.re
          ≤ 1 / (n : ℝ) ^ s.re := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
        _ = ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := one_div _
  have hnorm_le : ‖∑' n : ℕ, LSeries.term (fun n => v (n : ZMod M) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
      ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    (norm_tsum_le_tsum_norm (hsum_ref.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)).trans
      (Summable.tsum_le_tsum hterm_le (hsum_ref.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hsum_ref)
  refine hnorm_le.trans ?_
  refine le_of_tendsto' hsum_ref.hasSum.tendsto_sum_nat fun N => ?_
  rcases N with _ | N
  · simp
  · have hsplit : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) =
        ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [hn0]
    rw [hsplit]
    exact sum_inv_rpow_le N (le_refl _)

private lemma abel_summation_rpow_complex (a : ℕ → ℂ) (X : ℕ) (δ B : ℝ)
    (hδ : 0 ≤ δ) (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Finset.Icc 1 X, ‖∑ n ∈ Finset.Icc 1 t, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc 1 X, a n * ((n : ℂ) ^ (δ : ℂ))‖ ≤ 2 * B * ((X : ℝ) + 1) ^ δ := by
  let S : ℕ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 t, a n
  have hparts : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Icc 1 m, a n * ((n : ℂ) ^ (δ : ℂ)) =
        S m * ((m : ℂ) ^ (δ : ℂ)) -
          ∑ t ∈ Finset.Icc 1 (m - 1), S t * ((((t + 1 : ℕ) : ℂ) ^ (δ : ℂ)) - ((t : ℂ) ^ (δ : ℂ))) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [S]
    | succ j hj ihj =>
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hSj1 : S (j + 1) = S j + a (j + 1) := by
        dsimp only [S]; rw [hIcc, Finset.sum_insert (by simp), add_comm]
      rw [hIcc, Finset.sum_insert (by simp), ihj, Nat.add_sub_cancel, hIcc2,
        Finset.sum_insert (by simp; omega), hSj1]
      ring
  rcases Nat.eq_zero_or_pos X with rfl | hXpos
  · simp; positivity
  · rw [hparts X hXpos]
    have hnorm_X : ‖S X * ((X : ℂ) ^ (δ : ℂ))‖ ≤ B * (X : ℝ) ^ δ := by
      rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg X),
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) δ)]
      exact mul_le_mul_of_nonneg_right (hB X (Finset.mem_Icc.mpr ⟨hXpos, le_refl X⟩))
        (Real.rpow_nonneg (Nat.cast_nonneg X) δ)
    have hnorm_sum : ‖∑ t ∈ Finset.Icc 1 (X - 1), S t * ((((t + 1 : ℕ) : ℂ) ^ (δ : ℂ)) - ((t : ℂ) ^ (δ : ℂ)))‖ ≤
        B * (X : ℝ) ^ δ := by
      calc ‖∑ t ∈ Finset.Icc 1 (X - 1), S t * ((((t + 1 : ℕ) : ℂ) ^ (δ : ℂ)) - ((t : ℂ) ^ (δ : ℂ)))‖
          ≤ ∑ t ∈ Finset.Icc 1 (X - 1), ‖S t * ((((t + 1 : ℕ) : ℂ) ^ (δ : ℂ)) - ((t : ℂ) ^ (δ : ℂ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.Icc 1 (X - 1), B * ((((t + 1 : ℕ) : ℝ) ^ δ) - ((t : ℝ) ^ δ)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_le : t ≤ X := by have := (Finset.mem_Icc.mp ht).2; omega
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
            rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_cpow (Nat.cast_nonneg _),
              ← Complex.ofReal_sub, Complex.norm_real]
            have hdiff_nn : 0 ≤ (((t + 1 : ℕ) : ℝ) ^ δ) - ((t : ℝ) ^ δ) := by
              have hle : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
              linarith [Real.rpow_le_rpow (Nat.cast_nonneg t) hle hδ]
            rw [Real.norm_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hB t (Finset.mem_Icc.mpr ⟨ht1, ht_le⟩)) hdiff_nn
        _ = B * ∑ t ∈ Finset.Icc 1 (X - 1), ((((t + 1 : ℕ) : ℝ) ^ δ) - ((t : ℝ) ^ δ)) := by
            rw [← Finset.mul_sum]
        _ ≤ B * (X : ℝ) ^ δ := by
            have htele : ∀ m : ℕ, 1 ≤ m →
                ∑ t ∈ Finset.Icc 1 (m - 1), ((((t + 1 : ℕ) : ℝ) ^ δ) - ((t : ℝ) ^ δ)) = (m : ℝ) ^ δ - 1 := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ j hj ihj =>
                have hIcc : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert (by simp; omega), ihj]; ring
            rw [htele X hXpos]
            exact mul_le_mul_of_nonneg_left (by linarith) hB0
    have hX_le : (X : ℝ) ^ δ ≤ ((X : ℝ) + 1) ^ δ :=
      Real.rpow_le_rpow (Nat.cast_nonneg X) (by linarith) hδ
    calc ‖S X * ((X : ℂ) ^ (δ : ℂ)) -
            ∑ t ∈ Finset.Icc 1 (X - 1), S t * ((((t + 1 : ℕ) : ℂ) ^ (δ : ℂ)) - ((t : ℂ) ^ (δ : ℂ)))‖
        ≤ ‖S X * ((X : ℂ) ^ (δ : ℂ))‖ +
            ‖∑ t ∈ Finset.Icc 1 (X - 1), S t * ((((t + 1 : ℕ) : ℂ) ^ (δ : ℂ)) - ((t : ℂ) ^ (δ : ℂ)))‖ :=
          norm_sub_le _ _
      _ ≤ B * (X : ℝ) ^ δ + B * (X : ℝ) ^ δ := add_le_add hnorm_X hnorm_sum
      _ = 2 * B * (X : ℝ) ^ δ := by ring
      _ ≤ 2 * B * ((X : ℝ) + 1) ^ δ := mul_le_mul_of_nonneg_left hX_le (by positivity)

private lemma muK_char_sum_coprime_bound (hGRH : GRHProp) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q E X : ℕ) [NeZero q] [NeZero E],
      ∀ (χ : DirichletCharacter ℂ q),
        ‖∑ n ∈ Finset.Icc 1 X, χ (n : ZMod q) * (if n.Coprime E then (1 : ℂ) else 0) * (muK k n : ℂ)‖ ≤
          C * ((q : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
  have hq7f := q7f_half_of_GRH hGRH
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set δ : ℝ := 1 / 100
  set l : ℝ := 1 / 1000
  obtain ⟨M_div, hM_div1, htau_δ⟩ := tauK_div_rpow_le k δ (by dsimp only [δ]; norm_num)
  obtain ⟨C_inv, hC_inv_pos, hqpv⟩ :=
    GoldbachQuasiRh.qpv (Θ := 1 / 2) (eps := l / (k : ℝ)) (by norm_num) (by norm_num) hq7f (by dsimp only [l]; positivity)
  obtain ⟨D_p, hDp_pos, hqcz⟩ :=
    GoldbachQuasiRh.qcz (v1 := 49 / 100) (i := 3 / 4) (l := l)
      (by norm_num) (by norm_num) (by norm_num) (by dsimp only [l]; norm_num) (by dsimp only [l]; norm_num)
  set C_base : ℝ := max C_inv 3
  set C₁ : ℝ := max 1 (M_div + D_p * C_base ^ k)
  refine ⟨2 * C₁, by have : 1 ≤ C₁ := le_max_left _ _; linarith, ?_⟩
  intro q E X _ _ χ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E)
  have hqE1 : (1 : ℝ) ≤ (q : ℝ) * (E : ℝ) := by nlinarith
  have : NeZero (q * E) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne E)⟩
  let v : DirichletCharacter ℂ (q * E) := χ.changeLevel (dvd_mul_right q E)
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else v (n : ZMod (q * E)) * (muK k n : ℂ) * ((n : ℂ) ^ (-(δ : ℂ)))
  let F : ℂ → ℂ := fun z => (GoldbachQuasiRh.qph v (z + (δ : ℂ))) ^ k
  have hS_bound : ∀ t ∈ Finset.Icc 1 X,
      ‖∑ n ∈ Finset.Icc 1 t, a n‖ ≤ C₁ * ((q : ℝ) * (E : ℝ)) ^ l * ((X : ℝ) + 1) ^ ((76 : ℝ) / 100) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htX : t ≤ X := (Finset.mem_Icc.mp ht).2
    have hX1 : (1 : ℝ) ≤ (X : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) X]
    have ht_le_X1 : (t : ℝ) ≤ (X : ℝ) + 1 := by
      have : (t : ℝ) ≤ (X : ℝ) := by exact_mod_cast htX
      linarith
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      have h1 : ‖a 1‖ ≤ M_div := by
        dsimp only [a]; simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Complex.one_cpow, mul_one, norm_mul]
        have hv1 := v.norm_le_one (1 : ZMod (q * E))
        have hm1 : ‖(muK k 1 : ℂ)‖ ≤ M_div := by
          rw [Complex.norm_intCast]
          have h1 := abs_muK_le_tauK k 1
          have h2 := htau_δ 1 (le_refl 1)
          simp only [Nat.cast_one, Real.one_rpow, mul_one] at h2
          exact (by exact_mod_cast h1 : |(muK k 1 : ℝ)| ≤ (tauK k 1 : ℝ)).trans h2
        exact (mul_le_mul hv1 hm1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hC1 : M_div ≤ C₁ := (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
      have hqE_pow : (1 : ℝ) ≤ ((q : ℝ) * (E : ℝ)) ^ l := Real.one_le_rpow hqE1 (by dsimp only [l]; norm_num)
      have hX_pow : (1 : ℝ) ≤ ((X : ℝ) + 1) ^ ((76 : ℝ) / 100) := Real.one_le_rpow hX1 (by norm_num)
      calc ‖a 1‖ ≤ M_div := h1
        _ ≤ C₁ := hC1
        _ = C₁ * 1 * 1 := by ring
        _ ≤ C₁ * ((q : ℝ) * (E : ℝ)) ^ l * ((X : ℝ) + 1) ^ ((76 : ℝ) / 100) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hqE_pow (by positivity)) hX_pow zero_le_one (by positivity)
    · have ht2 : 2 ≤ t := by omega
      have ha0 : a 0 = 0 := by simp [a]
      have ha_bd : ∀ n : ℕ, ‖a n‖ ≤ M_div := by
        intro n
        dsimp only [a]
        split_ifs with hn
        · simp; positivity
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          rw [norm_mul, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            ← Complex.ofReal_cpow hnR.le, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnR.le _)]
          have h1 := v.norm_le_one (n : ZMod (q * E))
          have h2 : ‖(muK k n : ℂ)‖ ≤ M_div * (n : ℝ) ^ δ := by
            rw [Complex.norm_intCast]
            exact (by exact_mod_cast abs_muK_le_tauK k n : |(muK k n : ℝ)| ≤ (tauK k n : ℝ)).trans (htau_δ n hn1)
          calc ‖v (n : ZMod (q * E))‖ * ‖(muK k n : ℂ)‖ * (n : ℝ) ^ (-δ)
              ≤ (1 * (M_div * (n : ℝ) ^ δ)) * (n : ℝ) ^ (-δ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) (by positivity)
            _ = M_div * ((n : ℝ) ^ δ * (n : ℝ) ^ (-δ)) := by ring
            _ = M_div := by rw [← Real.rpow_add hnR, add_neg_cancel, Real.rpow_zero, mul_one]
      have hF_ana : AnalyticOnNhd ℂ F {z : ℂ | (49 : ℝ) / 100 < z.re} := by
        intro z hz
        have hre : (1 : ℝ) / 2 < (z + (δ : ℂ)).re := by
          simp only [Complex.add_re, Complex.ofReal_re, δ]
          have : (49 : ℝ) / 100 < z.re := hz
          linarith
        exact ((GoldbachQuasiRh.qj0 (by norm_num) hq7f v _ hre).comp
          (analyticAt_id.add analyticAt_const)).pow k
      have hFL : ∀ z : ℂ, 1 < z.re → F z = LSeries a z := by
        intro z hz
        have hre : 1 < (z + (δ : ℂ)).re := by simp only [Complex.add_re, Complex.ofReal_re, δ]; linarith
        dsimp only [F]
        rw [← lseries_char_muK_eq_qph_pow v k hre]
        unfold LSeries
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · simp [hn]
        · simp only [LSeries.term_of_ne_zero hn, a, hn, ↓reduceIte]
          have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
          have hcp1 : (n : ℂ) ^ z ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hnC]; exact Complex.exp_ne_zero _
          have hcp2 : (n : ℂ) ^ (δ : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hnC]; exact Complex.exp_ne_zero _
          rw [Complex.cpow_add _ _ hnC, Complex.cpow_neg]
          field_simp [hcp1, hcp2]
      set B_vert : ℝ := C_base ^ k * ((q : ℝ) * (E : ℝ)) ^ l
      have hF_bd : ∀ σ ∈ Set.Icc ((3 : ℝ) / 4) 2, ∀ τ : ℝ,
          ‖F ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ B_vert * (2 + |τ|) ^ l := by
        intro σ hσ τ
        dsimp only [F]
        rw [norm_pow]
        have harg : (σ : ℂ) + (τ : ℂ) * Complex.I + (δ : ℂ) = ((σ + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg]
        have h1_qph : ‖GoldbachQuasiRh.qph v (((σ + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
            C_base * (((q : ℝ) * (E : ℝ)) * (2 + |τ|)) ^ (l / (k : ℝ)) := by
          by_cases hle2 : σ + δ ≤ 2
          · have hlo : GoldbachQuasiRh.q0a (1 / 2) ≤ σ + δ := by
              unfold GoldbachQuasiRh.q0a; dsimp only [δ]; linarith [hσ.1]
            have hq := hqpv (q * E) v (σ + δ) τ hlo hle2
            rw [Nat.cast_mul] at hq
            exact hq.trans (mul_le_mul_of_nonneg_right (le_max_left C_inv 3) (by positivity))
          · have hre2 : 2 ≤ (((σ + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I).re := by simp; linarith
            have h3 := norm_qph_le_three_of_two_le_re v hre2
            have hpow1 : (1 : ℝ) ≤ (((q : ℝ) * (E : ℝ)) * (2 + |τ|)) ^ (l / (k : ℝ)) :=
              Real.one_le_rpow (by nlinarith [abs_nonneg τ]) (by dsimp only [l]; positivity)
            calc ‖GoldbachQuasiRh.qph v (((σ + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖
                ≤ 3 := h3
              _ ≤ C_base := le_max_right C_inv 3
              _ = C_base * 1 := (mul_one _).symm
              _ ≤ C_base * (((q : ℝ) * (E : ℝ)) * (2 + |τ|)) ^ (l / (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left hpow1 (by dsimp only [C_base]; positivity)
        calc ‖GoldbachQuasiRh.qph v (((σ + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ k
            ≤ (C_base * (((q : ℝ) * (E : ℝ)) * (2 + |τ|)) ^ (l / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (norm_nonneg _) h1_qph k
          _ = C_base ^ k * ((((q : ℝ) * (E : ℝ)) * (2 + |τ|)) ^ (l / (k : ℝ))) ^ k := mul_pow _ _ k
          _ = C_base ^ k * (((q : ℝ) * (E : ℝ)) * (2 + |τ|)) ^ l := by
              rw [← Real.rpow_natCast ((((q : ℝ) * (E : ℝ)) * (2 + |τ|)) ^ (l / (k : ℝ))),
                ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hk_pos.ne']
          _ = B_vert * (2 + |τ|) ^ l := by
              dsimp only [B_vert]; rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      have hP := hqcz a F M_div B_vert t ha0 (by positivity) (by positivity) ht2 ha_bd hF_ana hFL hF_bd
      have hqE_pow : (1 : ℝ) ≤ ((q : ℝ) * (E : ℝ)) ^ l := Real.one_le_rpow hqE1 (by dsimp only [l]; norm_num)
      have ht_pow1 : (t : ℝ) ^ ((3 : ℝ) / 4) ≤ ((X : ℝ) + 1) ^ ((76 : ℝ) / 100) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg t) ht_le_X1 (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      have ht_pow2 : (t : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) ≤ ((X : ℝ) + 1) ^ ((76 : ℝ) / 100) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg t) ht_le_X1 (by dsimp only [l]; norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [l]; norm_num))
      calc ‖∑ n ∈ Finset.Icc 1 t, a n‖
          ≤ M_div * (t : ℝ) ^ ((3 : ℝ) / 4) + D_p * B_vert * (t : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) := hP
        _ ≤ M_div * (((q : ℝ) * (E : ℝ)) ^ l * ((X : ℝ) + 1) ^ ((76 : ℝ) / 100)) +
              D_p * C_base ^ k * (((q : ℝ) * (E : ℝ)) ^ l * ((X : ℝ) + 1) ^ ((76 : ℝ) / 100)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (ht_pow1.trans (le_mul_of_one_le_left (by positivity) hqE_pow)) (by positivity)
            · dsimp only [B_vert]
              have hrew : D_p * (C_base ^ k * ((q : ℝ) * (E : ℝ)) ^ l) * (t : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) =
                  D_p * C_base ^ k * (((q : ℝ) * (E : ℝ)) ^ l * (t : ℝ) ^ ((3 : ℝ) / 4 + 2 * l)) := by ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_pow2 (by positivity)) (by positivity)
        _ = (M_div + D_p * C_base ^ k) * ((q : ℝ) * (E : ℝ)) ^ l * ((X : ℝ) + 1) ^ ((76 : ℝ) / 100) := by ring
        _ ≤ C₁ * ((q : ℝ) * (E : ℝ)) ^ l * ((X : ℝ) + 1) ^ ((76 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  have hsum_eq : ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod q) * (if n.Coprime E then (1 : ℂ) else 0) * (muK k n : ℂ) =
      ∑ n ∈ Finset.Icc 1 X, a n * ((n : ℂ) ^ (δ : ℂ)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    dsimp only [a, v]
    simp only [hn0, ↓reduceIte, GoldbachQuasiRh.q5y]
    rw [mul_assoc, mul_assoc, ← Complex.cpow_add _ _ hnC, neg_add_cancel, Complex.cpow_zero, mul_one]
  rw [hsum_eq]
  have habel := abel_summation_rpow_complex a X δ (C₁ * ((q : ℝ) * (E : ℝ)) ^ l * ((X : ℝ) + 1) ^ ((76 : ℝ) / 100))
    (by dsimp only [δ]; norm_num) (by positivity) hS_bound
  refine habel.trans_eq ?_
  have hXpos : (0 : ℝ) < (X : ℝ) + 1 := by positivity
  calc 2 * (C₁ * ((q : ℝ) * (E : ℝ)) ^ l * ((X : ℝ) + 1) ^ ((76 : ℝ) / 100)) * ((X : ℝ) + 1) ^ δ
      = (2 * C₁) * ((q : ℝ) * (E : ℝ)) ^ l * (((X : ℝ) + 1) ^ ((76 : ℝ) / 100) * ((X : ℝ) + 1) ^ δ) := by ring
    _ = (2 * C₁) * ((q : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
        rw [← Real.rpow_add hXpos]; dsimp only [δ, l]; norm_num

private lemma ap_muK_coprime_unit_bound (hGRH : GRHProp) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M E a X : ℕ), 1 ≤ M → 1 ≤ E → Nat.Coprime a M →
      ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E), (muK k n : ℂ)‖ ≤
        C * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
  obtain ⟨C, hC1, hchar⟩ := muK_char_sum_coprime_bound hGRH k hk
  refine ⟨C, hC1, fun M E a X hM hE hcop => ?_⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero E := ⟨by omega⟩
  have ha_unit : IsUnit (a : ZMod M) := (ZMod.isUnit_iff_coprime a M).mpr hcop
  have htot_pos : 0 < M.totient := Nat.totient_pos.mpr hM
  have htot_ne : (M.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
  have hident : (M.totient : ℂ) *
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E), (muK k n : ℂ)) =
      ∑ χ : DirichletCharacter ℂ M, χ (a : ZMod M)⁻¹ *
        ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod M) * (if n.Coprime E then (1 : ℂ) else 0) * (muK k n : ℂ) := by
    have h1 : ∑ χ : DirichletCharacter ℂ M, χ (a : ZMod M)⁻¹ *
        ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod M) * (if n.Coprime E then (1 : ℂ) else 0) * (muK k n : ℂ) =
        ∑ n ∈ Finset.Icc 1 X, (∑ χ : DirichletCharacter ℂ M, χ (a : ZMod M)⁻¹ * χ (n : ZMod M)) *
          ((if n.Coprime E then (1 : ℂ) else 0) * (muK k n : ℂ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [h1, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod M)]
    have hmod_iff : (a : ZMod M) = (n : ZMod M) ↔ n % M = a % M := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
      rfl
    by_cases hmod : n % M = a % M
    · have hzm : (a : ZMod M) = (n : ZMod M) := hmod_iff.mpr hmod
      by_cases hE' : n.Coprime E <;> simp [hmod, hzm, hE']
    · have hzm : (a : ZMod M) ≠ (n : ZMod M) := mt hmod_iff.mp hmod
      simp [hmod, hzm]
  have hcard_char : Fintype.card (DirichletCharacter ℂ M) = M.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M
  have hnorm_rhs : ‖(M.totient : ℂ) *
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E), (muK k n : ℂ))‖ ≤
      (M.totient : ℝ) * (C * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100)) := by
    rw [hident]
    calc ‖∑ χ : DirichletCharacter ℂ M, χ (a : ZMod M)⁻¹ *
            ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod M) * (if n.Coprime E then (1 : ℂ) else 0) * (muK k n : ℂ)‖
        ≤ ∑ χ : DirichletCharacter ℂ M, ‖χ (a : ZMod M)⁻¹ *
            ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod M) * (if n.Coprime E then (1 : ℂ) else 0) * (muK k n : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ M, C * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          exact (mul_le_mul (χ.norm_le_one _) (hchar M E X χ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (M.totient : ℝ) * (C * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_char, nsmul_eq_mul]
  rw [norm_mul, Complex.norm_natCast] at hnorm_rhs
  exact le_of_mul_le_mul_left hnorm_rhs (by exact_mod_cast htot_pos)

private lemma sum_smooth_primeFactors_rpow_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (X : ℕ) :
    ∑ s ∈ (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ S), ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹ ≤ (3 : ℝ) ^ S.card := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    simp only [Finset.card_empty, pow_zero]
    have hsub : (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ ∅) ⊆ {1} := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hIcc, hemp⟩
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hIcc).1
      have hpf : s.primeFactors = ∅ := Finset.subset_empty.mp hemp
      by_contra hsne
      have hs2 : 2 ≤ s := by
        have hne1 : s ≠ 1 := by simpa using hsne
        omega
      have hp := Nat.minFac_prime (by omega : s ≠ 1)
      have hdvd := Nat.minFac_dvd s
      have hmem : s.minFac ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
      rw [hpf] at hmem; exact Finset.notMem_empty _ hmem
    calc ∑ s ∈ (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ ∅), ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹
        ≤ ∑ s ∈ ({1} : Finset ℕ), ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.card_insert_of_notMem hpS, pow_succ']
    let A := (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ insert p S)
    let B := (Finset.range (X + 1)) ×ˢ ((Finset.Icc 1 X).filter (fun t => t.primeFactors ⊆ S))
    have hmaps : ∀ s ∈ A, (s.factorization p, s / p ^ (s.factorization p)) ∈ B := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hIcc, hsub⟩
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hIcc).1
      have hsX : s ≤ X := (Finset.mem_Icc.mp hIcc).2
      have hpow_dvd : p ^ (s.factorization p) ∣ s := Nat.ordProj_dvd s p
      have he_lt : s.factorization p < X + 1 := by
        have h1 : 2 ^ (s.factorization p) ≤ p ^ (s.factorization p) := Nat.pow_le_pow_left hp.two_le _
        have h2 : s.factorization p < 2 ^ (s.factorization p) := Nat.lt_two_pow_self
        have h3 : p ^ (s.factorization p) ≤ s := Nat.le_of_dvd hs1 hpow_dvd
        omega
      set t := s / p ^ (s.factorization p)
      have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hs1 hpow_dvd) (pow_pos hp.pos _)
      have htX : t ≤ X := (Nat.div_le_self s _).trans hsX
      have ht_ndvd : ¬ p ∣ t := Nat.not_dvd_ordCompl hp (by omega)
      have ht_sub : t.primeFactors ⊆ S := by
        intro q hq
        rcases Nat.mem_primeFactors.mp hq with ⟨hqP, hqt, _⟩
        have hqs : q ∣ s := dvd_trans hqt (Nat.div_dvd_of_dvd hpow_dvd)
        have hqm : q ∈ insert p S := hsub (Nat.mem_primeFactors.mpr ⟨hqP, hqs, by omega⟩)
        rcases Finset.mem_insert.mp hqm with rfl | hqS
        · exact absurd hqt ht_ndvd
        · exact hqS
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htX⟩, ht_sub⟩⟩
    have hinj : Set.InjOn (fun s => (s.factorization p, s / p ^ (s.factorization p))) (A : Set ℕ) := by
      intro s₁ hs1 s₂ hs2 heq
      have h1 : p ^ (s₁.factorization p) * (s₁ / p ^ (s₁.factorization p)) = s₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd s₁ p)
      have h2 : p ^ (s₂.factorization p) * (s₂ / p ^ (s₂.factorization p)) = s₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd s₂ p)
      have he := congrArg Prod.fst heq
      have ht := congrArg Prod.snd heq
      dsimp only at he ht
      rw [← h1, ← h2, ht, he]
    have hsum_emb : ∑ s ∈ A, ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹ ≤
        ∑ x ∈ B, (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ x.1 * ((x.2 : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
      have heq_f : ∀ s ∈ A, ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹ =
          (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ (s.factorization p) *
            (((s / p ^ (s.factorization p) : ℕ) : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
        intro s _
        have hmul : p ^ (s.factorization p) * (s / p ^ (s.factorization p)) = s :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd s p)
        have hpow_eq : (((p ^ (s.factorization p) : ℕ) : ℝ) ^ ((3 : ℝ) / 4))⁻¹ =
            (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ (s.factorization p) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p),
            mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, inv_pow]
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_inv, hpow_eq]
      calc ∑ s ∈ A, ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹
          = ∑ s ∈ A, (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ (s.factorization p) *
              (((s / p ^ (s.factorization p) : ℕ) : ℝ) ^ ((3 : ℝ) / 4))⁻¹ :=
            Finset.sum_congr rfl heq_f
        _ = ∑ x ∈ A.image (fun s => (s.factorization p, s / p ^ (s.factorization p))),
              (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ x.1 * ((x.2 : ℝ) ^ ((3 : ℝ) / 4))⁻¹ :=
            (Finset.sum_image (f := fun x : ℕ × ℕ =>
              (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ x.1 * ((x.2 : ℝ) ^ ((3 : ℝ) / 4))⁻¹) hinj).symm
        _ ≤ ∑ x ∈ B, (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ x.1 * ((x.2 : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro x hx; rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩; exact hmaps s hs
    have hgeom : ∑ e ∈ Finset.range (X + 1), (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ e ≤ 3 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have h32_le : (3 : ℝ) / 2 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) := by
        have h4 : ((3 : ℝ) / 2) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        by_contra hlt
        have hlt' : (2 : ℝ) ^ ((3 : ℝ) / 4) < (3 : ℝ) / 2 := lt_of_not_ge hlt
        have := pow_lt_pow_left₀ hlt' (by positivity) (by norm_num : 4 ≠ 0)
        linarith
      have hp34 : (3 : ℝ) / 2 ≤ (p : ℝ) ^ ((3 : ℝ) / 4) :=
        h32_le.trans (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))
      have hr_le : ((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹ ≤ 2 / 3 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      have hr_lt1 : ((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹ < 1 := by linarith
      rw [geom_sum_eq hr_lt1.ne]
      have hnum_le : 0 ≤ (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ (X + 1) := by positivity
      have hden_ge : (1 : ℝ) / 3 ≤ 1 - ((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by linarith
      have hrew : ((((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ (X + 1) - 1) / (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹ - 1) =
          (1 - (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ (X + 1)) / (1 - ((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) := by
        rw [← neg_sub (1 : ℝ) ((((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ (X + 1)),
          ← neg_sub (1 : ℝ) (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹), neg_div_neg_eq]
      rw [hrew, div_le_iff₀ (by linarith)]
      linarith
    have hprod_sum : ∑ x ∈ B, (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ x.1 * ((x.2 : ℝ) ^ ((3 : ℝ) / 4))⁻¹ =
        (∑ e ∈ Finset.range (X + 1), (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ e) *
          (∑ t ∈ (Finset.Icc 1 X).filter (fun t => t.primeFactors ⊆ S), ((t : ℝ) ^ ((3 : ℝ) / 4))⁻¹) := by
      dsimp only [B]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
    calc ∑ s ∈ A, ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹
        ≤ (∑ e ∈ Finset.range (X + 1), (((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ^ e) *
            (∑ t ∈ (Finset.Icc 1 X).filter (fun t => t.primeFactors ⊆ S), ((t : ℝ) ^ ((3 : ℝ) / 4))⁻¹) :=
          hsum_emb.trans_eq hprod_sum
      _ ≤ 3 * (3 : ℝ) ^ S.card :=
          mul_le_mul hgeom (ih hS' X) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

private lemma linear_cong_iff {d M a : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) :
    let r := Nat.gcd d M
    r ∣ a → ∃ b : ℕ, ∀ m : ℕ, (d * m) % M = a % M ↔ m % (M / r) = b % (M / r) := by
  intro r hra
  have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left M hd
  have hr_dvd_d : r ∣ d := Nat.gcd_dvd_left d M
  have hr_dvd_M : r ∣ M := Nat.gcd_dvd_right d M
  set M' := M / r
  set d' := d / r
  set a' := a / r
  have hM'_pos : 1 ≤ M' := Nat.div_pos (Nat.le_of_dvd hM hr_dvd_M) hr_pos
  have hM_eq : r * M' = M := Nat.mul_div_cancel' hr_dvd_M
  have hd_eq : r * d' = d := Nat.mul_div_cancel' hr_dvd_d
  have ha_eq : r * a' = a := Nat.mul_div_cancel' hra
  have hcop : Nat.Coprime d' M' := Nat.coprime_div_gcd_div_gcd hr_pos
  have : NeZero M' := ⟨by omega⟩
  have hd'_unit : IsUnit (d' : ZMod M') := (ZMod.isUnit_iff_coprime d' M').mpr hcop
  set b := ((d' : ZMod M')⁻¹ * (a' : ZMod M')).val
  refine ⟨b, fun m => ?_⟩
  have hstep1 : (d * m) % M = a % M ↔ (d' * m) % M' = a' % M' := by
    change Nat.ModEq M (d * m) a ↔ Nat.ModEq M' (d' * m) a'
    rw [← hM_eq, ← hd_eq, ← ha_eq, mul_assoc]
    exact Nat.ModEq.mul_left_cancel_iff' hr_pos.ne'
  rw [hstep1]
  change Nat.ModEq M' (d' * m) a' ↔ Nat.ModEq M' m b
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  have hb_cast : (b : ZMod M') = (d' : ZMod M')⁻¹ * (a' : ZMod M') := ZMod.natCast_zmod_val _
  have hinv : (d' : ZMod M')⁻¹ * (d' : ZMod M') = 1 :=
    (ZMod.inv_mul_eq_one_of_isUnit hd'_unit (d' : ZMod M')).mpr rfl
  rw [hb_cast]
  constructor
  · intro h
    calc (m : ZMod M') = ((d' : ZMod M')⁻¹ * (d' : ZMod M')) * (m : ZMod M') := by rw [hinv, one_mul]
      _ = (d' : ZMod M')⁻¹ * ((d' : ZMod M') * (m : ZMod M')) := mul_assoc _ _ _
      _ = (d' : ZMod M')⁻¹ * (a' : ZMod M') := by rw [h]
  · intro h
    calc (d' : ZMod M') * (m : ZMod M') = (d' : ZMod M') * ((d' : ZMod M')⁻¹ * (a' : ZMod M')) := by rw [h]
      _ = ((d' : ZMod M')⁻¹ * (d' : ZMod M')) * (a' : ZMod M') := by ring
      _ = (a' : ZMod M') := by rw [hinv, one_mul]

private lemma finset_prod_dvd_of_nat_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (m : ℕ)
    (hpair : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have h1 : f a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ∣ m :=
      ih (hpair.mono (Finset.subset_insert a s)) fun i hi => hdvd i (Finset.mem_insert_of_mem hi)
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

private lemma ap_muK_coprime_bound (hGRH : GRHProp) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M E a X : ℕ), 1 ≤ M → 1 ≤ E →
      ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E), (muK k n : ℂ)‖ ≤
        C * ((M : ℝ) * (E : ℝ)) ^ ((2 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
  obtain ⟨C₀, hC₀1, hunit⟩ := ap_muK_coprime_unit_bound hGRH k hk
  obtain ⟨M_k, hMk1, htau_k⟩ := tauK_div_rpow_le k ((1 : ℝ) / 100) (by norm_num)
  obtain ⟨M_3, hM31, htau_3⟩ := tauK_div_rpow_le 3 ((1 : ℝ) / 1000) (by norm_num)
  set C_tot : ℝ := 2 * C₀ * M_k ^ 2 * M_3
  have hCtot1 : 1 ≤ C_tot := by
    have h1 : (1 : ℝ) ≤ M_k ^ 2 := one_le_pow₀ hMk1
    have h2 : (1 : ℝ) ≤ C₀ * M_k ^ 2 := one_le_mul_of_one_le_of_one_le hC₀1 h1
    have h3 : (1 : ℝ) ≤ C₀ * M_k ^ 2 * M_3 := one_le_mul_of_one_le_of_one_le h2 hM31
    dsimp only [C_tot]; linarith
  refine ⟨C_tot, hCtot1, ?_⟩
  intro M E a X hM hE
  set g := Nat.gcd a M
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right a hM
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a M
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right a M
  by_cases hgE : ¬ g.Coprime E
  · have hemp : (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨hmod, hnE⟩
      have hgn : g ∣ n := by
        have h1 : n % g = a % g := by
          rw [← Nat.mod_mod_of_dvd n hg_dvd_M, hmod, Nat.mod_mod_of_dvd a hg_dvd_M]
        rw [Nat.dvd_iff_mod_eq_zero, h1, ← Nat.dvd_iff_mod_eq_zero]
        exact hg_dvd_a
      have hg1 : g ∣ Nat.gcd n E := Nat.dvd_gcd hgn (dvd_refl _) |> fun _ => by
        exact absurd (hnE.coprime_dvd_left hgn) hgE
      exact absurd (hnE.coprime_dvd_left hgn) hgE
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · have hcop_gE : g.Coprime E := by tauto
    set M' := M / g
    set a' := a / g
    have hM'_pos : 1 ≤ M' := Nat.div_pos (Nat.le_of_dvd hM hg_dvd_M) hg_pos
    have hM_eq : g * M' = M := Nat.mul_div_cancel' hg_dvd_M
    have ha_eq : g * a' = a := Nat.mul_div_cancel' hg_dvd_a
    have ha'M' : Nat.Coprime a' M' := Nat.coprime_div_gcd_div_gcd hg_pos
    set S_g := (Finset.Icc 1 (X / g)).filter (fun s => s.primeFactors ⊆ g.primeFactors ∧ s.Coprime M' ∧ s.Coprime E)
    let U_s : ℕ → Finset ℕ := fun s =>
      (Finset.Icc 1 (X / (g * s))).filter (fun u => (s * u) % M' = a' % M' ∧ u.Coprime (E * g))
    have hdecomp : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E), (muK k n : ℂ) =
        ∑ s ∈ S_g, (muK k (g * s) : ℂ) * ∑ u ∈ U_s s, (muK k u : ℂ) := by
      have hrew : ∑ s ∈ S_g, (muK k (g * s) : ℂ) * ∑ u ∈ U_s s, (muK k u : ℂ) =
          ∑ x ∈ S_g.sigma U_s, (muK k (g * x.1 * x.2) : ℂ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hs_sub : s.primeFactors ⊆ g.primeFactors := (Finset.mem_filter.mp hs).2.1
        have hu_cop_g : u.Coprime g := ((Finset.mem_filter.mp hu).2.2).coprime_dvd_right (dvd_mul_left g E)
        have hgs_cop_u : (g * s).Coprime u := by
          refine Nat.Coprime.mul_left hu_cop_g.symm ?_
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          have h1 : 1 < Nat.gcd s u := by
            have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
            have : 0 < Nat.gcd s u := Nat.gcd_pos_of_pos_left u hs1
            omega
          set q := (Nat.gcd s u).minFac
          have hqP : q.Prime := Nat.minFac_prime hne
          have hqs : q ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left s u)
          have hqu : q ∣ u := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right s u)
          have hs0 : s ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega
          have hqg : q ∣ g := (Nat.mem_primeFactors.mp (hs_sub (Nat.mem_primeFactors.mpr ⟨hqP, hqs, hs0⟩))).2.1
          have : q ∣ Nat.gcd u g := Nat.dvd_gcd hqu hqg
          rw [hu_cop_g.gcd_eq_one] at this
          exact hqP.ne_one (Nat.dvd_one.mp this)
        rw [muK_mul_of_coprime k hgs_cop_u, Int.cast_mul]
      rw [hrew]
      refine Finset.sum_bij (fun n _ =>
          let m := n / g
          let s := ∏ p ∈ g.primeFactors, p ^ (m.factorization p)
          ⟨s, m / s⟩) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hIcc, hmod, hnE⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hIcc).1
        have hnX : n ≤ X := (Finset.mem_Icc.mp hIcc).2
        have hgn : g ∣ n := by
          have h1 : n % g = a % g := by
            rw [← Nat.mod_mod_of_dvd n hg_dvd_M, hmod, Nat.mod_mod_of_dvd a hg_dvd_M]
          rw [Nat.dvd_iff_mod_eq_zero, h1, ← Nat.dvd_iff_mod_eq_zero]; exact hg_dvd_a
        set m := n / g
        have hgm : g * m = n := Nat.mul_div_cancel' hgn
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn1 hgn) hg_pos
        have hmX : m ≤ X / g := Nat.div_le_div_right hnX
        have hm_mod : m % M' = a' % M' := by
          change Nat.ModEq M' m a'
          have h1 : Nat.ModEq (g * M') (g * m) (g * a') := by rw [hM_eq, hgm, ha_eq]; exact hmod
          exact (Nat.ModEq.mul_left_cancel_iff' (by omega : g ≠ 0)).mp h1
        have hmE : m.Coprime E := hnE.coprime_dvd_left (by rw [← hgm]; exact dvd_mul_left m g)
        have hmM' : m.Coprime M' := by
          have h1 : Nat.gcd m M' = Nat.gcd a' M' := by
            rw [Nat.gcd_comm m M', Nat.gcd_rec, hm_mod, ← Nat.gcd_rec, Nat.gcd_comm]
          rw [Nat.coprime_iff_gcd_eq_one, h1]; exact ha'M'.gcd_eq_one
        set s := ∏ p ∈ g.primeFactors, p ^ (m.factorization p)
        have hs_dvd : s ∣ m := by
          refine finset_prod_dvd_of_nat_coprime g.primeFactors (fun p => p ^ (m.factorization p)) m ?_ (fun p _ => Nat.ordProj_dvd m p)
          intro p hp q hq hpq
          exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hpq).pow _ _
        have hs1 : 1 ≤ s := Finset.one_le_prod fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
        have hsX : s ≤ X / g := (Nat.le_of_dvd hm1 hs_dvd).trans hmX
        have hs_sub : s.primeFactors ⊆ g.primeFactors := by
          intro q hq
          rcases Nat.mem_primeFactors.mp hq with ⟨hqP, hqs, _⟩
          obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hqP g.primeFactors (fun p => p ^ (m.factorization p)) hqs
          have hq_eq_p : q = p := (Nat.prime_dvd_prime_iff_eq hqP (Nat.mem_primeFactors.mp hp).1).mp (hqP.dvd_of_dvd_pow hqp)
          rwa [hq_eq_p]
        set u := m / s
        have hsu : s * u = m := Nat.mul_div_cancel' hs_dvd
        have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hm1 hs_dvd) hs1
        have huX : u ≤ X / (g * s) := by
          rw [Nat.le_div_iff_mul_le (Nat.mul_pos hg_pos hs1)]
          have : u * (g * s) = n := by rw [← hgm, ← hsu]; ring
          omega
        have huE : u.Coprime E := hmE.coprime_dvd_left (by rw [← hsu]; exact dvd_mul_left u s)
        have hug : u.Coprime g := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          have hgt : 1 < Nat.gcd u g := by have := Nat.gcd_pos_of_pos_left g hu1; omega
          set q := (Nat.gcd u g).minFac
          have hqP : q.Prime := Nat.minFac_prime hne
          have hqu : q ∣ u := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left u g)
          have hqg : q ∣ g := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right u g)
          have hq_mem : q ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hqg, by omega⟩
          have hpow_dvd_s : q ^ (m.factorization q) ∣ s := Finset.dvd_prod_of_mem _ hq_mem
          have hpow1_dvd_m : q ^ (m.factorization q + 1) ∣ m := by
            rw [pow_succ]
            exact (mul_dvd_mul hpow_dvd_s hqu).trans (by rw [hsu])
          have hle := (hqP.pow_dvd_iff_le_factorization (by omega)).mp hpow1_dvd_m
          omega
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsX⟩,
          hs_sub, hmM'.coprime_dvd_left hs_dvd, hmE.coprime_dvd_left hs_dvd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huX⟩, by rw [hsu]; exact hm_mod, huE.mul_right hug⟩⟩
      · intro n₁ hn1 n₂ hn2 heq
        have hgn1 : g ∣ n₁ := by
          have hmod := (Finset.mem_filter.mp hn1).2.1
          have h1 : n₁ % g = a % g := by rw [← Nat.mod_mod_of_dvd n₁ hg_dvd_M, hmod, Nat.mod_mod_of_dvd a hg_dvd_M]
          rw [Nat.dvd_iff_mod_eq_zero, h1, ← Nat.dvd_iff_mod_eq_zero]; exact hg_dvd_a
        have hgn2 : g ∣ n₂ := by
          have hmod := (Finset.mem_filter.mp hn2).2.1
          have h1 : n₂ % g = a % g := by rw [← Nat.mod_mod_of_dvd n₂ hg_dvd_M, hmod, Nat.mod_mod_of_dvd a hg_dvd_M]
          rw [Nat.dvd_iff_mod_eq_zero, h1, ← Nat.dvd_iff_mod_eq_zero]; exact hg_dvd_a
        have hs1_dvd : (∏ p ∈ g.primeFactors, p ^ ((n₁ / g).factorization p)) ∣ (n₁ / g) := by
          refine finset_prod_dvd_of_nat_coprime g.primeFactors _ _ ?_ (fun p _ => Nat.ordProj_dvd _ p)
          intro p hp q hq hpq
          exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hpq).pow _ _
        have hs2_dvd : (∏ p ∈ g.primeFactors, p ^ ((n₂ / g).factorization p)) ∣ (n₂ / g) := by
          refine finset_prod_dvd_of_nat_coprime g.primeFactors _ _ ?_ (fun p _ => Nat.ordProj_dvd _ p)
          intro p hp q hq hpq
          exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hpq).pow _ _
        have h1 := congrArg Sigma.fst heq
        have h2 := congrArg Sigma.snd heq
        dsimp only at h1 h2
        calc n₁ = g * (n₁ / g) := (Nat.mul_div_cancel' hgn1).symm
          _ = g * ((∏ p ∈ g.primeFactors, p ^ ((n₁ / g).factorization p)) *
              ((n₁ / g) / (∏ p ∈ g.primeFactors, p ^ ((n₁ / g).factorization p)))) := by rw [Nat.mul_div_cancel' hs1_dvd]
          _ = g * ((∏ p ∈ g.primeFactors, p ^ ((n₂ / g).factorization p)) *
              ((n₂ / g) / (∏ p ∈ g.primeFactors, p ^ ((n₂ / g).factorization p)))) := by rw [h2, h1]
          _ = g * (n₂ / g) := by rw [Nat.mul_div_cancel' hs2_dvd]
          _ = n₂ := Nat.mul_div_cancel' hgn2
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hs, hu⟩
        rcases Finset.mem_filter.mp hs with ⟨hsIcc, hs_sub, _, hsE⟩
        rcases Finset.mem_filter.mp hu with ⟨huIcc, hu_mod, huEg⟩
        have hs1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hsIcc).1
        have hu1 : 1 ≤ x.2 := (Finset.mem_Icc.mp huIcc).1
        have huX : x.2 ≤ X / (g * x.1) := (Finset.mem_Icc.mp huIcc).2
        set n := g * x.1 * x.2
        have hn1 : 1 ≤ n := by have := Nat.mul_pos (Nat.mul_pos hg_pos hs1) hu1; omega
        have hnX : n ≤ X := by
          have := (Nat.le_div_iff_mul_le (Nat.mul_pos hg_pos hs1)).mp huX
          rw [mul_comm] at this; exact this
        have hn_mod : n % M = a % M := by
          dsimp only [n]; rw [mul_assoc]
          change Nat.ModEq M (g * (x.1 * x.2)) a
          rw [← hM_eq, ← ha_eq]
          exact Nat.ModEq.mul_left' g hu_mod
        have huE : x.2.Coprime E := huEg.coprime_dvd_right (dvd_mul_right E g)
        have hug : x.2.Coprime g := huEg.coprime_dvd_right (dvd_mul_left g E)
        have hnE : n.Coprime E := (hcop_gE.mul_left hsE).mul_left huE
        refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, hn_mod, hnE⟩, ?_⟩
        have hm_eq : n / g = x.1 * x.2 := by
          dsimp only [n]; rw [mul_assoc, Nat.mul_div_cancel_left _ hg_pos]
        have hs_eq : ∏ p ∈ g.primeFactors, p ^ ((x.1 * x.2).factorization p) = x.1 := by
          have h1 : ∀ p ∈ g.primeFactors, (x.1 * x.2).factorization p = x.1.factorization p := by
            intro p hp
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
            have hpP := (Nat.mem_primeFactors.mp hp).1
            have hpg := (Nat.mem_primeFactors.mp hp).2.1
            have hndvd : ¬ p ∣ x.2 := fun hpu => by
              have : p ∣ Nat.gcd x.2 g := Nat.dvd_gcd hpu hpg
              rw [hug.gcd_eq_one] at this; exact hpP.ne_one (Nat.dvd_one.mp this)
            rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
          rw [Finset.prod_congr rfl fun p hp => by rw [h1 p hp]]
          have hsplit := Finset.prod_subset (f := fun p => p ^ (x.1.factorization p)) hs_sub fun p hp hpnot => by
            have hpP := (Nat.mem_primeFactors.mp hp).1
            have hndvd : ¬ p ∣ x.1 := fun hdvd => hpnot (Nat.mem_primeFactors.mpr ⟨hpP, hdvd, by omega⟩)
            rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
          rw [← hsplit, ← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self (by omega : x.1 ≠ 0)
        dsimp only
        rw [hm_eq, hs_eq, Nat.mul_div_cancel_left _ hs1]
      · intro n hn
        have hgn : g ∣ n := by
          have hmod := (Finset.mem_filter.mp hn).2.1
          have h1 : n % g = a % g := by rw [← Nat.mod_mod_of_dvd n hg_dvd_M, hmod, Nat.mod_mod_of_dvd a hg_dvd_M]
          rw [Nat.dvd_iff_mod_eq_zero, h1, ← Nat.dvd_iff_mod_eq_zero]; exact hg_dvd_a
        have hs_dvd : (∏ p ∈ g.primeFactors, p ^ ((n / g).factorization p)) ∣ (n / g) := by
          refine finset_prod_dvd_of_nat_coprime g.primeFactors _ _ ?_ (fun p _ => Nat.ordProj_dvd _ p)
          intro p hp q hq hpq
          exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hpq).pow _ _
        dsimp only
        rw [mul_assoc, Nat.mul_div_cancel' hs_dvd, Nat.mul_div_cancel' hgn]
    rw [hdecomp]
    have hinner : ∀ s ∈ S_g,
        ‖∑ u ∈ U_s s, (muK k u : ℂ)‖ ≤
          2 * C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
            (((X : ℝ) + 1) ^ ((77 : ℝ) / 100) / ((g : ℝ) ^ ((77 : ℝ) / 100) * (s : ℝ) ^ ((77 : ℝ) / 100))) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      have hs_cop : s.Coprime M' := (Finset.mem_filter.mp hs).2.2.1
      by_cases hgsX : g * s ≤ X
      · have hlin := linear_cong_iff (d := s) (M := M') (a := a') hM'_pos hs1 (by rw [hs_cop.gcd_eq_one]; exact one_dvd a')
        obtain ⟨b, hb⟩ := hlin
        have hb_cop : Nat.Coprime b M' := by
          have hgcd_r : Nat.gcd s M' = 1 := hs_cop.gcd_eq_one
          have h1 := (hb b).mpr (by rw [hgcd_r, Nat.div_one])
          have h2 : Nat.gcd (s * b) M' = Nat.gcd a' M' := by
            rw [Nat.gcd_comm (s * b) M', Nat.gcd_rec, h1, ← Nat.gcd_rec, Nat.gcd_comm]
          have hsb : Nat.Coprime (s * b) M' := by rw [Nat.coprime_iff_gcd_eq_one, h2]; exact ha'M'.gcd_eq_one
          exact (Nat.coprime_mul_iff_left.mp hsb).2
        have hU_eq : U_s s = (Finset.Icc 1 (X / (g * s))).filter (fun u => u % M' = b % M' ∧ u.Coprime (E * g)) := by
          ext u; simp only [U_s, Finset.mem_filter]
          have hgcd_r : Nat.gcd s M' = 1 := hs_cop.gcd_eq_one
          have hbu := hb u; rw [hgcd_r, Nat.div_one] at hbu
          rw [hbu]
        rw [hU_eq]
        have hbd := hunit M' (E * g) b (X / (g * s)) hM'_pos (Nat.mul_pos hE hg_pos) hb_cop
        have hME_eq : (M' : ℝ) * ((E * g : ℕ) : ℝ) = (M : ℝ) * (E : ℝ) := by
          have hcast : (g : ℝ) * (M' : ℝ) = (M : ℝ) := by exact_mod_cast hM_eq
          calc (M' : ℝ) * ((E * g : ℕ) : ℝ) = ((g : ℝ) * (M' : ℝ)) * (E : ℝ) := by rw [Nat.cast_mul]; ring
            _ = (M : ℝ) * (E : ℝ) := by rw [hcast]
        have hdiv_le : ((X / (g * s) : ℕ) : ℝ) + 1 ≤ 2 * (((X : ℝ) + 1) / ((g : ℝ) * (s : ℝ))) := by
          have h1 : ((X / (g * s) : ℕ) : ℝ) ≤ (X : ℝ) / ((g : ℝ) * (s : ℝ)) := by
            rw [← Nat.cast_mul]; exact Nat.cast_div_le
          have h2 : (1 : ℝ) ≤ (X : ℝ) / ((g : ℝ) * (s : ℝ)) := by
            rw [one_le_div (by positivity)]; exact_mod_cast hgsX
          have h3 : (X : ℝ) / ((g : ℝ) * (s : ℝ)) ≤ ((X : ℝ) + 1) / ((g : ℝ) * (s : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        have hpow_le : (((X / (g * s) : ℕ) : ℝ) + 1) ^ ((77 : ℝ) / 100) ≤
            2 * (((X : ℝ) + 1) ^ ((77 : ℝ) / 100) / ((g : ℝ) ^ ((77 : ℝ) / 100) * (s : ℝ) ^ ((77 : ℝ) / 100))) := by
          have h1 := Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num : (0 : ℝ) ≤ 77 / 100)
          rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.div_rpow (by positivity) (by positivity),
            Real.mul_rpow (Nat.cast_nonneg g) (Nat.cast_nonneg s)] at h1
          have h2pow : (2 : ℝ) ^ ((77 : ℝ) / 100) ≤ 2 := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (77 : ℝ) / 100 ≤ 1)
          exact h1.trans (mul_le_mul_of_nonneg_right h2pow (by positivity))
        rw [hME_eq] at hbd
        calc ‖∑ u ∈ (Finset.Icc 1 (X / (g * s))).filter (fun u => u % M' = b % M' ∧ u.Coprime (E * g)), (muK k u : ℂ)‖
            ≤ C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * (((X / (g * s) : ℕ) : ℝ) + 1) ^ ((77 : ℝ) / 100) := hbd
          _ ≤ C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
                (2 * (((X : ℝ) + 1) ^ ((77 : ℝ) / 100) / ((g : ℝ) ^ ((77 : ℝ) / 100) * (s : ℝ) ^ ((77 : ℝ) / 100)))) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = 2 * C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
                (((X : ℝ) + 1) ^ ((77 : ℝ) / 100) / ((g : ℝ) ^ ((77 : ℝ) / 100) * (s : ℝ) ^ ((77 : ℝ) / 100))) := by ring
      · have hdiv0 : X / (g * s) = 0 := Nat.div_eq_of_lt (by omega)
        have hemp : U_s s = ∅ := by
          ext u; simp [U_s, hdiv0]
        rw [hemp, Finset.sum_empty, norm_zero]
        positivity
    have hg_fac : (tauK k g : ℝ) / (g : ℝ) ^ ((77 : ℝ) / 100) ≤ M_k := by
      have h1 := htau_k g hg_pos
      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      have h2 : (g : ℝ) ^ ((1 : ℝ) / 100) ≤ (g : ℝ) ^ ((77 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le hg1 (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h3g_le : (3 : ℝ) ^ g.primeFactors.card ≤ M_3 * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) := by
      set radg := ∏ p ∈ g.primeFactors, p
      have hrad_dvd : radg ∣ g := Nat.prod_primeFactors_dvd g
      have htau_rad : tauK 3 radg = 3 ^ g.primeFactors.card :=
        tauK_prod_distinct_primes 3 g.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      have htau_le : tauK 3 radg ≤ tauK 3 g := tauK_le_of_dvd (by norm_num) hrad_dvd hg_pos
      have hg_le_ME : (g : ℝ) ≤ (M : ℝ) * (E : ℝ) := by
        have hgM : (g : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_dvd hM hg_dvd_M
        have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
        nlinarith
      calc (3 : ℝ) ^ g.primeFactors.card
          = (tauK 3 radg : ℝ) := by exact_mod_cast htau_rad.symm
        _ ≤ (tauK 3 g : ℝ) := by exact_mod_cast htau_le
        _ ≤ M_3 * (g : ℝ) ^ ((1 : ℝ) / 1000) := htau_3 g hg_pos
        _ ≤ M_3 * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg g) hg_le_ME (by norm_num)) (by positivity)
    have hsum_s : ∑ s ∈ S_g, (tauK k s : ℝ) / (s : ℝ) ^ ((77 : ℝ) / 100) ≤ M_k * (3 : ℝ) ^ g.primeFactors.card := by
      calc ∑ s ∈ S_g, (tauK k s : ℝ) / (s : ℝ) ^ ((77 : ℝ) / 100)
          ≤ ∑ s ∈ S_g, M_k * ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
            have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
            have h1 := htau_k s hs1
            have hpow : (s : ℝ) ^ ((77 : ℝ) / 100) = (s : ℝ) ^ ((1 : ℝ) / 100) * (s : ℝ) ^ ((76 : ℝ) / 100) := by
              rw [← Real.rpow_add (by linarith)]; norm_num
            have h34 : (s : ℝ) ^ ((3 : ℝ) / 4) ≤ (s : ℝ) ^ ((76 : ℝ) / 100) :=
              Real.rpow_le_rpow_of_exponent_le hsR (by norm_num)
            calc (tauK k s : ℝ) / (s : ℝ) ^ ((77 : ℝ) / 100)
                ≤ (M_k * (s : ℝ) ^ ((1 : ℝ) / 100)) / ((s : ℝ) ^ ((1 : ℝ) / 100) * (s : ℝ) ^ ((76 : ℝ) / 100)) := by
                  rw [← hpow]; exact div_le_div_of_nonneg_right h1 (by positivity)
              _ = M_k / (s : ℝ) ^ ((76 : ℝ) / 100) := by
                  have hne : (s : ℝ) ^ ((1 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
                  field_simp [hne]
              _ ≤ M_k * ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
                  rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) h34
        _ = M_k * ∑ s ∈ S_g, ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ M_k * ∑ s ∈ (Finset.Icc 1 (X / g)).filter (fun s => s.primeFactors ⊆ g.primeFactors),
              ((s : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by positivity)
            intro s hs; rcases Finset.mem_filter.mp hs with ⟨hIcc, hsub, _⟩
            exact Finset.mem_filter.mpr ⟨hIcc, hsub⟩
        _ ≤ M_k * (3 : ℝ) ^ g.primeFactors.card :=
            mul_le_mul_of_nonneg_left
              (sum_smooth_primeFactors_rpow_le g.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1) (X / g))
              (by positivity)
    calc ‖∑ s ∈ S_g, (muK k (g * s) : ℂ) * ∑ u ∈ U_s s, (muK k u : ℂ)‖
        ≤ ∑ s ∈ S_g, ‖(muK k (g * s) : ℂ) * ∑ u ∈ U_s s, (muK k u : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ S_g, ((tauK k g : ℝ) * (tauK k s : ℝ)) *
            (2 * C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
              (((X : ℝ) + 1) ^ ((77 : ℝ) / 100) / ((g : ℝ) ^ ((77 : ℝ) / 100) * (s : ℝ) ^ ((77 : ℝ) / 100)))) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [norm_mul, Complex.norm_intCast]
          have hmu : |(muK k (g * s) : ℝ)| ≤ (tauK k g : ℝ) * (tauK k s : ℝ) := by
            have h1 : |(muK k (g * s) : ℝ)| ≤ (tauK k (g * s) : ℝ) := by exact_mod_cast abs_muK_le_tauK k (g * s)
            have h2 : (tauK k (g * s) : ℝ) ≤ (tauK k g : ℝ) * (tauK k s : ℝ) := by exact_mod_cast tauK_mul_le k g s
            exact h1.trans h2
          exact mul_le_mul hmu (hinner s hs) (norm_nonneg _) (by positivity)
      _ = 2 * C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) *
            ((tauK k g : ℝ) / (g : ℝ) ^ ((77 : ℝ) / 100)) *
            (∑ s ∈ S_g, (tauK k s : ℝ) / (s : ℝ) ^ ((77 : ℝ) / 100)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ 2 * C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) *
            M_k * (M_k * (3 : ℝ) ^ g.primeFactors.card) := by
          have h1 := mul_le_mul hg_fac hsum_s (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) by positivity)
          linarith
      _ ≤ 2 * C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) *
            M_k * (M_k * (M_3 * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000))) := by
          have h1 := mul_le_mul_of_nonneg_left h3g_le (by positivity : (0 : ℝ) ≤ M_k)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_tot * ((M : ℝ) * (E : ℝ)) ^ ((2 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
          have hME_pos : (0 : ℝ) < (M : ℝ) * (E : ℝ) := by positivity
          have hpow2 : ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) =
              ((M : ℝ) * (E : ℝ)) ^ ((2 : ℝ) / 1000) := by
            rw [← Real.rpow_add hME_pos]; norm_num
          dsimp only [C_tot]
          calc 2 * C₀ * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) *
                M_k * (M_k * (M_3 * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000)))
              = (2 * C₀ * M_k ^ 2 * M_3) *
                  (((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000)) *
                  ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) := by ring
            _ = (2 * C₀ * M_k ^ 2 * M_3) * ((M : ℝ) * (E : ℝ)) ^ ((2 : ℝ) / 1000) *
                  ((X : ℝ) + 1) ^ ((77 : ℝ) / 100) := by rw [hpow2]


private lemma rpow_le_const_mul_exp {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x ^ p ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x + 1 := by
  by_cases hx1 : x ≤ 1
  · have hle1 : x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp
    have hnonneg : 0 ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x := by positivity
    linarith
  · push Not at hx1
    set m : ℕ := Nat.ceil p
    have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
    have h1 : x ^ p ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hpm
    rw [Real.rpow_natCast] at h1
    have h2 : x ^ m / (m.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have h3 : x ^ m ≤ (m.factorial : ℝ) * Real.exp x := by
      rwa [div_le_iff₀ hfac, mul_comm] at h2
    linarith

private lemma log_pow_le_const_mul_rpow {H : ℕ} {P δ : ℝ}
    (hH : 4 ≤ H) (hP : 0 ≤ P) (hδ : 0 < δ) :
    (Real.log (H : ℝ)) ^ P ≤
      (((Nat.ceil P).factorial : ℝ) / δ ^ P + 1 / δ ^ P) * (H : ℝ) ^ δ := by
  have hL : (1 : ℝ) < Real.log (H : ℝ) := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < Real.log (H : ℝ) := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hx : 0 ≤ δ * Real.log (H : ℝ) := by positivity
  have hraw := rpow_le_const_mul_exp hx hP
  have hmul : (δ * Real.log (H : ℝ)) ^ P = δ ^ P * (Real.log (H : ℝ)) ^ P :=
    Real.mul_rpow hδ.le hLpos.le
  rw [hmul] at hraw
  have hexp : Real.exp (δ * Real.log (H : ℝ)) = (H : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos hHpos, mul_comm]
  rw [hexp] at hraw
  have hHpow : (1 : ℝ) ≤ (H : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ.le
  have hδP : (0 : ℝ) < δ ^ P := Real.rpow_pos_of_pos hδ P
  have hdiv : (Real.log (H : ℝ)) ^ P ≤ (((Nat.ceil P).factorial : ℝ) * (H : ℝ) ^ δ + 1) / δ ^ P := by
    rw [le_div_iff₀' hδP]
    exact hraw
  calc
    (Real.log (H : ℝ)) ^ P
        ≤ (((Nat.ceil P).factorial : ℝ) * (H : ℝ) ^ δ + 1) / δ ^ P := hdiv
    _ ≤ (((Nat.ceil P).factorial : ℝ) * (H : ℝ) ^ δ + (H : ℝ) ^ δ) / δ ^ P := by
          gcongr
    _ = (((Nat.ceil P).factorial : ℝ) / δ ^ P + 1 / δ ^ P) * (H : ℝ) ^ δ := by ring

private noncomputable def smoothPart (z : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), p ^ (n.factorization p)

private noncomputable def roughPart (z : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), p ^ (n.factorization p)

private lemma smoothPart_mul_roughPart (z : ℝ) (n : ℕ) :
    smoothPart z n * roughPart z n = n := by
  by_cases hn : n = 0
  · simp [smoothPart, roughPart, hn]
  · simp only [smoothPart, roughPart, hn, ↓reduceIte]
    have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ => (p : ℝ) ≤ z)
      (fun p => p ^ (n.factorization p))
    have hnot : n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z) =
        n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)) := by
      ext p; simp only [Finset.mem_filter, not_le]
    rw [← hnot, hsplit, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn

private lemma smoothPart_pos {z : ℝ} {n : ℕ} (hn : n ≠ 0) : 0 < smoothPart z n := by
  simp only [smoothPart, hn, ↓reduceIte]
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma roughPart_pos {z : ℝ} {n : ℕ} (hn : n ≠ 0) : 0 < roughPart z n := by
  simp only [roughPart, hn, ↓reduceIte]
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma smoothPart_prime_le {z : ℝ} {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ smoothPart z n)
    (hn : n ≠ 0) : (p : ℝ) ≤ z := by
  simp only [smoothPart, hn, ↓reduceIte] at hdvd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp _ _ hdvd
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hp.dvd_of_dvd_pow hpq)
  rw [hqp]
  exact (Finset.mem_filter.mp hq).2

private lemma roughPart_prime_gt {z : ℝ} {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ roughPart z n)
    (hn : n ≠ 0) : z < (p : ℝ) := by
  simp only [roughPart, hn, ↓reduceIte] at hdvd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp _ _ hdvd
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hp.dvd_of_dvd_pow hpq)
  rw [hqp]
  exact (Finset.mem_filter.mp hq).2

private lemma isRough_roughPart (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    roughPart z n = 1 ∨ z < ((roughPart z n).minFac : ℝ) := by
  by_cases h1 : roughPart z n = 1
  · exact Or.inl h1
  · right
    have hp : (roughPart z n).minFac.Prime := Nat.minFac_prime h1
    exact roughPart_prime_gt hp (Nat.minFac_dvd _) hn

private lemma coprime_smoothPart_roughPart (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (smoothPart z n) (roughPart z n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd (smoothPart z n) (roughPart z n)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hd1 : p ∣ smoothPart z n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have hd2 : p ∣ roughPart z n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have hle := smoothPart_prime_le hp hd1 hn
  have hgt := roughPart_prime_gt hp hd2 hn
  linarith

private lemma isSmooth_of_mul_rough_unique {z : ℝ} {s r : ℕ}
    (hs0 : s ≠ 0) (hr0 : r ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ s → (p : ℝ) ≤ z)
    (hr : r = 1 ∨ z < (r.minFac : ℝ)) :
    smoothPart z (s * r) = s ∧ roughPart z (s * r) = r := by
  have hcop : Nat.Coprime s r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd s r).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hps : p ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpr : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hle := hs p hp hps
    rcases hr with rfl | hgt
    · exact hp.not_dvd_one hpr
    · have hmin : r.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpr
      have : z < (p : ℝ) := lt_of_lt_of_le hgt (by exact_mod_cast hmin)
      linarith
  have hmul0 : s * r ≠ 0 := mul_ne_zero hs0 hr0
  have hpf : (s * r).primeFactors = s.primeFactors ∪ r.primeFactors :=
    Nat.primeFactors_mul hs0 hr0
  have hdisj : Disjoint s.primeFactors r.primeFactors := hcop.disjoint_primeFactors
  have hfilt_s : (s * r).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) = s.primeFactors := by
    rw [hpf, Finset.filter_union]
    have h1 : s.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) = s.primeFactors :=
      Finset.filter_true_of_mem fun p hp =>
        hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have h2 : r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      rcases hr with rfl | hgt
      · simp at hp
      · have hprime := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        have hmin : r.minFac ≤ p := Nat.minFac_le_of_dvd hprime.two_le hdvd
        have : z < (p : ℝ) := lt_of_lt_of_le hgt (by exact_mod_cast hmin)
        linarith
    rw [h1, h2, Finset.union_empty]
  have hs_eq : smoothPart z (s * r) = s := by
    simp only [smoothPart, hmul0, ↓reduceIte, hfilt_s]
    have hcongr : ∀ p ∈ s.primeFactors, p ^ ((s * r).factorization p) = p ^ (s.factorization p) := by
      intro p hp
      rw [Nat.factorization_mul hs0 hr0, Finsupp.add_apply]
      have hnotr : p ∉ r.primeFactors := Finset.disjoint_left.mp hdisj hp
      have hrzero : r.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hrzero, add_zero]
    rw [Finset.prod_congr rfl hcongr, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hs0
  refine ⟨hs_eq, ?_⟩
  have hprod := smoothPart_mul_roughPart z (s * r)
  rw [hs_eq] at hprod
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs0) hprod

private lemma isRough_mul {z : ℝ} {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : a = 1 ∨ z < (a.minFac : ℝ)) (hb : b = 1 ∨ z < (b.minFac : ℝ)) :
    a * b = 1 ∨ z < ((a * b).minFac : ℝ) := by
  by_cases h1 : a * b = 1
  · exact Or.inl h1
  · right
    have hp : (a * b).minFac.Prime := Nat.minFac_prime h1
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (a * b)) with hda | hdb
    · rcases ha with rfl | hgt
      · exact absurd hda hp.not_dvd_one
      · have hle : a.minFac ≤ (a * b).minFac := Nat.minFac_le_of_dvd hp.two_le hda
        exact lt_of_lt_of_le hgt (by exact_mod_cast hle)
    · rcases hb with rfl | hgt
      · exact absurd hdb hp.not_dvd_one
      · have hle : b.minFac ≤ (a * b).minFac := Nat.minFac_le_of_dvd hp.two_le hdb
        exact lt_of_lt_of_le hgt (by exact_mod_cast hle)

private lemma isRough_of_dvd {z : ℝ} {d u : ℕ} (hdu : d ∣ u)
    (hu : u = 1 ∨ z < (u.minFac : ℝ)) : d = 1 ∨ z < (d.minFac : ℝ) := by
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    have hpu : d.minFac ∣ u := dvd_trans (Nat.minFac_dvd d) hdu
    rcases hu with rfl | hgt
    · exact absurd hpu hp.not_dvd_one
    · have hle : u.minFac ≤ d.minFac := Nat.minFac_le_of_dvd hp.two_le hpu
      exact lt_of_lt_of_le hgt (by exact_mod_cast hle)

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a s)
    have hfa := h a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hfs : ∀ i ∈ s, f i ≤ g i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfa (ih h0s hfs) (Finset.prod_nonneg h0s) (le_trans h0a hfa)

private lemma sum_smooth_rpow_le_euler (H : ℕ) (hH : 1 ≤ H) (σ : ℝ) (hσ : 0 < σ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ s ∈ (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ σ)⁻¹ ≤
      ∏ p ∈ P, (1 : ℝ) / (1 - ((p : ℝ) ^ σ)⁻¹) := by
  classical
  induction P using Finset.induction with
  | empty =>
    have hsub : (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ ∅) = {1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty, Finset.mem_singleton]
      constructor
      · intro ⟨⟨hs1, _⟩, hemp⟩
        by_contra hne
        have hp := Nat.minFac_prime hne
        have hmem : s.minFac ∈ s.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd s, by omega⟩
        rw [hemp] at hmem
        simp at hmem
      · rintro rfl; exact ⟨⟨le_rfl, hH⟩, by simp⟩
    rw [hsub, Finset.sum_singleton, Finset.prod_empty, Nat.cast_one, Real.one_rpow, inv_one]
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    set S_new := (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ insert p P)
    set S_old := (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P)
    have hterm_le :
        ∑ s ∈ S_new, ((s : ℝ) ^ σ)⁻¹ ≤
          (∑ k ∈ Finset.range (H + 1), (((p : ℝ) ^ σ)⁻¹) ^ k) *
            ∑ t ∈ S_old, ((t : ℝ) ^ σ)⁻¹ := by
      set f : ℕ → ℕ × ℕ := fun s => (s.factorization p, s / p ^ (s.factorization p))
      have hinj : Set.InjOn f (S_new : Set ℕ) := by
        intro a ha b hb hab
        have hk : a.factorization p = b.factorization p := congrArg Prod.fst hab
        have ht : a / p ^ (a.factorization p) = b / p ^ (b.factorization p) := congrArg Prod.snd hab
        calc
          a = p ^ (a.factorization p) * (a / p ^ (a.factorization p)) :=
                (Nat.mul_div_cancel' (Nat.ordProj_dvd a p)).symm
          _ = p ^ (b.factorization p) * (b / p ^ (b.factorization p)) := by rw [ht, hk]
          _ = b := Nat.mul_div_cancel' (Nat.ordProj_dvd b p)
      have hmaps : S_new.image f ⊆ Finset.range (H + 1) ×ˢ S_old := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        rcases Finset.mem_filter.mp hs with ⟨hsIcc, hspf⟩
        rcases Finset.mem_Icc.mp hsIcc with ⟨hs1, hsH⟩
        have hs0 : s ≠ 0 := by omega
        set k := s.factorization p
        set t := s / p ^ k
        have hpk_dvd : p ^ k ∣ s := Nat.ordProj_dvd s p
        have hpk_le : p ^ k ≤ s := Nat.le_of_dvd (by omega) hpk_dvd
        have hk_lt : k < H + 1 := by
          have h2k : k < 2 ^ k := Nat.lt_two_pow_self
          have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          omega
        have ht1 : 1 ≤ t := Nat.div_pos hpk_le (pow_pos hp.pos k)
        have htH : t ≤ H := le_trans (Nat.div_le_self s _) hsH
        have ht_dvd : t ∣ s := Nat.div_dvd_of_dvd hpk_dvd
        have hnotp : ¬ p ∣ t := by
          intro hpt
          have hpk1 : p ^ (k + 1) ∣ s := by
            rw [pow_succ]
            have hmul : p ^ k * p ∣ p ^ k * t := mul_dvd_mul_left (p ^ k) hpt
            rwa [Nat.mul_div_cancel' hpk_dvd] at hmul
          have hle := (hp.pow_dvd_iff_le_factorization hs0).mp hpk1
          omega
        have htpf : t.primeFactors ⊆ P := by
          intro q hq
          have hq_in : q ∈ insert p P := hspf (Nat.primeFactors_mono ht_dvd hs0 hq)
          rcases Finset.mem_insert.mp hq_in with rfl | hqP
          · exact absurd (Nat.dvd_of_mem_primeFactors hq) hnotp
          · exact hqP
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htH⟩, htpf⟩⟩
      have hval : ∀ s ∈ S_new,
          (((p : ℝ) ^ σ)⁻¹) ^ (f s).1 * (((f s).2 : ℝ) ^ σ)⁻¹ = ((s : ℝ) ^ σ)⁻¹ := by
        intro s hs
        set k := s.factorization p
        set t := s / p ^ k
        have hs_eq : p ^ k * t = s := Nat.mul_div_cancel' (Nat.ordProj_dvd s p)
        have hs_real : ((p : ℝ) ^ k) * (t : ℝ) = (s : ℝ) := by exact_mod_cast hs_eq
        rw [← hs_real, Real.mul_rpow (by positivity) (by positivity), mul_inv,
          ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) σ,
          Real.rpow_mul (by positivity), Real.rpow_natCast, inv_pow]
      calc
        ∑ s ∈ S_new, ((s : ℝ) ^ σ)⁻¹
            = ∑ s ∈ S_new, ((((p : ℝ) ^ σ)⁻¹) ^ (f s).1 * (((f s).2 : ℝ) ^ σ)⁻¹) :=
                Finset.sum_congr rfl fun s hs => (hval s hs).symm
        _ = ∑ x ∈ S_new.image f, ((((p : ℝ) ^ σ)⁻¹) ^ x.1 * ((x.2 : ℝ) ^ σ)⁻¹) :=
                (Finset.sum_image (f := fun x : ℕ × ℕ => (((p : ℝ) ^ σ)⁻¹) ^ x.1 * ((x.2 : ℝ) ^ σ)⁻¹)
                  (g := f) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ x ∈ Finset.range (H + 1) ×ˢ S_old, ((((p : ℝ) ^ σ)⁻¹) ^ x.1 * ((x.2 : ℝ) ^ σ)⁻¹) :=
                Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
        _ = (∑ k ∈ Finset.range (H + 1), (((p : ℝ) ^ σ)⁻¹) ^ k) *
              ∑ t ∈ S_old, ((t : ℝ) ^ σ)⁻¹ := by
                simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    have hgeom : ∑ k ∈ Finset.range (H + 1), (((p : ℝ) ^ σ)⁻¹) ^ k ≤
        (1 : ℝ) / (1 - ((p : ℝ) ^ σ)⁻¹) := by
      set r := ((p : ℝ) ^ σ)⁻¹
      have hr0 : 0 ≤ r := by positivity
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hpσ : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
      have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hpσ
      rw [geom_sum_eq hr1.ne]
      have h1r : 0 < 1 - r := by linarith
      have hne : r - 1 = -(1 - r) := by ring
      rw [hne, div_neg, ← neg_div, neg_sub]
      refine div_le_div_of_nonneg_right ?_ h1r.le
      have : 0 ≤ r ^ (H + 1) := pow_nonneg hr0 _
      linarith
    rw [Finset.prod_insert hpP]
    refine le_trans hterm_le ?_
    exact mul_le_mul hgeom (ih hP')
      (Finset.sum_nonneg fun _ _ => by positivity)
      (by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hpσ : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
        have hr1 : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpσ
        have hpos : 0 < 1 - ((p : ℝ) ^ σ)⁻¹ := by linarith
        positivity)

private lemma rankin_euler_bound {H : ℕ} (hH : 1 ≤ H) {L : ℝ} (hL16 : 16 ≤ L) :
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let η := L ^ (-(3 : ℝ) / 4)
    let P := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
    ∑ s ∈ (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ (1 - η))⁻¹ ≤
      64 * Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ) := by
  classical
  intro z η P
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  have hηpos : 0 < η := Real.rpow_pos_of_pos hLpos _
  have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
    have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hL34 : (8 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := by
    rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
  have hηhalf : η ≤ 1 / 2 := by
    have hinv : η = (L ^ ((3 : ℝ) / 4))⁻¹ := by
      have : -(3 : ℝ) / 4 = -((3 : ℝ) / 4) := by ring
      rw [show η = L ^ (-(3 : ℝ) / 4) from rfl, this, Real.rpow_neg hLpos.le]
    rw [hinv]
    have : (L ^ ((3 : ℝ) / 4))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL34
    linarith
  have hσpos : 0 < 1 - η := by linarith
  have hz4 : (4 : ℝ) ≤ z := by
    have h4e : (4 : ℝ) ≤ Real.exp 8 := by
      have h1 := Real.add_one_le_exp (8 : ℝ); linarith
    exact le_trans h4e (Real.exp_le_exp.mpr hL34)
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hE := sum_smooth_rpow_le_euler H hH (1 - η) hσpos P hPprime
  set P_small := P.filter (· ≤ 6)
  set P_large := P.filter (fun p => ¬ p ≤ 6)
  have hpos_term : ∀ p ∈ P, 0 ≤ (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) := by
    intro p hp
    have hpr := hPprime p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
    have hpσ : (1 : ℝ) < (p : ℝ) ^ (1 - η) := Real.one_lt_rpow hp1 hσpos
    have : ((p : ℝ) ^ (1 - η))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpσ
    have : 0 < 1 - ((p : ℝ) ^ (1 - η))⁻¹ := by linarith
    positivity
  have hsplit : ∏ p ∈ P, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) =
      (∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) *
        (∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) :=
    (Finset.prod_filter_mul_prod_filter_not P (· ≤ 6) _).symm
  have hsmall : ∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤ 64 := by
    have hsub : P_small ⊆ ({2, 3, 5} : Finset ℕ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp6⟩
      have hpr := hPprime p hpP
      have hp2 := hpr.two_le
      have : p = 2 ∨ p = 3 ∨ p = 5 := by
        interval_cases p
        · left; rfl
        · right; left; rfl
        · exfalso; exact absurd hpr (by decide)
        · right; right; rfl
        · exfalso; exact absurd hpr (by decide)
      simpa using this
    have hfactor : ∀ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤ 4 := by
      intro p hp
      have hpr := hPprime p (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hpow : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (p : ℝ) ^ (1 - η) := by
        calc
          (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 - η) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ (p : ℝ) ^ (1 - η) := Real.rpow_le_rpow (by norm_num) hp2 hσpos.le
      have hsqrt2 : (4 : ℝ) / 3 < (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : ((4 : ℝ) / 3) ^ (2 : ℕ) < ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]
      have hinv : ((p : ℝ) ^ (1 - η))⁻¹ ≤ 3 / 4 := by
        have : ((p : ℝ) ^ (1 - η))⁻¹ ≤ ((4 : ℝ) / 3)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        linarith
      have hpos : 0 < 1 - ((p : ℝ) ^ (1 - η))⁻¹ := by linarith
      rw [div_le_iff₀ hpos]; linarith
    have hcard : P_small.card ≤ 3 := le_trans (Finset.card_le_card hsub) (by decide)
    calc
      ∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)
          ≤ ∏ _p ∈ P_small, (4 : ℝ) :=
            prod_le_prod_nonneg (fun p hp => hpos_term p (Finset.mem_filter.mp hp).1) hfactor
      _ = (4 : ℝ) ^ P_small.card := by simp
      _ ≤ (4 : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ (by norm_num) hcard
      _ = 64 := by norm_num
  have hlarge : ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤
      Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ) := by
    have hfactor : ∀ p ∈ P_large,
        (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤ Real.exp (2 * Real.exp 1 / (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp7⟩
      have hp_le_z : (p : ℝ) ≤ z :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2)
          (Nat.floor_le (by positivity))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp_ge7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 7 ≤ p)
      have hpη : (p : ℝ) ^ η ≤ Real.exp 1 := by
        have h1 : (p : ℝ) ^ η ≤ z ^ η := Real.rpow_le_rpow hp_pos.le hp_le_z hηpos.le
        have hzη : z ^ η = Real.exp 1 := by
          show (Real.exp (L ^ ((3 : ℝ) / 4))) ^ (L ^ (-(3 : ℝ) / 4)) = Real.exp 1
          rw [← Real.exp_mul, ← Real.rpow_add hLpos]
          norm_num
        linarith
      set x := ((p : ℝ) ^ (1 - η))⁻¹
      have hx_eq : x = (p : ℝ) ^ η / (p : ℝ) := by
        rw [show x = ((p : ℝ) ^ (1 - η))⁻¹ from rfl, Real.rpow_sub hp_pos, Real.rpow_one, inv_div]
      have hx_le : x ≤ Real.exp 1 / (p : ℝ) := by
        rw [hx_eq]; exact div_le_div_of_nonneg_right hpη hp_pos.le
      have hx_half : x ≤ 1 / 2 := by
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have : Real.exp 1 / (p : ℝ) ≤ 3 / 7 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num)]; nlinarith
        linarith
      have hx0 : 0 ≤ x := by positivity
      have h1x : 0 < 1 - x := by linarith
      have hexp_le : (1 : ℝ) / (1 - x) ≤ Real.exp (2 * x) := by
        rw [div_le_iff₀ h1x]
        have hadd := Real.add_one_le_exp (2 * x)
        nlinarith
      have h2x : 2 * x ≤ 2 * Real.exp 1 / (p : ℝ) := by
        have := mul_le_mul_of_nonneg_left hx_le (by norm_num : (0 : ℝ) ≤ 2)
        rwa [mul_div_assoc'] at this
      exact le_trans hexp_le (Real.exp_le_exp.mpr h2x)
    have hprod_le : ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤
        Real.exp (2 * Real.exp 1 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
      calc
        ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)
            ≤ ∏ p ∈ P_large, Real.exp (2 * Real.exp 1 / (p : ℝ)) :=
              prod_le_prod_nonneg (fun p hp => hpos_term p (Finset.mem_filter.mp hp).1) hfactor
        _ = Real.exp (∑ p ∈ P_large, 2 * Real.exp 1 / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ = Real.exp (2 * Real.exp 1 * ∑ p ∈ P_large, (1 : ℝ) / (p : ℝ)) := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ Real.exp (2 * Real.exp 1 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
                (by positivity)
    have hsum_p : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ Real.log L + 30 := by
      have hfl4 : 4 ≤ ⌊z⌋₊ := Nat.le_floor hz4
      have hsubP : P ⊆ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
        rcases Finset.mem_Icc.mp hI with ⟨h2, hhi⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hpr⟩
      have hrec := (reciprocal_prime_sum_Icc_bounds ⌊z⌋₊ hfl4).2
      have hlogfl : Real.log (⌊z⌋₊ : ℝ) ≤ L ^ ((3 : ℝ) / 4) := by
        have hpos : (0 : ℝ) < (⌊z⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊z⌋₊)
        calc Real.log (⌊z⌋₊ : ℝ) ≤ Real.log z := Real.log_le_log hpos (Nat.floor_le (by positivity))
          _ = L ^ ((3 : ℝ) / 4) := Real.log_exp _
      have hlogfl_pos : (0 : ℝ) < Real.log (⌊z⌋₊ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊z⌋₊))
      have hll : Real.log (Real.log (⌊z⌋₊ : ℝ)) ≤ Real.log L := by
        calc Real.log (Real.log (⌊z⌋₊ : ℝ))
            ≤ Real.log (L ^ ((3 : ℝ) / 4)) := Real.log_le_log hlogfl_pos hlogfl
          _ = ((3 : ℝ) / 4) * Real.log L := Real.log_rpow hLpos _
          _ ≤ Real.log L := by
              have : 0 ≤ Real.log L := Real.log_nonneg hL1.le
              linarith
      calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => by positivity
        _ ≤ Real.log (Real.log (⌊z⌋₊ : ℝ)) + 30 := hrec
        _ ≤ Real.log L + 30 := by linarith
    have h2e : 2 * Real.exp 1 ≤ 24 := by linarith [Real.exp_one_lt_d9]
    calc
      ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)
          ≤ Real.exp (2 * Real.exp 1 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := hprod_le
      _ ≤ Real.exp (2 * Real.exp 1 * (Real.log L + 30)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_p (by positivity))
      _ = Real.exp (2 * Real.exp 1 * 30) * Real.exp ((2 * Real.exp 1) * Real.log L) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (2 * Real.exp 1 * 30) * L ^ (2 * Real.exp 1) := by
            rw [Real.rpow_def_of_pos hLpos, mul_comm (Real.log L)]
      _ ≤ Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1.le h2e) (by positivity)
  calc
    ∑ s ∈ (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ (1 - η))⁻¹
        ≤ ∏ p ∈ P, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) := hE
    _ = (∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) *
          (∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) := hsplit
    _ ≤ 64 * (Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ)) :=
          mul_le_mul hsmall hlarge
            (Finset.prod_nonneg fun p hp => hpos_term p (Finset.mem_filter.mp hp).1) (by norm_num)
    _ = 64 * Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ) := by ring

private lemma rankin_smooth_tail_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
      let L := Real.log (H : ℝ)
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) ≤
        C * (H : ℝ) / L ^ A := by
  classical
  set Pexp : ℝ := 4 * (A + 25)
  have hPpos : 0 < Pexp := by positivity
  set K₀ : ℝ := (((Nat.ceil Pexp).factorial : ℝ) + 1) * ((100 : ℝ) ^ Pexp)
  have hK₀pos : 0 < K₀ := by positivity
  set C₀ : ℝ := 2 * 64 * Real.exp (2 * Real.exp 1 * 30) * K₀
  have hC₀pos : 0 < C₀ := by positivity
  set H₀ : ℕ := max (2 ^ 200) (Nat.ceil (Real.exp 16))
  have hH₀4 : 4 ≤ H₀ := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨C₀, hC₀pos, H₀, hH₀4, fun H hH => ?_⟩
  intro L z W
  have hH200 : 2 ^ 200 ≤ H := le_trans (le_max_left _ _) hH
  have hHexp16 : Real.exp 16 ≤ (H : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hH)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL16 : (16 : ℝ) ≤ L := by
    have := Real.log_le_log (Real.exp_pos 16) hHexp16
    rwa [Real.log_exp] at this
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  set η : ℝ := L ^ (-(3 : ℝ) / 4)
  have hηpos : 0 < η := Real.rpow_pos_of_pos hLpos _
  have hηhalf : η ≤ 1 / 2 := by
    have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
      have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hL34 : (8 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := by
      rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
    have hinv : η = (L ^ ((3 : ℝ) / 4))⁻¹ := by
      have : -(3 : ℝ) / 4 = -((3 : ℝ) / 4) := by ring
      rw [show η = L ^ (-(3 : ℝ) / 4) from rfl, this, Real.rpow_neg hLpos.le]
    rw [hinv]
    have : (L ^ ((3 : ℝ) / 4))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL34
    linarith
  have hH100_ge4 : (4 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    have h4 : (4 : ℝ) = ((2 ^ 200 : ℕ) : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hH200) (by norm_num)
  have hWge : (H : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (W : ℝ) := by
    have hlt : (H : ℝ) ^ ((1 : ℝ) / 100) - 1 < (W : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hWpos : (0 : ℝ) < (W : ℝ) := by linarith
  set P := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  set S_sm := (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P)
  have hmarkov :
      (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) ≤
        (H : ℝ) * ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, ((s : ℝ) ^ (1 - η))⁻¹ := by
    have h1 :
        (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) ≤
          ∑ n ∈ Finset.Ioo 0 H, ((smoothPart z n : ℝ) / (W : ℝ)) ^ η := by
      have hcard :
          (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) =
            ∑ _n ∈ (Finset.Ioo 0 H).filter (fun n => W < smoothPart z n), (1 : ℝ) := by simp
      rw [hcard]
      refine le_trans (Finset.sum_le_sum fun n hn => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      have hgt : (W : ℝ) < (smoothPart z n : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn).2
      have hge1 : (1 : ℝ) ≤ (smoothPart z n : ℝ) / (W : ℝ) := by
        rw [one_le_div hWpos]; exact hgt.le
      exact Real.one_le_rpow hge1 hηpos.le
    have h2 :
        ∑ n ∈ Finset.Ioo 0 H, ((smoothPart z n : ℝ) / (W : ℝ)) ^ η ≤
          ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, (s : ℝ) ^ η * ((H : ℝ) / (s : ℝ)) := by
      have hrewrite :
          ∑ n ∈ Finset.Ioo 0 H, ((smoothPart z n : ℝ) / (W : ℝ)) ^ η =
            ((W : ℝ) ^ η)⁻¹ * ∑ n ∈ Finset.Ioo 0 H, (smoothPart z n : ℝ) ^ η := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Real.div_rpow (by positivity) hWpos.le, div_eq_inv_mul]
      rw [hrewrite]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmaps : ∀ n ∈ Finset.Ioo 0 H, smoothPart z n ∈ S_sm := by
        intro n hn
        rcases Finset.mem_Ioo.mp hn with ⟨hn0, hnH⟩
        have hs_pos : 0 < smoothPart z n := smoothPart_pos (by omega)
        have hs_dvd : smoothPart z n ∣ n := ⟨roughPart z n, (smoothPart_mul_roughPart z n).symm⟩
        have hs_le : smoothPart z n ≤ H := le_trans (Nat.le_of_dvd hn0 hs_dvd) hnH.le
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, fun p hp => ?_⟩
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hpdvd := Nat.dvd_of_mem_primeFactors hp
        have hple := smoothPart_prime_le hprime hpdvd (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, Nat.le_floor hple⟩, hprime⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun s hs => ?_
      have hfib_eq :
          ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n = s), (smoothPart z n : ℝ) ^ η =
            (((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).card : ℝ) * (s : ℝ) ^ η := by
        rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]]
        simp
      rw [hfib_eq, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      have hcard_le : ((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).card ≤ H / s := by
        have hsub : ((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).image (· / s) ⊆
            Finset.Icc 1 (H / s) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
          rcases Finset.mem_filter.mp hn with ⟨hnI, hseq⟩
          rcases Finset.mem_Ioo.mp hnI with ⟨hn0, hnH⟩
          have hdvd : s ∣ n := ⟨roughPart z n, by rw [← hseq, smoothPart_mul_roughPart]⟩
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdvd) (by omega),
            Nat.div_le_div_right hnH.le⟩
        have hinj : Set.InjOn (· / s) (((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)) : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          have hda : s ∣ a := ⟨roughPart z a, by rw [← (Finset.mem_filter.mp ha).2, smoothPart_mul_roughPart]⟩
          have hdb : s ∣ b := ⟨roughPart z b, by rw [← (Finset.mem_filter.mp hb).2, smoothPart_mul_roughPart]⟩
          calc a = s * (a / s) := (Nat.mul_div_cancel' hda).symm
            _ = s * (b / s) := by rw [hab]
            _ = b := Nat.mul_div_cancel' hdb
        calc
          ((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).card
              = (((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).image (· / s)).card :=
                  (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (H / s)).card := Finset.card_le_card hsub
          _ = H / s := by simp
      exact le_trans (by exact_mod_cast hcard_le) (Nat.cast_div_le)
    have h3 :
        ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, (s : ℝ) ^ η * ((H : ℝ) / (s : ℝ)) =
          (H : ℝ) * ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, ((s : ℝ) ^ (1 - η))⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hspos : (0 : ℝ) < (s : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega : 0 < s)
      rw [Real.rpow_sub hspos, Real.rpow_one, inv_div]
      ring
    linarith [h1, h2, h3]
  have heuler := rankin_euler_bound (by omega : 1 ≤ H) hL16
  have hW_inv : ((W : ℝ) ^ η)⁻¹ ≤ 2 * K₀ / L ^ (A + 25) := by
    have hWlow : (1 : ℝ) / 2 * Real.exp (L ^ ((1 : ℝ) / 4) / 100) ≤ (W : ℝ) ^ η := by
      have h1 : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ η ≤ (W : ℝ) ^ η :=
        Real.rpow_le_rpow (by positivity) hWge hηpos.le
      have h2 : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ η =
          ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ η / (2 : ℝ) ^ η :=
        Real.div_rpow (by positivity) (by norm_num) _
      have h2η : (2 : ℝ) ^ η ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : η ≤ 1)
      have hHη : ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ η = Real.exp (L ^ ((1 : ℝ) / 4) / 100) := by
        rw [← Real.rpow_mul hHpos.le, Real.rpow_def_of_pos hHpos]
        congr 1
        have hmul : L * (1 / 100 * L ^ (-(3 : ℝ) / 4)) = (L ^ (1 : ℝ) * L ^ (-(3 : ℝ) / 4)) / 100 := by
          rw [Real.rpow_one]; ring
        rw [hmul, ← Real.rpow_add hLpos]
        norm_num
      have h3 : Real.exp (L ^ ((1 : ℝ) / 4) / 100) / 2 ≤
          Real.exp (L ^ ((1 : ℝ) / 4) / 100) / (2 : ℝ) ^ η :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.rpow_pos_of_pos (by norm_num) _) h2η
      rw [h2, hHη] at h1
      linarith [h1, h3]
    have hcrush : L ^ (A + 25) ≤ K₀ * Real.exp (L ^ ((1 : ℝ) / 4) / 100) := by
      have hx : 0 ≤ L ^ ((1 : ℝ) / 4) / 100 := by positivity
      have hraw := rpow_le_const_mul_exp hx hPpos.le
      have hmul : (L ^ ((1 : ℝ) / 4) / 100) ^ Pexp = L ^ (A + 25) / (100 : ℝ) ^ Pexp := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hLpos.le]
        congr 1; congr 1; simp only [Pexp]; ring
      rw [hmul, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)] at hraw
      have hexp1 : (1 : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 4) / 100) := Real.one_le_exp hx
      calc
        L ^ (A + 25)
            ≤ (((Nat.ceil Pexp).factorial : ℝ) * Real.exp (L ^ ((1 : ℝ) / 4) / 100) + 1) *
                (100 : ℝ) ^ Pexp := hraw
        _ ≤ (((Nat.ceil Pexp).factorial : ℝ) * Real.exp (L ^ ((1 : ℝ) / 4) / 100) +
              Real.exp (L ^ ((1 : ℝ) / 4) / 100)) * (100 : ℝ) ^ Pexp := by gcongr
        _ = K₀ * Real.exp (L ^ ((1 : ℝ) / 4) / 100) := by simp only [K₀]; ring
    have hWeta_pos : 0 < (W : ℝ) ^ η := Real.rpow_pos_of_pos hWpos _
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _), inv_mul_le_iff₀ hWeta_pos]
    calc
      L ^ (A + 25) ≤ K₀ * Real.exp (L ^ ((1 : ℝ) / 4) / 100) := hcrush
      _ = 2 * K₀ * ((1 : ℝ) / 2 * Real.exp (L ^ ((1 : ℝ) / 4) / 100)) := by ring
      _ ≤ 2 * K₀ * (W : ℝ) ^ η := by gcongr
      _ = (W : ℝ) ^ η * (2 * K₀) := by ring
  have hL_ratio : L ^ (24 : ℝ) / L ^ (A + 25) ≤ (1 : ℝ) / L ^ A := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul,
      ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  calc
    (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ)
        ≤ (H : ℝ) * ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, ((s : ℝ) ^ (1 - η))⁻¹ := hmarkov
    _ ≤ (H : ℝ) * (2 * K₀ / L ^ (A + 25)) * (64 * Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ)) := by
          gcongr
    _ = C₀ * (H : ℝ) * (L ^ (24 : ℝ) / L ^ (A + 25)) := by simp only [C₀]; ring
    _ ≤ C₀ * (H : ℝ) * ((1 : ℝ) / L ^ A) := by gcongr
    _ = C₀ * (H : ℝ) / L ^ A := by ring

private lemma card_filter_rank_lt (S : Finset ℕ) (m : ℕ) (hm : m ≤ S.card) :
    (S.filter (fun j => (S.filter (· < j)).card < m)).card = m := by
  classical
  have hcard : ∀ (T : Finset ℕ) (r : ℕ), r ≤ T.card →
      (T.filter (fun j => (T.filter (· < j)).card < r)).card = r := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro r hr
      by_cases hT : T = ∅
      · subst hT; simp at hr; subst hr; simp
      · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
        set M := T.max' hne
        have hMT : M ∈ T := Finset.max'_mem T hne
        set T' := T.erase M
        have hT'sub : T' ⊂ T := Finset.erase_ssubset hMT
        have hT'card : T'.card + 1 = T.card := by
          have := Finset.card_erase_add_one hMT; omega
        have hlt_M : ∀ j ∈ T', j < M := fun j hj =>
          lt_of_le_of_ne (Finset.le_max' T j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
        have hrank_eq : ∀ j ∈ T', (T.filter (· < j)).card = (T'.filter (· < j)).card := by
          intro j hj
          congr 1
          ext x
          simp only [Finset.mem_filter, T', Finset.mem_erase]
          constructor
          · intro ⟨hxT, hxj⟩
            refine ⟨⟨?_, hxT⟩, hxj⟩
            rintro rfl
            have := hlt_M j hj; omega
          · intro ⟨⟨_, hxT⟩, hxj⟩; exact ⟨hxT, hxj⟩
        have hrank_M : (T.filter (· < M)).card = T'.card := by
          have : T.filter (· < M) = T' := by
            ext x
            simp only [Finset.mem_filter, T', Finset.mem_erase]
            constructor
            · intro ⟨hxT, hxM⟩; exact ⟨ne_of_lt hxM, hxT⟩
            · intro ⟨hxne, hxT⟩; exact ⟨hxT, lt_of_le_of_ne (Finset.le_max' T x hxT) hxne⟩
          rw [this]
        by_cases hreq : r = T.card
        · subst hreq
          have hall : T.filter (fun j => (T.filter (· < j)).card < T.card) = T := by
            refine Finset.filter_true_of_mem fun j hj => ?_
            have hss : T.filter (· < j) ⊂ T := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
              have hmem : j ∈ T.filter (· < j) := heq.symm ▸ hj
              exact lt_irrefl j (Finset.mem_filter.mp hmem).2
            exact Finset.card_lt_card hss
          rw [hall]
        · have hr' : r ≤ T'.card := by omega
          have hfilt_eq : T.filter (fun j => (T.filter (· < j)).card < r) =
              T'.filter (fun j => (T'.filter (· < j)).card < r) := by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · intro ⟨hjT, hjr⟩
              by_cases hjM : j = M
              · subst hjM; rw [hrank_M] at hjr; omega
              · have hjT' : j ∈ T' := Finset.mem_erase.mpr ⟨hjM, hjT⟩
                rw [hrank_eq j hjT'] at hjr
                exact ⟨hjT', hjr⟩
            · intro ⟨hjT', hjr⟩
              exact ⟨Finset.mem_of_mem_erase hjT', by rwa [hrank_eq j hjT']⟩
          rw [hfilt_eq]
          exact ih T' hT'sub r hr'
  exact hcard S m hm

private lemma card_powersetCard_B_le {H : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (m : ℕ) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    (((Finset.range B).powersetCard m).card : ℝ) ≤ ((m.factorial : ℝ) + 1) * L := by
  intro L B
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL.le
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2log2 : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hB_le : (B : ℝ) ≤ Real.log L := by
    have h12 : 0 ≤ 1 / 2 - ε / 4 := by linarith
    have h1 : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
      Nat.floor_le (by positivity)
    have h2 : (1 / 2 - ε / 4) / Real.log 2 ≤ 1 := by
      rw [div_le_one hlog2]; linarith
    have h3 : (1 / 2 - ε / 4) * Real.log L / Real.log 2 =
        ((1 / 2 - ε / 4) / Real.log 2) * Real.log L := by ring
    rw [h3] at h1
    nlinarith
  have hchoose : B.choose m ≤ B ^ m := Nat.choose_le_pow B m
  have hcard : ((Finset.range B).powersetCard m).card = B.choose m := by simp
  rw [hcard]
  have hpow : (B.choose m : ℝ) ≤ (Real.log L) ^ (m : ℝ) := by
    calc
      (B.choose m : ℝ) ≤ ((B ^ m : ℕ) : ℝ) := by exact_mod_cast hchoose
      _ = (B : ℝ) ^ m := by push_cast; rfl
      _ = (B : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Real.log L) ^ (m : ℝ) := Real.rpow_le_rpow (by positivity) hB_le (by positivity)
  have hraw := rpow_le_const_mul_exp hlogL0 (by positivity : (0 : ℝ) ≤ (m : ℝ))
  rw [Nat.ceil_natCast, Real.exp_log hLpos] at hraw
  linarith

private noncomputable def patBlock (ε : ℝ) (H : ℕ) (J : Finset ℕ) (n : ℕ) : Prop :=
  let B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  let S := (Finset.range B).filter (fun j => hitBlock ε H j n)
  S.filter (fun j => (S.filter (· < j)).card < J.card) = J

private lemma hitBlock_iff_mem_prPj (ε : ℝ) (H j n : ℕ) :
    hitBlock ε H j n ↔ ∃ p ∈ prPj ε H j, p ∣ n := by
  unfold hitBlock prPj
  constructor
  · rintro ⟨p, hp, hpH, hlo, hhi, hpn⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp, hpH⟩, hpn⟩
    · exact Nat.floor_lt (Real.exp_pos _).le |>.mpr hlo
    · exact Nat.le_floor hhi
  · rintro ⟨p, hp, hpn⟩
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr, hpH⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    refine ⟨p, hpr, hpH, ?_, ?_, hpn⟩
    · exact (Nat.floor_lt (Real.exp_pos _).le).mp hlo
    · exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hhi

private lemma patBlock_iff_hit_avoid (ε : ℝ) (H : ℕ) (J : Finset ℕ) (n : ℕ)
    (hJsub : J ⊆ Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hJne : J.Nonempty) :
    patBlock ε H J n ↔
      (∀ j ∈ J, hitBlock ε H j n) ∧ (∀ j ∈ (Finset.range (J.max' hJne)) \ J, ¬ hitBlock ε H j n) := by
  classical
  set B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  set S := (Finset.range B).filter (fun j => hitBlock ε H j n)
  set jmax := J.max' hJne
  have hjmaxJ : jmax ∈ J := Finset.max'_mem J hJne
  have hjmaxB : jmax < B := Finset.mem_range.mp (hJsub hjmaxJ)
  unfold patBlock
  dsimp only
  change S.filter (fun j => (S.filter (· < j)).card < J.card) = J ↔ _
  constructor
  · intro hpat
    refine ⟨fun j hj => ?_, fun j hj hhit => ?_⟩
    · have hjS : j ∈ S := (Finset.mem_filter.mp (hpat.symm ▸ hj)).1
      exact (Finset.mem_filter.mp hjS).2
    · rcases Finset.mem_sdiff.mp hj with ⟨hjr, hjnotJ⟩
      have hjjm : j < jmax := Finset.mem_range.mp hjr
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hjjm hjmaxB), hhit⟩
      have hsub_lt : S.filter (· < j) ⊆ S.filter (· < jmax) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxj⟩
        exact Finset.mem_filter.mpr ⟨hxS, lt_trans hxj hjjm⟩
      have hcard_le : (S.filter (· < j)).card ≤ (S.filter (· < jmax)).card :=
        Finset.card_le_card hsub_lt
      have hjmax_in : jmax ∈ S.filter (fun j => (S.filter (· < j)).card < J.card) :=
        hpat.symm ▸ hjmaxJ
      have hjm_lt : (S.filter (· < jmax)).card < J.card :=
        (Finset.mem_filter.mp hjmax_in).2
      have hj_in : j ∈ S.filter (fun i => (S.filter (· < i)).card < J.card) :=
        Finset.mem_filter.mpr ⟨hjS, lt_of_le_of_lt hcard_le hjm_lt⟩
      rw [hpat] at hj_in
      exact hjnotJ hj_in
  · rintro ⟨hhit, havoid⟩
    have hJS : J ⊆ S := fun j hj => Finset.mem_filter.mpr ⟨hJsub hj, hhit j hj⟩
    have hS_lt_eq : ∀ j ∈ J, S.filter (· < j) = J.filter (· < j) := by
      intro j hj
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxS, hxj⟩
        have hxlt : x < jmax := lt_of_lt_of_le hxj (Finset.le_max' J j hj)
        by_contra hxnot
        have hxnotJ : x ∉ J := fun h => hxnot ⟨h, hxj⟩
        exact havoid x (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hxlt, hxnotJ⟩)
          (Finset.mem_filter.mp hxS).2
      · rintro ⟨hxJ, hxj⟩; exact ⟨hJS hxJ, hxj⟩
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hjS, hjcard⟩
      by_contra hjnotJ
      by_cases hjm : j < jmax
      · exact havoid j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hjm, hjnotJ⟩)
          (Finset.mem_filter.mp hjS).2
      · have hjm_lt : jmax < j := by
          have : j ≠ jmax := fun heq => hjnotJ (heq ▸ hjmaxJ)
          omega
        have hJsub_lt : J ⊆ S.filter (· < j) := fun x hx =>
          Finset.mem_filter.mpr ⟨hJS hx, lt_of_le_of_lt (Finset.le_max' J x hx) hjm_lt⟩
        have := Finset.card_le_card hJsub_lt
        omega
    · intro hjJ
      refine ⟨hJS hjJ, ?_⟩
      rw [hS_lt_eq j hjJ]
      have hss : J.filter (· < j) ⊂ J := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have : j ∈ J.filter (· < j) := heq.symm ▸ hjJ
        exact lt_irrefl j (Finset.mem_filter.mp this).2
      exact Finset.card_lt_card hss

private lemma typBlock_iff_exists_unique_patBlock (ε : ℝ) (K H n : ℕ) :
    let B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
    typBlock ε K H n ↔
      ∃! J, J ∈ (Finset.range B).powersetCard (3 * K) ∧ patBlock ε H J n := by
  classical
  intro B
  set S := (Finset.range B).filter (fun j => hitBlock ε H j n)
  constructor
  · intro htyp
    set J₀ := S.filter (fun j => (S.filter (· < j)).card < 3 * K)
    have hJ₀card : J₀.card = 3 * K := card_filter_rank_lt S (3 * K) htyp
    have hJ₀sub : J₀ ⊆ Finset.range B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    refine ⟨J₀, ⟨Finset.mem_powersetCard.mpr ⟨hJ₀sub, hJ₀card⟩, ?_⟩, ?_⟩
    · unfold patBlock; dsimp only; rw [hJ₀card]
    · rintro J ⟨hJmem, hJpat⟩
      have hJcard : J.card = 3 * K := (Finset.mem_powersetCard.mp hJmem).2
      unfold patBlock at hJpat; dsimp only at hJpat
      rw [hJcard] at hJpat
      exact hJpat.symm
  · rintro ⟨J, ⟨hJmem, hJpat⟩, _⟩
    have hJcard : J.card = 3 * K := (Finset.mem_powersetCard.mp hJmem).2
    unfold patBlock at hJpat; dsimp only at hJpat
    have hsub : J ⊆ S := by
      rw [← hJpat]; exact Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    unfold typBlock; dsimp only
    change 3 * K ≤ S.card
    omega

private lemma patBlock_indicator_inclusion_exclusion (ε : ℝ) (H : ℕ) (J : Finset ℕ) (n : ℕ)
    (hJsub : J ⊆ Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hJne : J.Nonempty) :
    (if patBlock ε H J n then (1 : ℝ) else 0) =
      ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
        (if ∀ p ∈ (((Finset.range (J.max' hJne)) \ J) ∪ T).biUnion (prPj ε H), ¬ p ∣ n then (1 : ℝ) else 0) := by
  classical
  rw [patBlock_iff_hit_avoid ε H J n hJsub hJne]
  set A := (Finset.range (J.max' hJne)) \ J
  trans ((if ∀ j ∈ A, ¬ hitBlock ε H j n then (1 : ℝ) else 0) *
      ∏ j ∈ J, (1 - (if ¬ hitBlock ε H j n then (1 : ℝ) else 0)))
  · split_ifs with h1 h2 h2
    · rw [one_mul]; symm
      refine Finset.prod_eq_one fun j hj => ?_
      have hh := h1.1 j hj
      simp only [hh, not_true_eq_false, ↓reduceIte, sub_zero]
    · exact absurd h1.2 h2
    · rw [one_mul]; symm
      have hnJ : ¬ ∀ j ∈ J, hitBlock ε H j n := fun hJ => h1 ⟨hJ, h2⟩
      push Not at hnJ
      rcases hnJ with ⟨j₀, hj₀, hnhit⟩
      refine Finset.prod_eq_zero hj₀ ?_
      simp only [hnhit, not_false_eq_true, ↓reduceIte, sub_self]
    · simp
  rw [prod_one_sub_eq_powerset J (fun j => if ¬ hitBlock ε H j n then (1 : ℝ) else 0),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hprodT : (∏ j ∈ T, (if ¬ hitBlock ε H j n then (1 : ℝ) else 0)) =
      if ∀ j ∈ T, ¬ hitBlock ε H j n then (1 : ℝ) else 0 := by
    split_ifs with hT
    · exact Finset.prod_eq_one fun j hj => by
        have h1 := hT j hj
        simp only [h1, not_false_eq_true, ↓reduceIte]
    · push Not at hT
      rcases hT with ⟨j₀, hj₀, hhit⟩
      exact Finset.prod_eq_zero hj₀ (by simp only [hhit, not_true_eq_false, ↓reduceIte])
  rw [hprodT]
  have hiff : ((∀ j ∈ A, ¬ hitBlock ε H j n) ∧ (∀ j ∈ T, ¬ hitBlock ε H j n)) ↔
      (∀ p ∈ (A ∪ T).biUnion (prPj ε H), ¬ p ∣ n) := by
    constructor
    · rintro ⟨hA, hT⟩ p hp hpn
      rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
      have hhit : hitBlock ε H j n := (hitBlock_iff_mem_prPj ε H j n).mpr ⟨p, hpj, hpn⟩
      rcases Finset.mem_union.mp hj with hjA | hjT
      · exact hA j hjA hhit
      · exact hT j hjT hhit
    · intro hno
      refine ⟨fun j hjA hhit => ?_, fun j hjT hhit => ?_⟩
      · rcases (hitBlock_iff_mem_prPj ε H j n).mp hhit with ⟨p, hpj, hpn⟩
        exact hno p (Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_left _ hjA, hpj⟩) hpn
      · rcases (hitBlock_iff_mem_prPj ε H j n).mp hhit with ⟨p, hpj, hpn⟩
        exact hno p (Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_right _ hjT, hpj⟩) hpn
  split_ifs with hA hT hR hR hT hR hR
  · ring
  · exact absurd (hiff.mp ⟨hA, hT⟩) hR
  · exact absurd (hiff.mpr hR).2 hT
  · ring
  · exact absurd (hiff.mpr hR).1 hA
  · ring
  · exact absurd (hiff.mpr hR).1 hA
  · ring

private lemma sum_moebius_divisors_real (v : ℕ) :
    ∑ d ∈ v.divisors, (ArithmeticFunction.moebius d : ℝ) = if v = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f v)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  rw [← h, Nat.sum_divisorsAntidiagonal (f := fun x y => (ArithmeticFunction.moebius x : ℝ) *
    ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℝ))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hv0 : v ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hdvd : d ∣ v := (Nat.mem_divisors.mp hd).1
  have hq0 : v / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hdvd)
    (Nat.pos_of_mem_divisors hd)).ne'
  simp [hq0]

private lemma dvd_smoothPart_iff {z : ℝ} {d h : ℕ} (hh : h ≠ 0) :
    d ∣ smoothPart z h ↔ d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z := by
  constructor
  · intro hd
    refine ⟨dvd_trans hd ⟨roughPart z h, (smoothPart_mul_roughPart z h).symm⟩, fun p hp hpd => ?_⟩
    exact smoothPart_prime_le hp (dvd_trans hpd hd) hh
  · rintro ⟨hdh, hsm⟩
    have hcop : Nat.Coprime d (roughPart z h) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Nat.gcd d (roughPart z h)).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hpr : p ∣ roughPart z h := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      linarith [hsm p hp hpd, roughPart_prime_gt hp hpr hh]
    rw [← smoothPart_mul_roughPart z h] at hdh
    exact hcop.dvd_of_dvd_mul_right hdh

private lemma smoothPart_dvd_smoothPart_mul {z : ℝ} {q h : ℕ} (hq : q ≠ 0) (hh : h ≠ 0) :
    smoothPart z h ∣ smoothPart z (q * h) := by
  rw [dvd_smoothPart_iff (mul_ne_zero hq hh)]
  refine ⟨dvd_trans ⟨roughPart z h, (smoothPart_mul_roughPart z h).symm⟩ (dvd_mul_left h q),
    fun p hp hpd => smoothPart_prime_le hp hpd hh⟩

private lemma smoothPart_eq_one_iff_isRough {z : ℝ} {h : ℕ} (hh : h ≠ 0) :
    smoothPart z h = 1 ↔ (h = 1 ∨ z < (h.minFac : ℝ)) := by
  constructor
  · intro hs1
    have hr : roughPart z h = h := by
      have := smoothPart_mul_roughPart z h
      rw [hs1, one_mul] at this
      exact this
    rw [← hr]
    exact isRough_roughPart z hh
  · intro hrough
    have h := (isSmooth_of_mul_rough_unique (z := z) (s := 1) (r := h) one_ne_zero hh
      (fun p hp hp1 => absurd hp1 hp.not_dvd_one) hrough).1
    rwa [one_mul] at h

private lemma bonferroni_even_err_le (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (r : ℕ) (_hr : 1 ≤ r) (u : ℕ) :
    let approx := ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ 2 * r),
      (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
    let exact := if ∀ p ∈ Q, ¬ p ∣ u then (1 : ℝ) else 0
    let err := ∑ D ∈ Q.powersetCard (2 * r), (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
    0 ≤ approx - exact ∧ approx - exact ≤ err := by
  classical
  intro approx exact err
  set s := Q.filter (fun p => p ∣ u)
  have hdvd_iff : ∀ D ⊆ Q, (∏ p ∈ D, p) ∣ u ↔ D ⊆ s := by
    intro D hDQ
    constructor
    · intro hprod p hpD
      exact Finset.mem_filter.mpr ⟨hDQ hpD, dvd_trans (Finset.dvd_prod_of_mem _ hpD) hprod⟩
    · intro hDs
      refine finset_prod_dvd_of_nat_coprime D id u ?_ (fun p hpD => (Finset.mem_filter.mp (hDs hpD)).2)
      intro p hp q hq hpq
      exact (Nat.coprime_primes (hQ p (hDQ hp)) (hQ q (hDQ hq))).mpr hpq
  have happrox_eq : approx = ∑ D ∈ s.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card := by
    have h1 : approx = ∑ D ∈ (Q.powerset.filter (fun D => D.card ≤ 2 * r)).filter (fun D => (∏ p ∈ D, p) ∣ u),
        (-1 : ℝ) ^ D.card := by
      dsimp only [approx]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun D _ => by split_ifs <;> ring
    rw [h1]
    congr 1
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hDQ, hcard⟩, hprod⟩
      exact ⟨(hdvd_iff D hDQ).mp hprod, hcard⟩
    · rintro ⟨hDs, hcard⟩
      have hDQ : D ⊆ Q := hDs.trans (Finset.filter_subset _ _)
      exact ⟨⟨hDQ, hcard⟩, (hdvd_iff D hDQ).mpr hDs⟩
  have hexact_eq : exact = if s = ∅ then (1 : ℝ) else 0 := by
    dsimp only [exact]
    have hiff : (∀ p ∈ Q, ¬ p ∣ u) ↔ s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      simp [s]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  have herr_eq : err = ((s.powersetCard (2 * r)).card : ℝ) := by
    dsimp only [err]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hset_eq : (Q.powersetCard (2 * r)).filter (fun D => (∏ p ∈ D, p) ∣ u) = s.powersetCard (2 * r) := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hDQ, hcard⟩, hprod⟩
        exact ⟨(hdvd_iff D hDQ).mp hprod, hcard⟩
      · rintro ⟨hDs, hcard⟩
        have hDQ : D ⊆ Q := hDs.trans (Finset.filter_subset _ _)
        exact ⟨⟨hDQ, hcard⟩, (hdvd_iff D hDQ).mpr hDs⟩
    rw [hset_eq]
  rw [happrox_eq, hexact_eq, herr_eq]
  have hlow := bonferroni_even_upper s r
  refine ⟨by linarith, ?_⟩
  by_cases hs : s = ∅
  · rw [hs]
    have h1 : (∅ : Finset ℕ).powerset.filter (fun D => D.card ≤ 2 * r) = {∅} := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
        and_iff_left_iff_imp]; rintro rfl; simp
    rw [h1, Finset.sum_singleton]; simp
  · simp only [hs, ↓reduceIte, sub_zero]
    have hset : s.powerset.filter (fun t => t.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => s.powersetCard j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨ht, hcard⟩; exact ⟨t.card, by omega, ht, rfl⟩
      · rintro ⟨j, hj, ht, hcard⟩; exact ⟨ht, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ) (fun j => s.powersetCard j) := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro t hti htj
      exact hij ((Finset.mem_powersetCard.mp hti).2.symm.trans (Finset.mem_powersetCard.mp htj).2)
    rw [hset, Finset.sum_biUnion hdisj]
    have hsimp : (∑ j ∈ Finset.range (2 * r + 1), ∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) =
        ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * (s.card.choose j : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      have hin : (∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) = ∑ _t ∈ s.powersetCard j, (-1 : ℝ) ^ j := by
        apply Finset.sum_congr rfl; intro t ht; rw [(Finset.mem_powersetCard.mp ht).2]
      rw [hin, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hsimp, alt_sum_choose s.card (2 * r)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)), pow_mul]
    simp only [neg_one_sq, one_pow, one_mul, Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_choose (2 * r) (Nat.sub_le s.card 1)

private lemma sum_bonferroni_err_sq_le (H r : ℕ) (hr1 : 1 ≤ r) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (Λ : ℝ) (hΛ_ge : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ≤ Λ) (hr : 20 * Λ ≤ (2 * (r - 1) : ℝ)) :
    ∑ u ∈ Finset.Ioo 0 H,
        (∑ D ∈ Q.powersetCard (2 * r), (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)) ^ 2 ≤
      3 * (H : ℝ) * ((3 : ℝ) / 5) ^ (2 * (r - 1)) := by
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (Finset.sum_nonneg fun _ _ => by positivity) hΛ_ge
  set PC := Q.powersetCard (2 * r)
  have hexpand :
      ∑ u ∈ Finset.Ioo 0 H, (∑ D ∈ PC, (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)) ^ 2 =
        ∑ p ∈ PC ×ˢ PC, (((Finset.Ioo 0 H).filter (fun u => (∏ q ∈ p.1 ∪ p.2, q) ∣ u)).card : ℝ) := by
    have hpt : ∀ u ∈ Finset.Ioo 0 H,
        (∑ D ∈ PC, (if (∏ q ∈ D, q) ∣ u then (1 : ℝ) else 0)) ^ 2 =
          ∑ p ∈ PC ×ˢ PC, (if (∏ q ∈ p.1 ∪ p.2, q) ∣ u then (1 : ℝ) else 0) := by
      intro u _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1Q : p.1 ⊆ Q := (Finset.mem_powersetCard.mp hp1).1
      have h2Q : p.2 ⊆ Q := (Finset.mem_powersetCard.mp hp2).1
      have hiff : ((∏ q ∈ p.1, q) ∣ u ∧ (∏ q ∈ p.2, q) ∣ u) ↔ (∏ q ∈ p.1 ∪ p.2, q) ∣ u := by
        constructor
        · rintro ⟨hd1, hd2⟩
          refine finset_prod_dvd_of_nat_coprime (p.1 ∪ p.2) id u ?_ fun q hq => ?_
          · intro a ha b hb hab
            have haQ : a ∈ Q := by rcases Finset.mem_union.mp ha with h | h; exact h1Q h; exact h2Q h
            have hbQ : b ∈ Q := by rcases Finset.mem_union.mp hb with h | h; exact h1Q h; exact h2Q h
            exact (Nat.coprime_primes (hQ a haQ) (hQ b hbQ)).mpr hab
          · rcases Finset.mem_union.mp hq with h | h
            · exact dvd_trans (Finset.dvd_prod_of_mem _ h) hd1
            · exact dvd_trans (Finset.dvd_prod_of_mem _ h) hd2
        · intro hdu
          refine ⟨dvd_trans ?_ hdu, dvd_trans ?_ hdu⟩
          · exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
          · exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right
      by_cases h1 : (∏ q ∈ p.1, q) ∣ u <;> by_cases h2 : (∏ q ∈ p.2, q) ∣ u
      · have hU := hiff.mp ⟨h1, h2⟩; simp [h1, h2, hU]
      · have hU : ¬ (∏ q ∈ p.1 ∪ p.2, q) ∣ u := fun h => h2 (hiff.mpr h).2
        simp [h1, h2, hU]
      · have hU : ¬ (∏ q ∈ p.1 ∪ p.2, q) ∣ u := fun h => h1 (hiff.mpr h).1
        simp [h1, h2, hU]
      · have hU : ¬ (∏ q ∈ p.1 ∪ p.2, q) ∣ u := fun h => h1 (hiff.mpr h).1
        simp [h1, h2, hU]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter]; simp
  rw [hexpand]
  have hcount : ∀ D ⊆ Q,
      (((Finset.Ioo 0 H).filter (fun u => (∏ q ∈ D, q) ∣ u)).card : ℝ) ≤
        (H : ℝ) * ∏ q ∈ D, ((1 : ℝ) / (q : ℝ)) := by
    intro D hDQ
    set M := ∏ q ∈ D, q
    have hMpos : 0 < M := Finset.prod_pos fun q hq => (hQ q (hDQ hq)).pos
    have hcard_le : ((Finset.Ioo 0 H).filter (fun u => M ∣ u)).card ≤ H / M := by
      have hsub : ((Finset.Ioo 0 H).filter (fun u => M ∣ u)).image (· / M) ⊆ Finset.Icc 1 (H / M) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨huI, hMu⟩
        rcases Finset.mem_Ioo.mp huI with ⟨hu0, huH⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu0 hMu) hMpos, Nat.div_le_div_right huH.le⟩
      have hinj : Set.InjOn (· / M) (((Finset.Ioo 0 H).filter (fun u => M ∣ u)) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have haM := (Finset.mem_filter.mp ha).2
        have hbM := (Finset.mem_filter.mp hb).2
        calc a = M * (a / M) := (Nat.mul_div_cancel' haM).symm
          _ = M * (b / M) := by rw [hab]
          _ = b := Nat.mul_div_cancel' hbM
      calc ((Finset.Ioo 0 H).filter (fun u => M ∣ u)).card
          = (((Finset.Ioo 0 H).filter (fun u => M ∣ u)).image (· / M)).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (H / M)).card := Finset.card_le_card hsub
        _ = H / M := by simp
    have hprod_eq : (H : ℝ) * ∏ q ∈ D, ((1 : ℝ) / (q : ℝ)) = (H : ℝ) / (M : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
      congr 1; simp [M]
    rw [hprod_eq]
    exact (by exact_mod_cast hcard_le : (((Finset.Ioo 0 H).filter (fun u => M ∣ u)).card : ℝ) ≤ ((H / M : ℕ) : ℝ)).trans
      Nat.cast_div_le
  set UnionSet := (Finset.Ico (2 * r) (4 * r + 1)).biUnion (fun j => Q.powersetCard j)
  have hmaps : ∀ p ∈ PC ×ˢ PC, p.1 ∪ p.2 ∈ UnionSet := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_powersetCard.mp hp1 with ⟨h1Q, hc1⟩
    rcases Finset.mem_powersetCard.mp hp2 with ⟨h2Q, hc2⟩
    refine Finset.mem_biUnion.mpr ⟨(p.1 ∪ p.2).card, Finset.mem_Ico.mpr ⟨?_, ?_⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.union_subset h1Q h2Q, rfl⟩⟩
    · have := Finset.card_le_card (Finset.subset_union_left (s₁ := p.1) (s₂ := p.2)); omega
    · have := Finset.card_union_le p.1 p.2; omega
  have hdisj : Set.PairwiseDisjoint (Finset.Ico (2 * r) (4 * r + 1) : Set ℕ) (fun j => Q.powersetCard j) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro D hDi hDj
    exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
  calc ∑ p ∈ PC ×ˢ PC, (((Finset.Ioo 0 H).filter (fun u => (∏ q ∈ p.1 ∪ p.2, q) ∣ u)).card : ℝ)
      ≤ ∑ p ∈ PC ×ˢ PC, (H : ℝ) * ∏ q ∈ p.1 ∪ p.2, ((1 : ℝ) / (q : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact hcount (p.1 ∪ p.2) (Finset.union_subset (Finset.mem_powersetCard.mp hp1).1
          (Finset.mem_powersetCard.mp hp2).1)
    _ = ∑ D ∈ UnionSet, ∑ p ∈ (PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D),
          (H : ℝ) * ∏ q ∈ p.1 ∪ p.2, ((1 : ℝ) / (q : ℝ)) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ D ∈ UnionSet, (4 : ℝ) ^ D.card * ((H : ℝ) * ∏ q ∈ D, ((1 : ℝ) / (q : ℝ))) := by
        refine Finset.sum_le_sum fun D _ => ?_
        have hcongr : ∑ p ∈ (PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D),
            (H : ℝ) * ∏ q ∈ p.1 ∪ p.2, ((1 : ℝ) / (q : ℝ)) =
            (((PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D)).card : ℝ) *
              ((H : ℝ) * ∏ q ∈ D, ((1 : ℝ) / (q : ℝ))) := by
          rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]]
          simp
        rw [hcongr]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ => by positivity))
        have hfib_sub : (PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D) ⊆ D.powerset ×ˢ D.powerset := by
          intro p hp
          have heq := (Finset.mem_filter.mp hp).2
          exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_left),
            Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_right)⟩
        have hcard_le : ((PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D)).card ≤ 4 ^ D.card := by
          calc ((PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D)).card
              ≤ (D.powerset ×ˢ D.powerset).card := Finset.card_le_card hfib_sub
            _ = 2 ^ D.card * 2 ^ D.card := by simp [Finset.card_product, Finset.card_powerset]
            _ = 4 ^ D.card := by rw [← mul_pow]; norm_num
        exact_mod_cast hcard_le
    _ = (H : ℝ) * ∑ j ∈ Finset.Ico (2 * r) (4 * r + 1),
          (4 : ℝ) ^ j * ∑ D ∈ Q.powersetCard j, ∏ q ∈ D, ((1 : ℝ) / (q : ℝ)) := by
        rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [(Finset.mem_powersetCard.mp hD).2]; ring
    _ ≤ (H : ℝ) * ∑ j ∈ Finset.Ico (2 * r) (4 * r + 1), (4 * Λ) ^ j / (j.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
        have hsym := elem_symm_le_pow_div_fact Q (fun q => (1 : ℝ) / (q : ℝ))
          (fun _ _ => by positivity) j
        have hpow : (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) ^ j ≤ Λ ^ j :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hΛ_ge j
        calc (4 : ℝ) ^ j * ∑ D ∈ Q.powersetCard j, ∏ q ∈ D, ((1 : ℝ) / (q : ℝ))
            ≤ (4 : ℝ) ^ j * ((∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) ^ j / (j.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hsym (by positivity)
          _ ≤ (4 : ℝ) ^ j * (Λ ^ j / (j.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity)) (by positivity)
          _ = (4 * Λ) ^ j / (j.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ (H : ℝ) * (3 * ((3 : ℝ) / 5) ^ (2 * (r - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsub_ico : Finset.Ico (2 * r) (4 * r + 1) ⊆ Finset.Ioc (2 * (r - 1)) (4 * r + 1) := by
          intro j hj
          rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
          exact Finset.mem_Ioc.mpr ⟨by omega, h2.le⟩
        have hstep := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j : ℕ => (4 * Λ) ^ j / (j.factorial : ℝ)) hsub_ico
          (fun _ _ _ => by positivity)
        exact hstep.trans (tail_series_bound (4 * Λ) (r - 1) (4 * r + 1) (by positivity)
          (by rw [Nat.cast_sub hr1, Nat.cast_one]; linarith))
    _ = 3 * (H : ℝ) * ((3 : ℝ) / 5) ^ (2 * (r - 1)) := by ring

private lemma crt_mod_zero_iff {M₁ M₂ H : ℕ} (hM₁ : 1 ≤ M₁) (_hM₂ : 1 ≤ M₂)
    (hg : Nat.gcd M₁ M₂ ∣ H) :
    ∃ c : ℕ, ∀ u : ℕ, (u % M₁ = H % M₁ ∧ M₂ ∣ u) ↔ u % (Nat.lcm M₁ M₂) = c % (Nat.lcm M₁ M₂) := by
  set g := Nat.gcd M₁ M₂
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left M₂ hM₁
  set M₁' := M₁ / g
  set M₂' := M₂ / g
  set H' := H / g
  have hcop : Nat.Coprime M₁' M₂' := Nat.coprime_div_gcd_div_gcd hgpos
  let cr := Nat.chineseRemainder hcop H' 0
  set c := g * cr.val
  have hM₁_eq : g * M₁' = M₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left M₁ M₂)
  have hM₂_eq : g * M₂' = M₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right M₁ M₂)
  have hH_eq : g * H' = H := Nat.mul_div_cancel' hg
  have hc1 : c ≡ H [MOD M₁] := by
    have h1 : cr.val ≡ H' [MOD M₁'] := cr.property.1
    have h2 : g * cr.val ≡ g * H' [MOD g * M₁'] := by
      rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact congrArg (g * ·) h1
    rwa [hH_eq, hM₁_eq] at h2
  have hc2 : M₂ ∣ c := by
    have h1 : M₂' ∣ cr.val := Nat.dvd_of_mod_eq_zero cr.property.2
    rw [← hM₂_eq]
    exact mul_dvd_mul_left g h1
  refine ⟨c, fun u => ?_⟩
  constructor
  · rintro ⟨hu1, hu2⟩
    have huc1 : u ≡ c [MOD M₁] := Nat.ModEq.trans hu1 hc1.symm
    have huc2 : u ≡ c [MOD M₂] := by
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hu2, Nat.mod_eq_zero_of_dvd hc2]
    rcases le_total c u with hcu | huc
    · have hd1 : M₁ ∣ u - c := (Nat.modEq_iff_dvd' hcu).mp huc1.symm
      have hd2 : M₂ ∣ u - c := (Nat.modEq_iff_dvd' hcu).mp huc2.symm
      exact ((Nat.modEq_iff_dvd' hcu).mpr (Nat.lcm_dvd hd1 hd2)).symm
    · have hd1 : M₁ ∣ c - u := (Nat.modEq_iff_dvd' huc).mp huc1
      have hd2 : M₂ ∣ c - u := (Nat.modEq_iff_dvd' huc).mp huc2
      exact (Nat.modEq_iff_dvd' huc).mpr (Nat.lcm_dvd hd1 hd2)
  · intro hulcm
    have h1 : u ≡ c [MOD M₁] := Nat.ModEq.of_dvd (Nat.dvd_lcm_left M₁ M₂) hulcm
    have h2 : u ≡ c [MOD M₂] := Nat.ModEq.of_dvd (Nat.dvd_lcm_right M₁ M₂) hulcm
    refine ⟨Nat.ModEq.trans h1 hc1, ?_⟩
    exact Nat.dvd_of_mod_eq_zero (Eq.trans h2 (Nat.mod_eq_zero_of_dvd hc2))

private lemma sum_tauK3_tauKk_sq_le (k H : ℕ) (hk : 1 ≤ k) (hH : 4 ≤ H) :
    ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) := by
  have hmax : (max H 1 : ℝ) = (H : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ H))
  have hL1 : (1 : ℝ) ≤ Real.log (H : ℝ) + 1 := by
    have := one_lt_log_of_four_le hH; linarith
  have h1 : ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) ≤
      ((∑ w ∈ Finset.Ioo 0 H, (tauK (3 ^ 4) w : ℝ)) +
        (∑ w ∈ Finset.Ioo 0 H, (tauK (k ^ 4) (H - w) : ℝ))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun w hw => ?_
    rcases Finset.mem_Ioo.mp hw with ⟨hw0, hwH⟩
    have ha : (tauK 3 w : ℝ) ^ 4 ≤ (tauK (3 ^ 4) w : ℝ) := by
      exact_mod_cast tauK_pow_le 3 4 w hw0
    have hb : (tauK k (H - w) : ℝ) ^ 4 ≤ (tauK (k ^ 4) (H - w) : ℝ) := by
      exact_mod_cast tauK_pow_le k 4 (H - w) (by omega)
    have ham : (tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2 ≤
        ((tauK 3 w : ℝ) ^ 4 + (tauK k (H - w) : ℝ) ^ 4) / 2 := by
      nlinarith [sq_nonneg ((tauK 3 w : ℝ) ^ 2 - (tauK k (H - w) : ℝ) ^ 2)]
    exact ham.trans (div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num))
  have hsub : Finset.Ioo 0 H ⊆ Finset.Icc 1 H := by
    intro w hw; rcases Finset.mem_Ioo.mp hw with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
  have h3_sum : ∑ w ∈ Finset.Ioo 0 H, (tauK (3 ^ 4) w : ℝ) ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) := by
    calc ∑ w ∈ Finset.Ioo 0 H, (tauK (3 ^ 4) w : ℝ)
        ≤ ∑ w ∈ Finset.Icc 1 H, (tauK (3 ^ 4) w : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ ≤ (H : ℝ) * (Real.log (max H 1 : ℝ) + 1) ^ (3 ^ 4 - 1) := sum_tauK_le (3 ^ 4) H (by norm_num)
      _ = (H : ℝ) * (Real.log (H : ℝ) + 1) ^ 80 := by rw [hmax]; norm_num
      _ ≤ (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (Nat.cast_nonneg _)
  have hk_sum : ∑ w ∈ Finset.Ioo 0 H, (tauK (k ^ 4) (H - w) : ℝ) ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) := by
    have hbij : ∑ w ∈ Finset.Ioo 0 H, (tauK (k ^ 4) (H - w) : ℝ) =
        ∑ u ∈ Finset.Ioo 0 H, (tauK (k ^ 4) u : ℝ) := by
      refine Finset.sum_bij (fun w _ => H - w) ?_ ?_ ?_ ?_
      · intro w hw; rcases Finset.mem_Ioo.mp hw with ⟨h1, h2⟩; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Ioo.mp ha with ⟨_, ha2⟩; rcases Finset.mem_Ioo.mp hb with ⟨_, hb2⟩; omega
      · intro u hu; rcases Finset.mem_Ioo.mp hu with ⟨hu1, hu2⟩
        exact ⟨H - u, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    calc ∑ u ∈ Finset.Ioo 0 H, (tauK (k ^ 4) u : ℝ)
        ≤ ∑ u ∈ Finset.Icc 1 H, (tauK (k ^ 4) u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ ≤ (H : ℝ) * (Real.log (max H 1 : ℝ) + 1) ^ (k ^ 4 - 1) := sum_tauK_le (k ^ 4) H (one_le_pow₀ hk)
      _ = (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k ^ 4 - 1) := by rw [hmax]
      _ ≤ (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (Nat.cast_nonneg _)
  calc ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2)
      ≤ ((∑ w ∈ Finset.Ioo 0 H, (tauK (3 ^ 4) w : ℝ)) +
          (∑ w ∈ Finset.Ioo 0 H, (tauK (k ^ 4) (H - w) : ℝ))) / 2 := h1
    _ ≤ ((H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) +
          (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4)) / 2 :=
        div_le_div_of_nonneg_right (add_le_add h3_sum hk_sum) (by norm_num)
    _ = (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) := by ring

private lemma abs_moebius_real_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hs : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp


private lemma ap_gMid_Ioo_bound (hGRH : GRHProp) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M a H X : ℕ), 1 ≤ M → 4 ≤ H → X ≤ H →
      |∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = a % M), gMid H n| ≤
        C * (M : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((89 : ℝ) / 100) := by
  obtain ⟨C₀, hC₀1, hbd⟩ := ap_muK_coprime_bound hGRH 1 (le_refl 1)
  refine ⟨16 * C₀, by linarith, fun M a H X hM hH4 hXH => ?_⟩
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (H : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hHpos.le]; exact_mod_cast hH4
  set D_lo := ⌈Real.sqrt (H : ℝ)⌉₊
  set D_hi := ⌊2 * Real.sqrt (H : ℝ)⌋₊
  have hDlo_ge1 : 1 ≤ D_lo := by
    have : (1 : ℝ) ≤ (D_lo : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast this
  have hswap :
      ∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = a % M), gMid H n =
      ∑ d ∈ Finset.Icc D_lo D_hi,
        ∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = a % M ∧ d ∣ n),
          (ArithmeticFunction.moebius n : ℝ) := by
    have hterm : ∀ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = a % M),
        gMid H n = ∑ d ∈ Finset.Icc D_lo D_hi,
          if d ∣ n then (ArithmeticFunction.moebius n : ℝ) else 0 := by
      intro n hn
      have hn_pos : 0 < n := by
        have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1; omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      unfold gMid tauMid
      refine congrArg (fun s : Finset ℕ => (ArithmeticFunction.moebius n : ℝ) * (s.card : ℝ)) ?_
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, D_lo, D_hi]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hlo, hhi⟩
        exact ⟨⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩, hdvd⟩
      · rintro ⟨⟨hlo, hhi⟩, hdvd⟩
        exact ⟨⟨hdvd, hn_pos.ne'⟩, Nat.ceil_le.mp hlo, (Nat.le_floor_iff (by positivity)).mp hhi⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hswap]
  have hper_d : ∀ d ∈ Finset.Icc D_lo D_hi,
      |∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = a % M ∧ d ∣ n),
        (ArithmeticFunction.moebius n : ℝ)| ≤
      8 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((39 : ℝ) / 100) := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hdlo, hdhi⟩
    have hd_pos : 1 ≤ d := le_trans hDlo_ge1 hdlo
    have hd_ge_sqrt : Real.sqrt (H : ℝ) ≤ (d : ℝ) := Nat.ceil_le.mp hdlo
    have hd_le_2sqrt : (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ) :=
      (Nat.cast_le.mpr hdhi).trans (Nat.floor_le (by positivity))
    have hreindex :
        ∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = a % M ∧ d ∣ n),
          (ArithmeticFunction.moebius n : ℝ) =
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ (Finset.Ioo ((H - X) / d) ((H - 1) / d + 1)).filter
              (fun m => (d * m) % M = a % M ∧ m.Coprime d),
            (muK 1 m : ℝ) := by
      have hbij :
          ∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = a % M ∧ d ∣ n),
            (ArithmeticFunction.moebius n : ℝ) =
          ∑ m ∈ (Finset.Ioo ((H - X) / d) ((H - 1) / d + 1)).filter (fun m => (d * m) % M = a % M),
            (ArithmeticFunction.moebius (d * m) : ℝ) := by
        symm
        refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmI, hmod⟩
          rcases Finset.mem_Ioo.mp hmI with ⟨hm1, hm2⟩
          have hlo : H - X < d * m := by
            have := (Nat.div_lt_iff_lt_mul hd_pos).mp hm1; linarith
          have hhi : d * m < H := by
            have hle : m ≤ (H - 1) / d := by omega
            have := (Nat.le_div_iff_mul_le hd_pos).mp hle
            have : d * m ≤ H - 1 := by linarith
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, hhi⟩, hmod, dvd_mul_right d m⟩
        · intro m₁ _ m₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left hd_pos heq
        · intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnI, hmod, hdn⟩
          rcases Finset.mem_Ioo.mp hnI with ⟨hn1, hn2⟩
          refine ⟨n / d, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, ?_⟩, Nat.mul_div_cancel' hdn⟩
          · exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hdn]; exact hn1)
          · have hle : n / d ≤ (H - 1) / d := Nat.div_le_div_right (by omega)
            omega
          · rwa [Nat.mul_div_cancel' hdn]
        · intro m _; rfl
      rw [hbij]
      have hdrop :
          ∑ m ∈ (Finset.Ioo ((H - X) / d) ((H - 1) / d + 1)).filter (fun m => (d * m) % M = a % M),
            (ArithmeticFunction.moebius (d * m) : ℝ) =
          ∑ m ∈ (Finset.Ioo ((H - X) / d) ((H - 1) / d + 1)).filter (fun m => (d * m) % M = a % M ∧ m.Coprime d),
            (ArithmeticFunction.moebius (d * m) : ℝ) := by
        symm
        refine Finset.sum_subset (fun m hm => by
          rcases Finset.mem_filter.mp hm with ⟨h1, h2, _⟩
          exact Finset.mem_filter.mpr ⟨h1, h2⟩) ?_
        intro m hm hnot
        rcases Finset.mem_filter.mp hm with ⟨h1, h2⟩
        have hncop : ¬ m.Coprime d := fun hc => hnot (Finset.mem_filter.mpr ⟨h1, h2, hc⟩)
        have hnsq : ¬ Squarefree (d * m) := by
          intro hsq
          have hgne : Nat.gcd m d ≠ 1 := by rwa [Nat.Coprime] at hncop
          set p := (Nat.gcd m d).minFac
          have hp : p.Prime := Nat.minFac_prime hgne
          have hpm : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
          have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
          exact hp.not_isUnit (hsq p (mul_dvd_mul hpd hpm))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
      rw [hdrop, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hcop : d.Coprime m := (Finset.mem_filter.mp hm).2.2.symm
      rw [muK_one m, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
      push_cast; rfl
    rw [hreindex, abs_mul]
    have hmu1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_real_le_one d
    refine (mul_le_mul_of_nonneg_right hmu1 (abs_nonneg _)).trans ?_
    rw [one_mul]
    set r := Nat.gcd d M
    by_cases hra : r ∣ a
    · rcases Nat.eq_zero_or_pos X with rfl | hXpos
      · have hemp : Finset.Ioo ((H - 0) / d) ((H - 1) / d + 1) = ∅ := by
          ext m; simp only [Nat.sub_zero, Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]
          have : (H - 1) / d ≤ H / d := Nat.div_le_div_right (by omega)
          omega
        rw [hemp, Finset.filter_empty, Finset.sum_empty, abs_zero]; positivity
      · obtain ⟨b, hb⟩ := linear_cong_iff hM hd_pos hra
        set M' := M / r
        have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left M hd_pos
        have hM'_pos : 1 ≤ M' := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_right d M)) hr_pos
        have hM'_le : M' ≤ M := Nat.div_le_self M r
        have hfilt_eq :
            (Finset.Ioo ((H - X) / d) ((H - 1) / d + 1)).filter (fun m => (d * m) % M = a % M ∧ m.Coprime d) =
            ((Finset.Icc 1 ((H - 1) / d)).filter (fun m => m % M' = b % M' ∧ m.Coprime d)) \
              ((Finset.Icc 1 ((H - X) / d)).filter (fun m => m % M' = b % M' ∧ m.Coprime d)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_sdiff, Finset.mem_Icc, hb]
          have h0 : 0 ≤ (H - X) / d := Nat.zero_le _
          omega
        have hsub :
            (Finset.Icc 1 ((H - X) / d)).filter (fun m => m % M' = b % M' ∧ m.Coprime d) ⊆
            (Finset.Icc 1 ((H - 1) / d)).filter (fun m => m % M' = b % M' ∧ m.Coprime d) := by
          intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hI, hP⟩
          rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
          have hle : (H - X) / d ≤ (H - 1) / d := Nat.div_le_div_right (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans hle⟩, hP⟩
        have hcast_norm : ∀ S : Finset ℕ,
            |∑ m ∈ S, (muK 1 m : ℝ)| = ‖∑ m ∈ S, (muK 1 m : ℂ)‖ := fun S => by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          congr 1; push_cast; rfl
        rw [hfilt_eq, Finset.sum_sdiff_eq_sub hsub]
        have htri := abs_sub
          (∑ m ∈ (Finset.Icc 1 ((H - 1) / d)).filter (fun m => m % M' = b % M' ∧ m.Coprime d), (muK 1 m : ℝ))
          (∑ m ∈ (Finset.Icc 1 ((H - X) / d)).filter (fun m => m % M' = b % M' ∧ m.Coprime d), (muK 1 m : ℝ))
        rw [hcast_norm, hcast_norm] at htri
        have hb1 := hbd M' d b ((H - 1) / d) hM'_pos hd_pos
        have hb2 := hbd M' d b ((H - X) / d) hM'_pos hd_pos
        have hX1_le : (((H - 1) / d : ℕ) : ℝ) ≤ Real.sqrt (H : ℝ) := by
          have h1 : (((H - 1) / d : ℕ) : ℝ) ≤ (H : ℝ) / (d : ℝ) :=
            Nat.cast_div_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) (by positivity))
          have h2 : (H : ℝ) / (d : ℝ) ≤ (H : ℝ) / Real.sqrt (H : ℝ) :=
            div_le_div_of_nonneg_left hHpos.le (Real.sqrt_pos.mpr hHpos) hd_ge_sqrt
          have h3 : (H : ℝ) / Real.sqrt (H : ℝ) = Real.sqrt (H : ℝ) := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hHpos).ne', Real.mul_self_sqrt hHpos.le]
          linarith
        have hX2_le : (((H - X) / d : ℕ) : ℝ) ≤ Real.sqrt (H : ℝ) := by
          have h1 : (H - X) / d ≤ (H - 1) / d := Nat.div_le_div_right (by omega)
          exact (Nat.cast_le.mpr h1).trans hX1_le
        have hsqrt1_le : Real.sqrt (H : ℝ) + 1 ≤ 2 * Real.sqrt (H : ℝ) := by linarith
        have hcomb_each :
            C₀ * ((M' : ℝ) * (d : ℝ)) ^ ((2 : ℝ) / 1000) * (Real.sqrt (H : ℝ) + 1) ^ ((77 : ℝ) / 100) ≤
            4 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((39 : ℝ) / 100) := by
          have hMd : (M' : ℝ) * (d : ℝ) ≤ (M : ℝ) * (2 * Real.sqrt (H : ℝ)) :=
            mul_le_mul (by exact_mod_cast hM'_le) hd_le_2sqrt (by positivity) (by positivity)
          have h1 : ((M' : ℝ) * (d : ℝ)) ^ ((2 : ℝ) / 1000) ≤
              (M : ℝ) ^ ((2 : ℝ) / 1000) * (2 * Real.sqrt (H : ℝ)) ^ ((2 : ℝ) / 1000) := by
            rw [← Real.mul_rpow hMpos.le (by positivity)]
            exact Real.rpow_le_rpow (by positivity) hMd (by norm_num)
          have h2 : (Real.sqrt (H : ℝ) + 1) ^ ((77 : ℝ) / 100) ≤ (2 * Real.sqrt (H : ℝ)) ^ ((77 : ℝ) / 100) :=
            Real.rpow_le_rpow (by positivity) hsqrt1_le (by norm_num)
          have h3 : (2 * Real.sqrt (H : ℝ)) ^ ((2 : ℝ) / 1000) * (2 * Real.sqrt (H : ℝ)) ^ ((77 : ℝ) / 100) ≤
              4 * (H : ℝ) ^ ((39 : ℝ) / 100) := by
            rw [← Real.rpow_add (by positivity), Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hHpos.le]
            have h2p : (2 : ℝ) ^ ((2 : ℝ) / 1000 + (77 : ℝ) / 100) ≤ 4 := by
              calc (2 : ℝ) ^ ((2 : ℝ) / 1000 + (77 : ℝ) / 100)
                  ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by norm_num
            have hHp : (H : ℝ) ^ ((1 : ℝ) / 2 * ((2 : ℝ) / 1000 + (77 : ℝ) / 100)) ≤ (H : ℝ) ^ ((39 : ℝ) / 100) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
            exact mul_le_mul h2p hHp (by positivity) (by norm_num)
          calc C₀ * ((M' : ℝ) * (d : ℝ)) ^ ((2 : ℝ) / 1000) * (Real.sqrt (H : ℝ) + 1) ^ ((77 : ℝ) / 100)
              ≤ C₀ * ((M : ℝ) ^ ((2 : ℝ) / 1000) * (2 * Real.sqrt (H : ℝ)) ^ ((2 : ℝ) / 1000)) *
                  (2 * Real.sqrt (H : ℝ)) ^ ((77 : ℝ) / 100) := by gcongr
            _ = C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) *
                  ((2 * Real.sqrt (H : ℝ)) ^ ((2 : ℝ) / 1000) * (2 * Real.sqrt (H : ℝ)) ^ ((77 : ℝ) / 100)) := by ring
            _ ≤ C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (4 * (H : ℝ) ^ ((39 : ℝ) / 100)) := by gcongr
            _ = 4 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((39 : ℝ) / 100) := by ring
        have hb1' : ‖∑ m ∈ (Finset.Icc 1 ((H - 1) / d)).filter (fun m => m % M' = b % M' ∧ m.Coprime d), (muK 1 m : ℂ)‖ ≤
            4 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((39 : ℝ) / 100) :=
          hb1.trans ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by positivity)).trans hcomb_each)
        have hb2' : ‖∑ m ∈ (Finset.Icc 1 ((H - X) / d)).filter (fun m => m % M' = b % M' ∧ m.Coprime d), (muK 1 m : ℂ)‖ ≤
            4 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((39 : ℝ) / 100) :=
          hb2.trans ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by positivity)).trans hcomb_each)
        linarith
    · have hemp : (Finset.Ioo ((H - X) / d) ((H - 1) / d + 1)).filter
          (fun m => (d * m) % M = a % M ∧ m.Coprime d) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, hmod, _⟩
        have hrd : r ∣ d := Nat.gcd_dvd_left d M
        have hrM : r ∣ M := Nat.gcd_dvd_right d M
        have hdm : r ∣ d * m := dvd_mul_of_dvd_left hrd m
        have h1 : (d * m) % r = a % r := by
          have := congrArg (· % r) hmod
          rwa [Nat.mod_mod_of_dvd _ hrM, Nat.mod_mod_of_dvd _ hrM] at this
        have h2 : (d * m) % r = 0 := Nat.mod_eq_zero_of_dvd hdm
        exact hra (Nat.dvd_of_mod_eq_zero (by omega))
      rw [hemp, Finset.sum_empty, abs_zero]
      positivity
  have hDcard : ((Finset.Icc D_lo D_hi).card : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
    have h1 : (Finset.Icc D_lo D_hi).card ≤ D_hi := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  calc |∑ d ∈ Finset.Icc D_lo D_hi,
          ∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = a % M ∧ d ∣ n),
            (ArithmeticFunction.moebius n : ℝ)|
      ≤ ∑ d ∈ Finset.Icc D_lo D_hi,
          |∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = a % M ∧ d ∣ n),
            (ArithmeticFunction.moebius n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc D_lo D_hi,
          8 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((39 : ℝ) / 100) := Finset.sum_le_sum hper_d
    _ = ((Finset.Icc D_lo D_hi).card : ℝ) *
          (8 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((39 : ℝ) / 100)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.sqrt (H : ℝ)) * (8 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((39 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_right hDcard (by positivity)
    _ = 16 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((89 : ℝ) / 100) := by
          rw [Real.sqrt_eq_rpow]
          have hpow : (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((39 : ℝ) / 100) = (H : ℝ) ^ ((89 : ℝ) / 100) := by
            rw [← Real.rpow_add hHpos]; norm_num
          calc 2 * (H : ℝ) ^ ((1 : ℝ) / 2) * (8 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((39 : ℝ) / 100))
              = 16 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((39 : ℝ) / 100)) := by ring
            _ = 16 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * (H : ℝ) ^ ((89 : ℝ) / 100) := by rw [hpow]
    _ ≤ 16 * C₀ * (M : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((89 : ℝ) / 100) := by
          gcongr; linarith

private lemma eventually_typeI_thresholds (K_r A : ℝ) (hKr : 10 ≤ K_r) (_hA : 0 < A) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      let L := Real.log (H : ℝ)
      let r := max 2 ⌈K_r * (Real.log L + 30) + 1⌉₊
      16 ≤ L ∧
      2 * (r : ℝ) * L ^ ((1 : ℝ) / 2) ≤ L / 100 ∧
      ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) ∧
      L ^ (A + 1) ≤ (H : ℝ) ^ ((3 : ℝ) / 100) := by
  have htendL : Filter.Tendsto (fun H : ℕ => Real.log (H : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ H : ℕ in Filter.atTop, 16 ≤ Real.log (H : ℝ) :=
    htendL.eventually (Filter.eventually_ge_atTop 16)
  have hll_small : ∀ᶠ H : ℕ in Filter.atTop,
      Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hlt := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [htendL.eventually hlt, htendL.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with H hH hL1
    have h1' : 0 ≤ Real.log (Real.log (H : ℝ)) := Real.log_nonneg hL1
    have h2' : 0 ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg h1', Real.norm_of_nonneg h2', one_mul] at hH
    exact hH
  have hL14_big : ∀ᶠ H : ℕ in Filter.atTop,
      600 * (K_r * 31 + 2) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp htendL).eventually
      (Filter.eventually_ge_atTop _)
  have h4 : ∀ᶠ H : ℕ in Filter.atTop, (Real.log (H : ℝ)) ^ (A + 1) ≤ (H : ℝ) ^ ((3 : ℝ) / 100) := by
    have hlt := (isLittleO_log_rpow_rpow_atTop (A + 1) (show (0 : ℝ) < 3 / 100 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlt, h1, Filter.eventually_ge_atTop 4] with H hH hL16 hH4
    have h1' : 0 ≤ (Real.log (H : ℝ)) ^ (A + 1) := Real.rpow_nonneg (by linarith) _
    have h2' : 0 ≤ (H : ℝ) ^ ((3 : ℝ) / 100) := by positivity
    rw [Real.norm_of_nonneg h1', Real.norm_of_nonneg h2', one_mul] at hH
    exact hH
  have hev : ∀ᶠ H : ℕ in Filter.atTop,
      let L := Real.log (H : ℝ)
      let r := max 2 ⌈K_r * (Real.log L + 30) + 1⌉₊
      16 ≤ L ∧
      2 * (r : ℝ) * L ^ ((1 : ℝ) / 2) ≤ L / 100 ∧
      ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) ∧
      L ^ (A + 1) ≤ (H : ℝ) ^ ((3 : ℝ) / 100) := by
    filter_upwards [h1, hll_small, hL14_big, h4, Filter.eventually_ge_atTop 16] with H hL16 hll hL14 hLA hH16
    intro L r
    have hLpos : (0 : ℝ) < L := by linarith
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hll0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hKr0 : 0 ≤ K_r := by linarith
    have harg_ge2 : (2 : ℝ) ≤ K_r * (Real.log L + 30) + 1 := by nlinarith
    have hceil_ge2 : 2 ≤ ⌈K_r * (Real.log L + 30) + 1⌉₊ := by
      exact_mod_cast harg_ge2.trans (Nat.le_ceil _)
    have hr_eq : r = ⌈K_r * (Real.log L + 30) + 1⌉₊ := max_eq_right hceil_ge2
    have hL14_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hL12_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    have hr_le : (r : ℝ) ≤ (K_r * 31 + 2) * L ^ ((1 : ℝ) / 4) := by
      rw [hr_eq]
      have hlt : (⌈K_r * (Real.log L + 30) + 1⌉₊ : ℝ) < K_r * (Real.log L + 30) + 1 + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      nlinarith [hll, hL14_ge1, hlt, hKr0]
    have hprod : L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2) = L := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
    have hbd_strong : 2 * (r : ℝ) * (L ^ ((1 : ℝ) / 2) + 2) ≤ L / 100 := by
      calc 2 * (r : ℝ) * (L ^ ((1 : ℝ) / 2) + 2)
          ≤ 2 * ((K_r * 31 + 2) * L ^ ((1 : ℝ) / 4)) * (3 * L ^ ((1 : ℝ) / 2)) := by
            have : L ^ ((1 : ℝ) / 2) + 2 ≤ 3 * L ^ ((1 : ℝ) / 2) := by linarith
            gcongr
        _ = (600 * (K_r * 31 + 2)) * L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2) / 100 := by ring
        _ ≤ L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2) / 100 := by gcongr
        _ = L / 100 := by rw [hprod]
    have hbd_weak : 2 * (r : ℝ) * L ^ ((1 : ℝ) / 2) ≤ L / 100 := by
      have : 0 ≤ 2 * (r : ℝ) := by positivity
      nlinarith
    have hbd_exp : ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
      have h2r_le : ((2 * r + 1 : ℕ) : ℝ) ≤ Real.exp (2 * (r : ℝ)) := by
        have := Real.add_one_le_exp (2 * (r : ℝ)); push_cast; linarith
      have hexp1 : Real.exp (L ^ ((1 : ℝ) / 2)) + 1 ≤ Real.exp (L ^ ((1 : ℝ) / 2) + 1) := by
        rw [Real.exp_add]
        have h1e : (1 : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) := Real.one_le_exp (by positivity)
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      calc ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r)
          ≤ Real.exp (2 * (r : ℝ)) * (Real.exp (L ^ ((1 : ℝ) / 2) + 1)) ^ (2 * r) := by gcongr
        _ = Real.exp (2 * (r : ℝ)) * Real.exp ((2 * r : ℕ) * (L ^ ((1 : ℝ) / 2) + 1)) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (2 * (r : ℝ) * (L ^ ((1 : ℝ) / 2) + 2)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (L / 100) := Real.exp_le_exp.mpr hbd_strong
        _ = (H : ℝ) ^ ((1 : ℝ) / 100) := by rw [Real.rpow_def_of_pos hHpos]; congr 1; ring
    exact ⟨hL16, hbd_weak, hbd_exp, hLA⟩
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max H₀ 16, le_max_right _ _, fun H hH => hH₀ H (le_trans (le_max_left _ _) hH)⟩

private lemma typeI_stepA_smooth_trunc_err {k H X : ℕ} {A C_rk : ℝ}
    (hk : 1 ≤ k) (hk2 : k = 2) (hH : 16 ≤ H) (hXH : X ≤ H) (hL16 : 16 ≤ Real.log (H : ℝ)) (hCrk : 0 < C_rk)
    (_isLiouville : Bool) (Q : Finset ℕ) (a : ℕ → ℝ)
    (ha_bd : ∀ q ∈ Finset.Icc 1 (⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 4), |a q| ≤ Real.log (H : ℝ))
    (hrk : (((Finset.Ioo 0 H).filter (fun n => ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ <
      smoothPart (Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))) n)).card : ℝ) ≤
      C_rk * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 * A + ((81 + k ^ 4 : ℕ) : ℝ) + 4)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let mobTr : ℕ → ℝ := fun h =>
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ)
    |(∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          gMid H (H - q * h)) -
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          mobTr h * gMid H (H - q * h))| ≤
      2 * Real.sqrt (C_rk * (2 : ℝ) ^ (81 + k ^ 4)) * (H : ℝ) / L ^ A := by
  classical
  intro L z W mobTr
  set E_tau : ℕ := 81 + k ^ 4
  set A_rk : ℝ := 2 * A + (E_tau : ℝ) + 4
  set isZsm : ℕ → Prop := fun d => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  have hdiff_eq :
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
            gMid H (H - q * h)) -
        (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
            mobTr h * gMid H (H - q * h)) =
      ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          ((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h) * gMid H (H - q * h) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub]; congr 1
    have h1 : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
        (∀ p ∈ Q, ¬ p ∣ (H - q * h))), gMid H (H - q * h) =
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          (if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) * gMid H (H - q * h) := by
      have hfilt : ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h)))).filter
          (fun h => h = 1 ∨ z < (h.minFac : ℝ)) =
          (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
            (∀ p ∈ Q, ¬ p ∣ (H - q * h))) := by
        ext h; simp only [Finset.mem_filter]; tauto
      conv_lhs => rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => by ring
  have hmob_eq : ∀ h : ℕ, 1 ≤ h → smoothPart z h ≤ W →
      mobTr h = if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0 := by
    intro h hh1 hsmW
    have hh0 : h ≠ 0 := by omega
    have hset : (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d) = (smoothPart z h).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdh, hdsm⟩
        exact ⟨(dvd_smoothPart_iff hh0).mpr ⟨hdh, hdsm⟩, (smoothPart_pos hh0).ne'⟩
      · rintro ⟨hdsm, _⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdsm (smoothPart_pos hh0)
        have hdW : d ≤ W := (Nat.le_of_dvd (smoothPart_pos hh0) hdsm).trans hsmW
        have hpair := (dvd_smoothPart_iff hh0).mp hdsm
        exact ⟨⟨hd1, hdW⟩, hpair.1, hpair.2⟩
    dsimp only [mobTr]
    rw [hset, sum_moebius_divisors_real]
    have hiff := smoothPart_eq_one_iff_isRough (z := z) hh0
    by_cases hs1 : smoothPart z h = 1
    · have hrough := hiff.mp hs1; simp only [hs1, hrough, ↓reduceIte]
    · have hnrough : ¬ (h = 1 ∨ z < (h.minFac : ℝ)) := fun h1 => hs1 (hiff.mpr h1)
      simp only [hs1, hnrough, ↓reduceIte]
  have hmob_abs : ∀ h : ℕ, 1 ≤ h →
      |(if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h| ≤ 2 * (tauK 2 h : ℝ) := by
    intro h hh1
    have h1 : |if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |mobTr h| ≤ (h.divisors.card : ℝ) := by
      dsimp only [mobTr]
      have hsub_d : (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d) ⊆ h.divisors := by
        intro d hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2.1, by omega⟩
      calc |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), (ArithmeticFunction.moebius d : ℝ)|
          ≤ ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), |(ArithmeticFunction.moebius d : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), (1 : ℝ) :=
            Finset.sum_le_sum fun d _ => abs_moebius_real_le_one d
        _ = (((Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d)).card : ℝ) := by simp
        _ ≤ (h.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_d
    have htau2 : (h.divisors.card : ℝ) = (tauK 2 h : ℝ) := by rw [tauK_two]
    have htau1 : (1 : ℝ) ≤ (tauK 2 h : ℝ) := by
      rw [tauK_two]; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have htri := abs_sub (if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) (mobTr h)
    linarith
  set S_tail := (Finset.Ioo 0 H).filter (fun w => W < smoothPart z w)
  have htriA :
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          ((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h) * gMid H (H - q * h)| ≤
      2 * L * ∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) := by
    calc _ ≤ ∑ q ∈ Finset.Icc 1 (W ^ 4), |a q| *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
              |((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h)| * |gMid H (H - q * h)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ W < smoothPart z (q * h)),
              (2 * (tauK 2 h : ℝ)) * (tauK k (H - q * h) : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          refine mul_le_mul (ha_bd q hq) ?_ (Finset.sum_nonneg fun _ _ => by positivity) hLpos.le
          have hsub_h : ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h)))).filter
              (fun h => W < smoothPart z h) ⊆
              (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ W < smoothPart z (q * h)) := by
            intro h hh
            rcases Finset.mem_filter.mp hh with ⟨hh1, hsmh⟩
            rcases Finset.mem_filter.mp hh1 with ⟨hhI, hqhX, _⟩
            have hh0 : h ≠ 0 := by have := (Finset.mem_Ioo.mp hhI).1; omega
            have hdvd := smoothPart_dvd_smoothPart_mul (z := z) (by omega : q ≠ 0) hh0
            have hle := Nat.le_of_dvd (smoothPart_pos (mul_ne_zero (by omega) hh0)) hdvd
            exact Finset.mem_filter.mpr ⟨hhI, lt_of_lt_of_le hqhX hXH, lt_of_lt_of_le hsmh hle⟩
          calc ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
                  |((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h)| * |gMid H (H - q * h)|
              = ∑ h ∈ ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h)))).filter
                  (fun h => W < smoothPart z h),
                  |((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h)| * |gMid H (H - q * h)| := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun h hh hnot => ?_
                have hleW : smoothPart z h ≤ W := by
                  by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hh, by omega⟩)
                have hh1 : 1 ≤ h := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hh).1).1
                rw [hmob_eq h hh1 hleW, sub_self, abs_zero, zero_mul]
            _ ≤ ∑ h ∈ ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h)))).filter
                  (fun h => W < smoothPart z h),
                  (2 * (tauK 2 h : ℝ)) * (tauK k (H - q * h) : ℝ) := by
                refine Finset.sum_le_sum fun h hh => ?_
                have hh1 : 1 ≤ h := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1).1
                exact mul_le_mul (hmob_abs h hh1) (hk2 ▸ abs_gMid_le_tauK2 H _) (abs_nonneg _) (by positivity)
            _ ≤ ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ W < smoothPart z (q * h)),
                  (2 * (tauK 2 h : ℝ)) * (tauK k (H - q * h) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_h fun _ _ _ => by positivity
      _ ≤ 2 * L * ∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) := by
          have hpull : ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
              ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ W < smoothPart z (q * h)),
                (2 * (tauK 2 h : ℝ)) * (tauK k (H - q * h) : ℝ) =
              2 * L * ∑ p ∈ (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter
                (fun p => p.1 * p.2 < H ∧ W < smoothPart z (p.1 * p.2)),
                (tauK 2 p.2 : ℝ) * (tauK k (H - p.1 * p.2) : ℝ) := by
            rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            conv_lhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
          rw [hpull]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          set Pset := (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter
            (fun p => p.1 * p.2 < H ∧ W < smoothPart z (p.1 * p.2))
          have hmaps : ∀ p ∈ Pset, p.1 * p.2 ∈ S_tail := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpP, hlt, hsm⟩
            rcases Finset.mem_product.mp hpP with ⟨hq, hh⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
              ⟨Nat.mul_pos (Finset.mem_Icc.mp hq).1 (Finset.mem_Ioo.mp hh).1, hlt⟩, hsm⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun w hw => ?_
          have hw1 : 1 ≤ w := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hw).1).1
          have hfib : ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w),
              (tauK 2 p.2 : ℝ) * (tauK k (H - p.1 * p.2) : ℝ) ≤
              (∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ)) * (tauK k (H - w) : ℝ) := by
            rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
              ← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hinj : Set.InjOn Prod.fst ((Pset.filter (fun p => p.1 * p.2 = w)) : Set (ℕ × ℕ)) := by
              intro a ha b hb hab
              have haeq := (Finset.mem_filter.mp ha).2
              have hbeq := (Finset.mem_filter.mp hb).2
              have ha1 : 1 ≤ a.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp ha).1).1).1).1
              exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left ha1 (by rw [haeq, ← hbeq, hab]))
            have hsub_d : (Pset.filter (fun p => p.1 * p.2 = w)).image Prod.fst ⊆ w.divisors := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
            calc ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w), (tauK 2 p.2 : ℝ)
                = ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w), (tauK 2 (w / p.1) : ℝ) := by
                  refine Finset.sum_congr rfl fun p hp => ?_
                  have hq1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hp).1).1).1).1
                  rw [← (Finset.mem_filter.mp hp).2, Nat.mul_div_cancel_left _ hq1]
              _ = ∑ q ∈ (Pset.filter (fun p => p.1 * p.2 = w)).image Prod.fst, (tauK 2 (w / q) : ℝ) :=
                  (Finset.sum_image (f := fun q => (tauK 2 (w / q) : ℝ)) (g := Prod.fst)
                    (fun a ha b hb hab => hinj ha hb hab)).symm
              _ ≤ ∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun _ _ _ => Nat.cast_nonneg _
          have htau3 : (∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ)) = (tauK 3 w : ℝ) := by
            rw [tauK_succ]; push_cast; rfl
          rwa [htau3] at hfib
  have hcs : (∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2 ≤
      (S_tail.card : ℝ) * ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_tail (fun _ => (1 : ℝ))
      (fun w => (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    calc ∑ w ∈ S_tail, ((tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2
        = ∑ w ∈ S_tail, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have htauH : ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) ≤
      (H : ℝ) * (L + 1) ^ E_tau := sum_tauK3_tauKk_sq_le k H hk (by omega)
  have hLplus1 : L + 1 ≤ 2 * L := by linarith
  have hsq_bd : (∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2 ≤
      (C_rk * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) ^ 2 := by
    calc (∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2
        ≤ (C_rk * (H : ℝ) / L ^ A_rk) * ((H : ℝ) * (L + 1) ^ E_tau) :=
          hcs.trans (mul_le_mul hrk htauH (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ ≤ (C_rk * (H : ℝ) / L ^ A_rk) * ((H : ℝ) * (2 * L) ^ E_tau) := by gcongr
      _ = (C_rk * (2 : ℝ) ^ E_tau) * (H : ℝ) ^ 2 * (L ^ (E_tau : ℝ) / L ^ A_rk) := by
          rw [mul_pow, Real.rpow_natCast]; ring
      _ ≤ (C_rk * (2 : ℝ) ^ E_tau) * (H : ℝ) ^ 2 * (1 / L ^ (2 * A + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul,
            ← Real.rpow_add hLpos]
          exact Real.rpow_le_rpow_of_exponent_le hL1.le (by dsimp only [A_rk]; linarith)
      _ = (C_rk * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) ^ 2 := by
          rw [div_pow, ← Real.rpow_natCast (L ^ (A + 1)), ← Real.rpow_mul hLpos.le]
          have : (A + 1) * (2 : ℕ) = 2 * A + 2 := by push_cast; ring
          rw [this]; ring
  have hsum_le : ∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) ≤
      Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) := by
    have h1 := Real.sqrt_le_sqrt hsq_bd
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact h1
  rw [hdiff_eq]
  calc _ ≤ 2 * L * (Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1))) :=
        htriA.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = 2 * Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) * (H : ℝ) / L ^ A := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
        have hLA : L ^ A ≠ 0 := (Real.rpow_pos_of_pos hLpos A).ne'
        field_simp [hLpos.ne', hLA]

private lemma typeI_stepB_bonferroni_err {k H X r : ℕ} {A : ℝ}
    (hk : 1 ≤ k) (hk2 : k = 2) (hH : 16 ≤ H) (hXH : X ≤ H) (hA : 0 < A) (hL16 : 16 ≤ Real.log (H : ℝ))
    (hr1 : 1 ≤ r)
    (hr_ge : (2 * A + ((81 + k ^ 4 : ℕ) : ℝ) + 120) * (Real.log (Real.log (H : ℝ)) + 30) ≤ ((r - 1 : ℕ) : ℝ))
    (_isLiouville : Bool) (Q : Finset ℕ)
    (hQsub : Q ⊆ (Finset.Icc 2 ⌊Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime)
    (a : ℕ → ℝ) (ha_bd : ∀ q ∈ Finset.Icc 1 (⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 4), |a q| ≤ Real.log (H : ℝ)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let mobTr : ℕ → ℝ := fun h =>
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ)
    let bonf : ℕ → ℝ := fun u =>
      ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
    |(∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          mobTr h * gMid H (H - q * h)) -
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * gMid H (H - q * h))| ≤
      Real.sqrt (3 * (2 : ℝ) ^ (81 + k ^ 4)) * (H : ℝ) / L ^ A := by
  classical
  intro L z W mobTr bonf
  set E_tau : ℕ := 81 + k ^ 4
  set K_r : ℝ := 2 * A + (E_tau : ℝ) + 120
  set isZsm : ℕ → Prop := fun d => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  have hKr_ge10 : 10 ≤ K_r := by dsimp only [K_r]; linarith
  have hQprime : ∀ p ∈ Q, p.Prime := fun p hp => (Finset.mem_filter.mp (hQsub hp)).2
  have hdiff_eq :
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * gMid H (H - q * h)) -
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          mobTr h * gMid H (H - q * h)) =
      ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * (bonf (H - q * h) - (if ∀ p ∈ Q, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0)) *
            gMid H (H - q * h) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub]; congr 1
    have hA_rew : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
        mobTr h * gMid H (H - q * h) =
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * (if ∀ p ∈ Q, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0) * gMid H (H - q * h) := by
      have hfilt : ((Finset.Ioo 0 H).filter (fun h => q * h < X)).filter
          (fun h => ∀ p ∈ Q, ¬ p ∣ (H - q * h)) =
          (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))) := by
        ext h; simp only [Finset.mem_filter]; tauto
      conv_lhs => rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
    rw [hA_rew, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => by ring
  set B_err : ℕ → ℝ := fun u =>
    ∑ D ∈ Q.powersetCard (2 * r), (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
  have hmob_le_tau2 : ∀ h : ℕ, 1 ≤ h → |mobTr h| ≤ (tauK 2 h : ℝ) := by
    intro h hh1
    dsimp only [mobTr]
    have hsub_d : (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d) ⊆ h.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2.1, by omega⟩
    calc |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), (ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), |(ArithmeticFunction.moebius d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => abs_moebius_real_le_one d
      _ = (((Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d)).card : ℝ) := by simp
      _ ≤ (h.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_d
      _ = (tauK 2 h : ℝ) := by rw [tauK_two]
  have htriB :
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * (bonf (H - q * h) - (if ∀ p ∈ Q, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0)) *
            gMid H (H - q * h)| ≤
      L * ∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w) := by
    calc _ ≤ ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H),
              (tauK 2 h : ℝ) * (tauK k (H - q * h) : ℝ) * B_err (H - q * h) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
          rw [abs_mul]
          refine mul_le_mul (ha_bd q hq) ?_ (abs_nonneg _) hLpos.le
          have hsubX : (Finset.Ioo 0 H).filter (fun h => q * h < X) ⊆
              (Finset.Ioo 0 H).filter (fun h => q * h < H) := fun h hh => by
            rcases Finset.mem_filter.mp hh with ⟨hI, hlt⟩
            exact Finset.mem_filter.mpr ⟨hI, lt_of_lt_of_le hlt hXH⟩
          refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ =>
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
          have hh1 : 1 ≤ h := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hh).1).1
          have hb := bonferroni_even_err_le Q hQprime r hr1 (H - q * h)
          have habs_b : |bonf (H - q * h) - (if ∀ p ∈ Q, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0)| ≤
              B_err (H - q * h) := by
            rw [abs_of_nonneg hb.1]; exact hb.2
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul (hmob_le_tau2 h hh1) habs_b (abs_nonneg _) (Nat.cast_nonneg _))
            (hk2 ▸ abs_gMid_le_tauK2 H _) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (le_trans (abs_nonneg _) habs_b))).trans_eq (by ring)
      _ ≤ L * ∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w) := by
          have hpull : ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
              ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H),
                (tauK 2 h : ℝ) * (tauK k (H - q * h) : ℝ) * B_err (H - q * h) =
              L * ∑ p ∈ (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter (fun p => p.1 * p.2 < H),
                (tauK 2 p.2 : ℝ) * (tauK k (H - p.1 * p.2) : ℝ) * B_err (H - p.1 * p.2) := by
            rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            conv_lhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
          rw [hpull]
          refine mul_le_mul_of_nonneg_left ?_ hLpos.le
          set Pset := (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter (fun p => p.1 * p.2 < H)
          have hmaps : ∀ p ∈ Pset, p.1 * p.2 ∈ Finset.Ioo 0 H := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩
            rcases Finset.mem_product.mp hpP with ⟨hq, hh⟩
            exact Finset.mem_Ioo.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hq).1 (Finset.mem_Ioo.mp hh).1, hlt⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun w hw => ?_
          have hw1 : 1 ≤ w := (Finset.mem_Ioo.mp hw).1
          have hBnn : 0 ≤ B_err (H - w) := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hfib : ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w),
              (tauK 2 p.2 : ℝ) * (tauK k (H - p.1 * p.2) : ℝ) * B_err (H - p.1 * p.2) ≤
              (∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ)) * ((tauK k (H - w) : ℝ) * B_err (H - w)) := by
            rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, mul_assoc],
              ← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hBnn)
            have hinj : Set.InjOn Prod.fst ((Pset.filter (fun p => p.1 * p.2 = w)) : Set (ℕ × ℕ)) := by
              intro a ha b hb hab
              have haeq := (Finset.mem_filter.mp ha).2
              have hbeq := (Finset.mem_filter.mp hb).2
              have ha1 : 1 ≤ a.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp ha).1).1).1).1
              exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left ha1 (by rw [haeq, ← hbeq, hab]))
            have hsub_d : (Pset.filter (fun p => p.1 * p.2 = w)).image Prod.fst ⊆ w.divisors := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
            calc ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w), (tauK 2 p.2 : ℝ)
                = ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w), (tauK 2 (w / p.1) : ℝ) := by
                  refine Finset.sum_congr rfl fun p hp => ?_
                  have hq1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hp).1).1).1).1
                  rw [← (Finset.mem_filter.mp hp).2, Nat.mul_div_cancel_left _ hq1]
              _ = ∑ q ∈ (Pset.filter (fun p => p.1 * p.2 = w)).image Prod.fst, (tauK 2 (w / q) : ℝ) :=
                  (Finset.sum_image (f := fun q => (tauK 2 (w / q) : ℝ)) (g := Prod.fst)
                    (fun a ha b hb hab => hinj ha hb hab)).symm
              _ ≤ ∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun _ _ _ => Nat.cast_nonneg _
          have htau3 : (∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ)) = (tauK 3 w : ℝ) := by
            rw [tauK_succ]; push_cast; rfl
          rw [htau3, ← mul_assoc] at hfib; exact hfib
  have hLamQ : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ≤ Real.log L + 30 := by
    set zQ := Real.exp (L ^ ((1 : ℝ) / 2))
    have hL12_4 : (4 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
      have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
    have hzQ4 : (4 : ℝ) ≤ zQ := le_trans (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_le_exp.mpr hL12_4)
    have hfl4 : 4 ≤ ⌊zQ⌋₊ := Nat.le_floor hzQ4
    have hsubQ1 : Q ⊆ (Finset.Icc 1 ⌊zQ⌋₊).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp (hQsub hp) with ⟨hI, hpr⟩
      rcases Finset.mem_Icc.mp hI with ⟨h2, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hpr⟩
    have hrec := (reciprocal_prime_sum_Icc_bounds ⌊zQ⌋₊ hfl4).2
    have hlogfl : Real.log (⌊zQ⌋₊ : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
      have hpos : (0 : ℝ) < (⌊zQ⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊zQ⌋₊)
      calc Real.log (⌊zQ⌋₊ : ℝ) ≤ Real.log zQ := Real.log_le_log hpos (Nat.floor_le (by positivity))
        _ = L ^ ((1 : ℝ) / 2) := Real.log_exp _
    have hlogfl_pos : (0 : ℝ) < Real.log (⌊zQ⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊zQ⌋₊))
    have hll : Real.log (Real.log (⌊zQ⌋₊ : ℝ)) ≤ Real.log L := by
      calc Real.log (Real.log (⌊zQ⌋₊ : ℝ))
          ≤ Real.log (L ^ ((1 : ℝ) / 2)) := Real.log_le_log hlogfl_pos hlogfl
        _ = ((1 : ℝ) / 2) * Real.log L := Real.log_rpow hLpos _
        _ ≤ Real.log L := by linarith [Real.log_nonneg hL1.le]
    calc ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 ⌊zQ⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubQ1 fun _ _ _ => by positivity
      _ ≤ Real.log (Real.log (⌊zQ⌋₊ : ℝ)) + 30 := hrec
      _ ≤ Real.log L + 30 := by linarith
  have h20 : 20 * (Real.log L + 30) ≤ (2 * (r - 1) : ℝ) := by
    have : 0 ≤ Real.log L + 30 := by linarith [Real.log_nonneg hL1.le]
    have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_sub hr1
    nlinarith [hr_ge, hKr_ge10, hr_cast]
  have hB_sq : ∑ w ∈ Finset.Ioo 0 H, (B_err (H - w)) ^ 2 ≤ 3 * (H : ℝ) / L ^ K_r := by
    have hbij : ∑ w ∈ Finset.Ioo 0 H, (B_err (H - w)) ^ 2 = ∑ u ∈ Finset.Ioo 0 H, (B_err u) ^ 2 := by
      refine Finset.sum_bij (fun w _ => H - w) ?_ ?_ ?_ ?_
      · intro w hw; rcases Finset.mem_Ioo.mp hw with ⟨h1, h2⟩; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Ioo.mp ha with ⟨_, ha2⟩; rcases Finset.mem_Ioo.mp hb with ⟨_, hb2⟩; omega
      · intro u hu; rcases Finset.mem_Ioo.mp hu with ⟨hu1, hu2⟩
        exact ⟨H - u, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hraw := sum_bonferroni_err_sq_le H r hr1 Q hQprime (Real.log L + 30) hLamQ h20
    have h35 : ((3 : ℝ) / 5) ^ (2 * (r - 1)) ≤ 1 / L ^ K_r := by
      have h925 : (9 : ℝ) / 25 ≤ Real.exp (-1) := by
        rw [Real.exp_neg]
        have he : Real.exp 1 < 25 / 9 := by linarith [Real.exp_one_lt_d9]
        have h1 : (25 / 9 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) he.le
        norm_num at h1; exact h1
      have hpow_le : ((3 : ℝ) / 5) ^ (2 * (r - 1)) ≤ Real.exp (-((r - 1 : ℕ) : ℝ)) := by
        calc ((3 : ℝ) / 5) ^ (2 * (r - 1))
            = (((3 : ℝ) / 5) ^ 2) ^ (r - 1) := by rw [pow_mul]
          _ = ((9 : ℝ) / 25) ^ (r - 1) := by norm_num
          _ ≤ (Real.exp (-1)) ^ (r - 1) := pow_le_pow_left₀ (by norm_num) h925 (r - 1)
          _ = Real.exp (-((r - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_le : Real.exp (-((r - 1 : ℕ) : ℝ)) ≤ 1 / L ^ K_r := by
        rw [one_div, ← Real.rpow_neg hLpos.le, Real.rpow_def_of_pos hLpos]
        apply Real.exp_le_exp.mpr
        have hKr0 : 0 ≤ K_r := by linarith
        nlinarith [hr_ge, hKr0]
      exact hpow_le.trans hexp_le
    calc ∑ u ∈ Finset.Ioo 0 H, (B_err u) ^ 2
        ≤ 3 * (H : ℝ) * ((3 : ℝ) / 5) ^ (2 * (r - 1)) := hraw
      _ ≤ 3 * (H : ℝ) * (1 / L ^ K_r) := mul_le_mul_of_nonneg_left h35 (by positivity)
      _ = 3 * (H : ℝ) / L ^ K_r := by ring
  have hcsB : (∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w)) ^ 2 ≤
      (3 * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioo 0 H)
      (fun w => (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) (fun w => B_err (H - w))
    have htauH : ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2 ≤
        (H : ℝ) * (L + 1) ^ E_tau := by
      have hrew : ∀ w ∈ Finset.Ioo 0 H,
          ((tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2 = (tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew]
      exact sum_tauK3_tauKk_sq_le k H hk (by omega)
    have hLplus1 : L + 1 ≤ 2 * L := by linarith
    calc (∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w)) ^ 2
        ≤ ((H : ℝ) * (L + 1) ^ E_tau) * (3 * (H : ℝ) / L ^ K_r) :=
          h1.trans (mul_le_mul htauH hB_sq (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ ≤ ((H : ℝ) * (2 * L) ^ E_tau) * (3 * (H : ℝ) / L ^ K_r) := by gcongr
      _ = (3 * (2 : ℝ) ^ E_tau) * (H : ℝ) ^ 2 * (L ^ (E_tau : ℝ) / L ^ K_r) := by
          rw [mul_pow, Real.rpow_natCast]; ring
      _ ≤ (3 * (2 : ℝ) ^ E_tau) * (H : ℝ) ^ 2 * (1 / L ^ (2 * A + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul,
            ← Real.rpow_add hLpos]
          exact Real.rpow_le_rpow_of_exponent_le hL1.le (by dsimp only [K_r]; linarith)
      _ = (3 * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) ^ 2 := by
          rw [div_pow, ← Real.rpow_natCast (L ^ (A + 1)), ← Real.rpow_mul hLpos.le]
          have : (A + 1) * (2 : ℕ) = 2 * A + 2 := by push_cast; ring
          rw [this]; ring
  have hsum_nn : 0 ≤ ∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hsum_le : ∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w) ≤
      Real.sqrt (3 * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) := by
    have h1 := Real.sqrt_le_sqrt hcsB
    rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact h1
  rw [abs_sub_comm, hdiff_eq]
  calc _ ≤ L * (Real.sqrt (3 * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1))) :=
        htriB.trans (mul_le_mul_of_nonneg_left hsum_le hLpos.le)
    _ = Real.sqrt (3 * (2 : ℝ) ^ E_tau) * (H : ℝ) / L ^ A := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
        have hLA : L ^ A ≠ 0 := (Real.rpow_pos_of_pos hLpos A).ne'
        field_simp [hLpos.ne', hLA]

private lemma typeI_stepC_main_ap_bound {_k H X r : ℕ} {A C_ap : ℝ}
    (hH : 16 ≤ H) (hXH : X ≤ H) (hL16 : 16 ≤ Real.log (H : ℝ)) (hCap1 : 1 ≤ C_ap)
    (hprod_exp : 2 * (r : ℝ) * (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (H : ℝ) / 100)
    (hQcnt_exp : ((2 * r + 1 : ℕ) : ℝ) * (Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) ≤
      (H : ℝ) ^ ((1 : ℝ) / 100))
    (hLA1 : (Real.log (H : ℝ)) ^ (A + 1) ≤ (H : ℝ) ^ ((3 : ℝ) / 100))
    (_isLiouville : Bool) (Q : Finset ℕ)
    (hQsub : Q ⊆ (Finset.Icc 2 ⌊Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime)
    (a : ℕ → ℝ) (ha_bd : ∀ q ∈ Finset.Icc 1 (⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 4), |a q| ≤ Real.log (H : ℝ))
    (hap : ∀ (M c : ℕ), 1 ≤ M →
      |∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = c % M), gMid H n| ≤
        C_ap * (M : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((89 : ℝ) / 100)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let mobTr : ℕ → ℝ := fun h =>
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ)
    let bonf : ℕ → ℝ := fun u =>
      ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
    |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
      ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
        mobTr h * bonf (H - q * h) * gMid H (H - q * h)| ≤
      2 * C_ap * (H : ℝ) / L ^ A := by
  classical
  intro L z W mobTr bonf
  have hLpos : (0 : ℝ) < L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hQprime : ∀ p ∈ Q, p.Prime := fun p hp => (Finset.mem_filter.mp (hQsub hp)).2
  set isZsm : ℕ → Prop := fun d => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z
  set Dset := Q.powerset.filter (fun D => D.card ≤ 2 * r)
  set Zset := (Finset.Icc 1 W).filter isZsm
  have hSB_rew :
      ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * gMid H (H - q * h) =
      ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) *
          ∑ D ∈ Dset, (-1 : ℝ) ^ D.card *
            ∑ u ∈ (Finset.Ioo (H - X) H).filter (fun u => u % (q * d) = H % (q * d) ∧ (∏ p ∈ D, p) ∣ u),
              gMid H u := by
    refine Finset.sum_congr rfl fun q hq => ?_
    congr 1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hexp : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * gMid H (H - q * h) =
        ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) *
          ∑ D ∈ Dset, (-1 : ℝ) ^ D.card *
            ∑ h ∈ ((Finset.Ioo 0 H).filter (fun h => q * h < X)).filter
              (fun h => d ∣ h ∧ (∏ p ∈ D, p) ∣ (H - q * h)),
              gMid H (H - q * h) := by
      have h1 : ∀ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * gMid H (H - q * h) =
          ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) *
            ∑ D ∈ Dset, (-1 : ℝ) ^ D.card *
              (if d ∣ h ∧ (∏ p ∈ D, p) ∣ (H - q * h) then gMid H (H - q * h) else 0) := by
        intro h _
        have hmob : mobTr h = ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) * (if d ∣ h then (1 : ℝ) else 0) := by
          dsimp only [mobTr, Zset]
          have hfilt : ((Finset.Icc 1 W).filter isZsm).filter (fun d => d ∣ h) =
              (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d) := by
            ext d; simp only [Finset.mem_filter]; tauto
          conv_lhs => rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
        rw [hmob, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [bonf]
        rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases h1d : d ∣ h <;> by_cases h2D : (∏ p ∈ D, p) ∣ (H - q * h) <;> simp [h1d, h2D]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter]
    rw [hexp]
    refine Finset.sum_congr rfl fun d hd => ?_
    congr 1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    refine Finset.sum_congr rfl fun D _ => ?_
    congr 1
    refine Finset.sum_bij (fun h _ => H - q * h) ?_ ?_ ?_ ?_
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hh1, hdh, hDu⟩
      rcases Finset.mem_filter.mp hh1 with ⟨hhI, hqhX⟩
      have hhpos : 0 < h := (Finset.mem_Ioo.mp hhI).1
      have hqhpos : 0 < q * h := Nat.mul_pos hq1 hhpos
      have hqd_dvd : q * d ∣ q * h := mul_dvd_mul_left q hdh
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_, hDu⟩
      have hadd : (H - q * h) + q * h = H := Nat.sub_add_cancel (by omega)
      calc (H - q * h) % (q * d) = ((H - q * h) + q * h) % (q * d) := by
            rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hqd_dvd, add_zero, Nat.mod_mod]
        _ = H % (q * d) := by rw [hadd]
    · intro a ha b hb hab
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp ha).1 with ⟨_, haX⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hb).1 with ⟨_, hbX⟩
      have hqa_eq : q * a = q * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hq1 hqa_eq
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, humod, hDu⟩
      rcases Finset.mem_Ioo.mp huI with ⟨hu_lo, hu_hi⟩
      have hqd_dvd : q * d ∣ H - u := (Nat.modEq_iff_dvd' hu_hi.le).mp humod
      have hq_dvd : q ∣ H - u := dvd_trans (dvd_mul_right q d) hqd_dvd
      set h := (H - u) / q
      have hqh : q * h = H - u := Nat.mul_div_cancel' hq_dvd
      have hdh : d ∣ h := by
        rcases hqd_dvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hq1
        calc q * h = H - u := hqh
          _ = q * d * m := hm
          _ = q * (d * m) := by ring
      have hhpos : 0 < h := by
        by_contra h0
        have hz : h = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, mul_zero] at hqh; omega
      have hhH : h < H := by
        have : h ≤ q * h := Nat.le_mul_of_pos_left h hq1
        omega
      refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hhpos, hhH⟩, by omega⟩,
        hdh, by rw [hqh]; convert hDu using 1; omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hSB_rew]
  have hinner_bd : ∀ q ∈ Finset.Icc 1 (W ^ 4), ∀ d ∈ Zset, ∀ D ∈ Dset,
      |∑ u ∈ (Finset.Ioo (H - X) H).filter (fun u => u % (q * d) = H % (q * d) ∧ (∏ p ∈ D, p) ∣ u),
        gMid H u| ≤ C_ap * ((H : ℝ) + 1) ^ ((90 : ℝ) / 100) := by
    intro q hq d hd D hD
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqW : q ≤ W ^ 4 := (Finset.mem_Icc.mp hq).2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdW : d ≤ W := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hDQ : D ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    have hDcard : D.card ≤ 2 * r := (Finset.mem_filter.mp hD).2
    set M₁ := q * d
    set M₂ := ∏ p ∈ D, p
    have hM₁ : 1 ≤ M₁ := Nat.mul_pos hq1 hd1
    have hM₂ : 1 ≤ M₂ := Finset.prod_pos fun p hp => (hQprime p (hDQ hp)).pos
    by_cases hg : Nat.gcd M₁ M₂ ∣ H
    · obtain ⟨c, hc⟩ := crt_mod_zero_iff hM₁ hM₂ hg
      have hfilt : (Finset.Ioo (H - X) H).filter (fun u => u % M₁ = H % M₁ ∧ M₂ ∣ u) =
          (Finset.Ioo (H - X) H).filter (fun u => u % (Nat.lcm M₁ M₂) = c % (Nat.lcm M₁ M₂)) := by
        ext u; simp only [Finset.mem_filter]; rw [hc u]
      rw [hfilt]
      have hlcm1 : 1 ≤ Nat.lcm M₁ M₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hraw := hap (Nat.lcm M₁ M₂) c hlcm1
      have hM₂_le : (M₂ : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
        have hp_le : ∀ p ∈ D, (p : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) := fun p hp =>
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (hQsub (hDQ hp))).1).2)
            (Nat.floor_le (by positivity))
        calc (M₂ : ℝ) = ∏ p ∈ D, (p : ℝ) := by simp [M₂]
          _ ≤ ∏ _p ∈ D, Real.exp (L ^ ((1 : ℝ) / 2)) :=
              prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) hp_le
          _ = (Real.exp (L ^ ((1 : ℝ) / 2))) ^ D.card := by simp
          _ = Real.exp ((D.card : ℝ) * L ^ ((1 : ℝ) / 2)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (2 * (r : ℝ) * L ^ ((1 : ℝ) / 2)) := by
              apply Real.exp_le_exp.mpr
              have hDc : (D.card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hDcard
              nlinarith [Real.rpow_nonneg hLpos.le ((1 : ℝ) / 2)]
          _ ≤ Real.exp (L / 100) := Real.exp_le_exp.mpr hprod_exp
          _ = (H : ℝ) ^ ((1 : ℝ) / 100) := by rw [Real.rpow_def_of_pos hHpos]; congr 1; ring
      have hW_le : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
      have hlcm_le : (Nat.lcm M₁ M₂ : ℝ) ≤ ((H : ℝ) + 1) ^ ((6 : ℝ) / 100) := by
        have hlcm_nat : Nat.lcm M₁ M₂ ≤ M₁ * M₂ :=
          Nat.le_of_dvd (Nat.mul_pos hM₁ hM₂) (Nat.lcm_dvd (dvd_mul_right M₁ M₂) (dvd_mul_left M₂ M₁))
        calc (Nat.lcm M₁ M₂ : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by exact_mod_cast hlcm_nat
          _ = (q : ℝ) * (d : ℝ) * (M₂ : ℝ) := by push_cast [M₁]; rfl
          _ ≤ (W : ℝ) ^ 4 * (W : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 100) := by
              have hq' : (q : ℝ) ≤ (W : ℝ) ^ 4 := by exact_mod_cast hqW
              have hd' : (d : ℝ) ≤ (W : ℝ) := by exact_mod_cast hdW
              gcongr
          _ ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) := by
              gcongr
          _ = (H : ℝ) ^ ((6 : ℝ) / 100) := by
              rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 100)) 4, ← Real.rpow_mul hHpos.le,
                ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
              congr 1; norm_num
          _ ≤ ((H : ℝ) + 1) ^ ((6 : ℝ) / 100) := Real.rpow_le_rpow hHpos.le (by linarith) (by norm_num)
      have hpow_le : (Nat.lcm M₁ M₂ : ℝ) ^ ((2 : ℝ) / 1000) ≤ ((H : ℝ) + 1) ^ ((1 : ℝ) / 100) := by
        calc (Nat.lcm M₁ M₂ : ℝ) ^ ((2 : ℝ) / 1000)
            ≤ (((H : ℝ) + 1) ^ ((6 : ℝ) / 100)) ^ ((2 : ℝ) / 1000) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hlcm_le (by norm_num)
          _ = ((H : ℝ) + 1) ^ ((12 : ℝ) / 100000) := by rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((H : ℝ) + 1) ^ ((1 : ℝ) / 100) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc |∑ u ∈ (Finset.Ioo (H - X) H).filter (fun u => u % (Nat.lcm M₁ M₂) = c % (Nat.lcm M₁ M₂)),
              gMid H u|
          ≤ C_ap * (Nat.lcm M₁ M₂ : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((89 : ℝ) / 100) := hraw
        _ ≤ C_ap * ((H : ℝ) + 1) ^ ((1 : ℝ) / 100) * ((H : ℝ) + 1) ^ ((89 : ℝ) / 100) := by gcongr
        _ = C_ap * ((H : ℝ) + 1) ^ ((90 : ℝ) / 100) := by
            rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; norm_num
    · have hemp : (Finset.Ioo (H - X) H).filter (fun u => u % M₁ = H % M₁ ∧ M₂ ∣ u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ ⟨hu1, hu2⟩
        have hg1 : Nat.gcd M₁ M₂ ∣ M₁ := Nat.gcd_dvd_left M₁ M₂
        have hg2 : Nat.gcd M₁ M₂ ∣ M₂ := Nat.gcd_dvd_right M₁ M₂
        have hgu : Nat.gcd M₁ M₂ ∣ u := dvd_trans hg2 hu2
        have hmod0 : H % (Nat.gcd M₁ M₂) = 0 := by
          have := Nat.ModEq.of_dvd hg1 hu1
          rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hgu] at this
          exact this.symm
        exact hg (Nat.dvd_of_mod_eq_zero hmod0)
      rw [hemp, Finset.sum_empty, abs_zero]
      positivity
  have hDset_card : (Dset.card : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    have hcard_nat : Dset.card ≤ (2 * r + 1) * (Q.card + 1) ^ (2 * r) := by
      have h1 : Dset ⊆ (Finset.range (2 * r + 1)).biUnion (fun j => Q.powersetCard j) := by
        intro D hD
        rcases Finset.mem_filter.mp hD with ⟨hDp, hDc⟩
        exact Finset.mem_biUnion.mpr ⟨D.card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hDp, rfl⟩⟩
      calc Dset.card ≤ ((Finset.range (2 * r + 1)).biUnion (fun j => Q.powersetCard j)).card :=
            Finset.card_le_card h1
        _ ≤ ∑ j ∈ Finset.range (2 * r + 1), (Q.powersetCard j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range (2 * r + 1), (Q.card + 1) ^ (2 * r) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.card_powersetCard]
            calc Q.card.choose j ≤ Q.card ^ j := Nat.choose_le_pow _ _
              _ ≤ (Q.card + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ _) _
              _ ≤ (Q.card + 1) ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hj; omega)
        _ = (2 * r + 1) * (Q.card + 1) ^ (2 * r) := by simp
    have hQ_le : (Q.card : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) := by
      have h1 : Q.card ≤ ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊ := by
        calc Q.card ≤ ((Finset.Icc 2 ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime).card :=
              Finset.card_le_card hQsub
          _ ≤ (Finset.Icc 2 ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊).card := Finset.card_filter_le _ _
          _ ≤ ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊ := by simp
      exact (Nat.cast_le (α := ℝ).mpr h1).trans (Nat.floor_le (by positivity))
    calc (Dset.card : ℝ)
        ≤ ((2 * r + 1 : ℕ) : ℝ) * ((Q.card : ℝ) + 1) ^ (2 * r) := by exact_mod_cast hcard_nat
      _ ≤ ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) := by gcongr
      _ ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := hQcnt_exp
  have hW_le : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hZcard : (Zset.card : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    have h1 : Zset.card ≤ W := (Finset.card_filter_le _ _).trans_eq (by simp)
    exact (Nat.cast_le (α := ℝ).mpr h1).trans hW_le
  have hqcard : ((Finset.Icc 1 (W ^ 4)).card : ℝ) ≤ (H : ℝ) ^ ((4 : ℝ) / 100) := by
    have h1 : (Finset.Icc 1 (W ^ 4)).card = W ^ 4 := by simp
    rw [h1, Nat.cast_pow]
    calc (W : ℝ) ^ 4 ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le 4
      _ = (H : ℝ) ^ ((4 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
  have hH1_90 : ((H : ℝ) + 1) ^ ((90 : ℝ) / 100) ≤ 2 * (H : ℝ) ^ ((90 : ℝ) / 100) := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have hle : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by linarith
    calc ((H : ℝ) + 1) ^ ((90 : ℝ) / 100)
        ≤ (2 * (H : ℝ)) ^ ((90 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (2 : ℝ) ^ ((90 : ℝ) / 100) * (H : ℝ) ^ ((90 : ℝ) / 100) :=
          Real.mul_rpow (by norm_num) hHpos.le
      _ ≤ 2 * (H : ℝ) ^ ((90 : ℝ) / 100) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (90 : ℝ) / 100 ≤ 1)
  calc |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) *
            ∑ D ∈ Dset, (-1 : ℝ) ^ D.card *
              ∑ u ∈ (Finset.Ioo (H - X) H).filter (fun u => u % (q * d) = H % (q * d) ∧ (∏ p ∈ D, p) ∣ u),
                gMid H u|
      ≤ ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
          ∑ d ∈ Zset, (1 : ℝ) *
            ∑ D ∈ Dset, (1 : ℝ) * (C_ap * ((H : ℝ) + 1) ^ ((90 : ℝ) / 100)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        rw [abs_mul]
        refine mul_le_mul (ha_bd q hq) ?_ (abs_nonneg _) hLpos.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [abs_mul]
        refine mul_le_mul (abs_moebius_real_le_one d) ?_ (abs_nonneg _) (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow]
        exact mul_le_mul_of_nonneg_left (hinner_bd q hq d hd D hD) (by norm_num)
    _ = ((Finset.Icc 1 (W ^ 4)).card : ℝ) * L * (Zset.card : ℝ) * (Dset.card : ℝ) *
          (C_ap * ((H : ℝ) + 1) ^ ((90 : ℝ) / 100)) := by
        simp only [one_mul, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (H : ℝ) ^ ((4 : ℝ) / 100) * L * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) *
          (C_ap * (2 * (H : ℝ) ^ ((90 : ℝ) / 100))) := by gcongr
    _ = 2 * C_ap * L * (H : ℝ) ^ ((96 : ℝ) / 100) := by
        have hmul : (H : ℝ) ^ ((4 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) *
            (H : ℝ) ^ ((90 : ℝ) / 100) = (H : ℝ) ^ ((96 : ℝ) / 100) := by
          rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]; congr 1; norm_num
        calc (H : ℝ) ^ ((4 : ℝ) / 100) * L * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) *
              (C_ap * (2 * (H : ℝ) ^ ((90 : ℝ) / 100)))
            = 2 * C_ap * L * ((H : ℝ) ^ ((4 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) *
                (H : ℝ) ^ ((90 : ℝ) / 100)) := by ring
          _ = 2 * C_ap * L * (H : ℝ) ^ ((96 : ℝ) / 100) := by rw [hmul]
    _ ≤ 2 * C_ap * (H : ℝ) / L ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)]
        have hLmul : L * L ^ A = L ^ (A + 1) := by rw [Real.rpow_add hLpos, Real.rpow_one]; ring
        have hHmul : (H : ℝ) ^ ((3 : ℝ) / 100) * (H : ℝ) ^ ((96 : ℝ) / 100) ≤ (H : ℝ) := by
          rw [← Real.rpow_add hHpos]
          calc (H : ℝ) ^ ((3 : ℝ) / 100 + (96 : ℝ) / 100)
              ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
            _ = (H : ℝ) := Real.rpow_one _
        calc 2 * C_ap * L * (H : ℝ) ^ ((96 : ℝ) / 100) * L ^ A
            = 2 * C_ap * (L * L ^ A) * (H : ℝ) ^ ((96 : ℝ) / 100) := by ring
          _ = 2 * C_ap * L ^ (A + 1) * (H : ℝ) ^ ((96 : ℝ) / 100) := by rw [hLmul]
          _ ≤ 2 * C_ap * (H : ℝ) ^ ((3 : ℝ) / 100) * (H : ℝ) ^ ((96 : ℝ) / 100) := by gcongr
          _ = 2 * C_ap * ((H : ℝ) ^ ((3 : ℝ) / 100) * (H : ℝ) ^ ((96 : ℝ) / 100)) := by ring
          _ ≤ 2 * C_ap * (H : ℝ) := by gcongr

private lemma reflected_typeI_avoid_Q_bound (hGRH : GRHProp)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ (H X : ℕ), H₀ ≤ H → X ≤ H →
      let L := Real.log (H : ℝ)
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      ∀ (Q : Finset ℕ),
      Q ⊆ (Finset.Icc 2 ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime →
      ∀ (a : ℕ → ℝ), (∀ q ∈ Finset.Icc 1 (W ^ 4), |a q| ≤ L) →
        |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
            gMid H (H - q * h)| ≤
          C * (H : ℝ) / L ^ A := by
  classical
  obtain ⟨C_ap, hCap1, hap⟩ := ap_gMid_Ioo_bound hGRH
  let k : ℕ := 2
  have hk : 1 ≤ k := by norm_num
  set E_tau : ℕ := 81 + k ^ 4
  set A_rk : ℝ := 2 * A + (E_tau : ℝ) + 4
  obtain ⟨C_rk, hCrk_pos, H₀_rk, hH₀_rk4, hrk⟩ := rankin_smooth_tail_bound A_rk (by positivity)
  set K_r : ℝ := 2 * A + (E_tau : ℝ) + 120
  obtain ⟨H₀_ev, hH₀_ev16, hEv⟩ := eventually_typeI_thresholds K_r A (by dsimp only [K_r]; linarith) hA
  set H₀ : ℕ := max H₀_rk H₀_ev
  set C_tot : ℝ := 2 * Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) + Real.sqrt (3 * (2 : ℝ) ^ E_tau) + 2 * C_ap
  refine ⟨C_tot, by positivity, H₀, le_trans (by norm_num) (le_trans hH₀_ev16 (le_max_right _ _)),
    fun H X hH hXH => ?_⟩
  intro L z W Q hQsub a ha_bd
  have hHrk : H₀_rk ≤ H := le_trans (le_max_left _ _) hH
  have hHev : H₀_ev ≤ H := le_trans (le_max_right _ _) hH
  have hH16 : 16 ≤ H := le_trans hH₀_ev16 hHev
  obtain ⟨hL16, hprod_exp, hQcnt_exp, hLA1⟩ := hEv H hHev
  set r : ℕ := max 2 ⌈K_r * (Real.log L + 30) + 1⌉₊
  have hr1 : 1 ≤ r := le_trans (by norm_num) (le_max_left _ _)
  have hr_ge : K_r * (Real.log L + 30) ≤ ((r - 1 : ℕ) : ℝ) := by
    have h1 : K_r * (Real.log L + 30) + 1 ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈K_r * (Real.log L + 30) + 1⌉₊)
    rw [Nat.cast_sub hr1, Nat.cast_one]; linarith
  have hA_err := typeI_stepA_smooth_trunc_err hk rfl hH16 hXH hL16 hCrk_pos false Q a ha_bd (hrk H hHrk)
  have hB_err := typeI_stepB_bonferroni_err hk rfl hH16 hXH hA hL16 hr1 hr_ge false Q hQsub a ha_bd
  have hC_err := typeI_stepC_main_ap_bound (_k := 2) hH16 hXH hL16 hCap1 hprod_exp hQcnt_exp hLA1
    false Q hQsub a ha_bd (fun M c hM => hap M c H X hM (by omega) hXH)
  dsimp only at hA_err hB_err hC_err
  set S_orig := ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
    ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
      (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
      gMid H (H - q * h)
  set mobTr : ℕ → ℝ := fun h =>
    ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ)
  set bonf : ℕ → ℝ := fun u =>
    ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ 2 * r),
      (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
  set S_A := ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
    ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
      mobTr h * gMid H (H - q * h)
  set S_B := ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
    ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
      mobTr h * bonf (H - q * h) * gMid H (H - q * h)
  have htri : |S_orig| ≤ |S_orig - S_A| + |S_A - S_B| + |S_B| := by
    have h1 := abs_add_le (S_orig - S_A) (S_A - S_B)
    have h2 := abs_add_le (S_orig - S_B) S_B
    have heq1 : (S_orig - S_A) + (S_A - S_B) = S_orig - S_B := by ring
    have heq2 : (S_orig - S_B) + S_B = S_orig := by ring
    rw [heq1] at h1; rw [heq2] at h2; linarith
  calc |S_orig|
      ≤ 2 * Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) * (H : ℝ) / L ^ A +
          Real.sqrt (3 * (2 : ℝ) ^ E_tau) * (H : ℝ) / L ^ A +
          2 * C_ap * (H : ℝ) / L ^ A := by linarith [htri, hA_err, hB_err, hC_err]
    _ = C_tot * (H : ℝ) / L ^ A := by simp only [C_tot]; ring

private lemma reflected_typeI_ford_bound (hGRH : GRHProp) (K : ℕ) (hK : 1 ≤ K)
    (ε A : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ (H X : ℕ), H₀ ≤ H → X ≤ H →
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      ∀ (J : Finset ℕ), J ∈ (Finset.range B).powersetCard (3 * K) →
      ∀ (a : ℕ → ℝ), (∀ q ∈ Finset.Icc 1 (W ^ 4), |a q| ≤ L) →
        |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
            gMid H (H - q * h)| ≤
          C * (H : ℝ) / L ^ A := by
  classical
  obtain ⟨C₀, hC₀pos, H₀, hH₀4, hbd⟩ := reflected_typeI_avoid_Q_bound hGRH A hA
  refine ⟨(2 : ℝ) ^ (3 * K) * C₀, by positivity, H₀, hH₀4, fun H X hH hXH => ?_⟩
  intro L B z W J hJmem a ha_bd
  rcases Finset.mem_powersetCard.mp hJmem with ⟨hJsub, hJcard⟩
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le (le_trans hH₀4 hH)
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hprPj_sub : ∀ j < B, prPj ε H j ⊆ (Finset.Icc 2 ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime := by
    intro j hjB p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr, _⟩
    have hp_le : (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
    have hpow : (2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ B := by
      have : j + 1 ≤ B := hjB
      calc (2 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) this
    have h2B : (2 : ℝ) ^ B ≤ L ^ (1 / 2 - ε / 4) := by
      have hB : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
        Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL.le)) hlog2.le)
      have hlog : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := (le_div_iff₀ hlog2).mp hB
      calc (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp ((1 / 2 - ε / 4) * Real.log L) := Real.exp_le_exp.mpr hlog
        _ = L ^ (1 / 2 - ε / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
    have hupper : Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) := by
      apply Real.exp_le_exp.mpr
      calc 2 * ((2 : ℝ) ^ j * L ^ (ε / 8)) = (2 * (2 : ℝ) ^ j) * L ^ (ε / 8) := by ring
        _ ≤ (2 : ℝ) ^ B * L ^ (ε / 8) := by gcongr
        _ ≤ L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) := by gcongr
        _ = L ^ (1 / 2 - ε / 8) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        _ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor (hp_le.trans hupper)⟩, hpr⟩
  set Q_T : Finset ℕ → Finset ℕ := fun T => (((Finset.range (J.max' hJne)) \ J) ∪ T).biUnion (prPj ε H)
  have hrew : ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
      ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
        (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
        gMid H (H - q * h) =
      ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
        ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))),
            gMid H (H - q * h) := by
    have hq_rew : ∀ q ∈ Finset.Icc 1 (W ^ 4),
        a q * ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          gMid H (H - q * h) =
        ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card * (a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))),
            gMid H (H - q * h)) := by
      intro q _
      have h1 : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          gMid H (H - q * h) =
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ))),
            (if patBlock ε H J (H - q * h) then (1 : ℝ) else 0) * gMid H (H - q * h) := by
        have hfilt : ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)))).filter
            (fun h => patBlock ε H J (H - q * h)) =
            (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
              patBlock ε H J (H - q * h)) := by
          ext h; simp only [Finset.mem_filter]; tauto
        conv_lhs => rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
      rw [h1]
      have h2 : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ))),
            (if patBlock ε H J (H - q * h) then (1 : ℝ) else 0) * gMid H (H - q * h) =
          ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
              (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))),
              gMid H (H - q * h) := by
        have hpt : ∀ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ))),
            (if patBlock ε H J (H - q * h) then (1 : ℝ) else 0) * gMid H (H - q * h) =
            ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
              ((if ∀ p ∈ Q_T T, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0) * gMid H (H - q * h)) := by
          intro h _
          rw [patBlock_indicator_inclusion_exclusion ε H J (H - q * h) hJsub hJne, Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hfilt : ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)))).filter
            (fun h => ∀ p ∈ Q_T T, ¬ p ∣ (H - q * h)) =
            (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
              (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))) := by
          ext h; simp only [Finset.mem_filter]; tauto
        conv_rhs => rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [Finset.sum_congr rfl hq_rew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum]
  rw [hrew]
  calc |∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
          ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
              (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))),
              gMid H (H - q * h)|
      ≤ ∑ T ∈ J.powerset, C₀ * (H : ℝ) / L ^ A := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine hbd H X hH hXH (Q_T T) ?_ a ha_bd
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
        have hjB : j < B := by
          rcases Finset.mem_union.mp hj with hjA | hjT
          · have hjlt : j < J.max' hJne := Finset.mem_range.mp (Finset.mem_sdiff.mp hjA).1
            have hjmB : J.max' hJne < B := Finset.mem_range.mp (hJsub (Finset.max'_mem J hJne))
            omega
          · exact Finset.mem_range.mp (hJsub (Finset.mem_powerset.mp hT hjT))
        exact hprPj_sub j hjB hpj
    _ = ((J.powerset.card : ℕ) : ℝ) * (C₀ * (H : ℝ) / L ^ A) := by simp
    _ = (2 : ℝ) ^ (3 * K) * C₀ * (H : ℝ) / L ^ A := by
        rw [Finset.card_powerset, hJcard, Nat.cast_pow, Nat.cast_ofNat]; ring

/-! ## Section 4A: Smooth Cutoffs, Active-Product Ramare Extraction & Single-Box Bound -/


private lemma sum_inv_sq_tail_le (K M : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc (K + 1) M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / (K : ℝ) := by
  have hle : ∑ n ∈ Finset.Icc (K + 1) M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' : K + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hpos0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hpos1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    have hdiff : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) =
        (1 : ℝ) / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
      have h0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := hpos0.ne'
      have h1 : (n : ℝ) ≠ 0 := hpos1.ne'
      field_simp [h0, h1]
      linarith
    rw [hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hpos0 hpos1) ?_
    rw [sq, hsub]
    nlinarith
  have hclosed : ∀ t, K ≤ t →
      ∑ n ∈ Finset.Icc (K + 1) t, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
        (1 : ℝ) / (K : ℝ) - (1 : ℝ) / (t : ℝ) := by
    intro t ht
    induction t with
    | zero => omega
    | succ u ihu =>
      by_cases hu : u < K
      · have heq : u + 1 = K := by omega
        rw [heq]
        have hemp : Finset.Icc (K + 1) K = ∅ := by ext x; simp
        rw [hemp, Finset.sum_empty, sub_self]
      · have hKu : K ≤ u := by omega
        have hIcc' : Finset.Icc (K + 1) (u + 1) = insert (u + 1) (Finset.Icc (K + 1) u) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc', Finset.sum_insert (by simp), ihu hKu]
        simp only [Nat.add_sub_cancel]; ring
  by_cases hM : K ≤ M
  · refine hle.trans ?_
    rw [hclosed M hM]
    have : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc (K + 1) M = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty]; positivity

private lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    exact le_trans hunion (add_le_add le_rfl ih)

private lemma exists_rpow_le_exp_rpow {α P : ℝ} (hα : 0 < α) (hP : 0 ≤ P) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, L ^ P ≤ Real.exp (L ^ α) := by
  let Q : ℝ := P / α + 1
  have hQ0 : 0 ≤ Q := by simp only [Q]; positivity
  let M : ℝ := ((Nat.ceil Q).factorial : ℝ) + 1
  have hMpos : 0 < M := by simp only [M]; positivity
  refine ⟨max 1 (M ^ (1 / α)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hLpos α
  have hLα_ge : M ≤ L ^ α := by
    have h1 : M ^ (1 / α) ≤ L := le_trans (le_max_right _ _) hL
    have h2 : (M ^ (1 / α)) ^ α ≤ L ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
    rwa [← Real.rpow_mul hMpos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (L ^ α) := Real.one_le_exp hLα_pos.le
  have hfac := rpow_le_const_mul_exp (x := L ^ α) (p := Q) hLα_pos.le hQ0
  have hmul : (L ^ α) ^ Q = L ^ P * L ^ α := by
    rw [← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
    congr 1
    simp only [Q]
    field_simp [hα.ne']
  have hstep : M * L ^ P ≤ M * Real.exp (L ^ α) := by
    calc
      M * L ^ P ≤ L ^ α * L ^ P := mul_le_mul_of_nonneg_right hLα_ge (Real.rpow_pos_of_pos hLpos P).le
      _ = (L ^ α) ^ Q := by rw [hmul, mul_comm]
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 := hfac
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + Real.exp (L ^ α) := by linarith
      _ = M * Real.exp (L ^ α) := by simp only [M]; ring
  exact le_of_mul_le_mul_left hstep hMpos

private lemma exists_smooth_psi :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ u, |u| ≤ 4 → ψ u = 1) ∧ (∀ u, 5 ≤ |u| → ψ u = 0) ∧
      (∀ u, ψ (-u) = ψ u) ∧ (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) := by
  let bψ : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩
  refine ⟨bψ, bψ.contDiff, ?_, ?_, fun u => bψ.neg u, fun u => ⟨bψ.nonneg, bψ.le_one⟩⟩
  · intro u hu
    exact bψ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hu)
  · intro u hu
    exact bψ.zero_of_le_dist (by simpa [Real.dist_eq] using hu)

private lemma exists_smooth_eta :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) ∧ (∀ u, 0 ≤ η u ∧ η u ≤ 1) ∧
      (∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x < (2 : ℝ) ^ (N + 1) →
        ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) = 1) := by
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun x => if x ≤ 0 then 0 else b₀ (Real.log x / Real.log 2 - 1)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; split_ifs
    · exact le_rfl
    · exact b₀.nonneg
  have hg_zero : ∀ x, x ≤ 1 ∨ 4 ≤ x → g x = 0 := by
    intro x hx
    simp only [g]
    by_cases hx0 : x ≤ 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte]
      have hxpos : 0 < x := lt_of_not_ge hx0
      apply b₀.zero_of_le_dist
      simp only [Real.dist_eq, sub_zero, b₀]
      rcases hx with hle1 | hge4
      · have hlog : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hle1
        have hdiv : Real.log x / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hlog2.le
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hlog : 2 * Real.log 2 ≤ Real.log x := by
          have h1 : Real.log (4 : ℝ) ≤ Real.log x := Real.log_le_log (by norm_num) hge4
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
            rw [this, Real.log_pow]; ring
          linarith
        have hdiv : 2 ≤ Real.log x / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
        rw [abs_of_nonneg (by linarith)]
        linarith
  have hg_one : ∀ x, 0 < x → 1 / 2 ≤ Real.log x / Real.log 2 → Real.log x / Real.log 2 ≤ 3 / 2 →
      g x = 1 := by
    intro x hx hlo hhi
    simp only [g, not_le.mpr hx, ↓reduceIte]
    apply b₀.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, b₀, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hg_contDiff : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < 1
    · have hev : g =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact hg_zero y (Or.inl hy.le)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxpos : 0 < x := by linarith
      have hev : g =ᶠ[nhds x] fun y => b₀ (Real.log y / Real.log 2 - 1) := by
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        simp only [g, not_le.mpr (Set.mem_Ioi.mp hy), ↓reduceIte]
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => b₀ (Real.log y / Real.log 2 - 1)) x := by
        have hinner : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Real.log y / Real.log 2 - 1) x :=
          ((Real.contDiffAt_log.mpr hxpos.ne').div_const (Real.log 2)).sub contDiffAt_const
        exact b₀.contDiff.contDiffAt.comp x hinner
      exact hcd.congr_of_eventuallyEq hev
  have hlog_zpow : ∀ {x : ℝ} (hx : 0 < x) (k : ℤ),
      Real.log (x / (2 : ℝ) ^ k) / Real.log 2 = Real.log x / Real.log 2 - (k : ℝ) := by
    intro x hx k
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    rw [Real.log_div hx.ne' h2k.ne', Real.log_zpow]
    have hne : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp [hne]
  have hg_supp_k : ∀ {x : ℝ} (hx : 0 < x) (k : ℤ), g (x / (2 : ℝ) ^ k) ≠ 0 →
      ⌊Real.log x / Real.log 2⌋ - 1 ≤ k ∧ k ≤ ⌊Real.log x / Real.log 2⌋ := by
    intro x hx k hne
    have h1 : ¬ (x / (2 : ℝ) ^ k ≤ 1 ∨ 4 ≤ x / (2 : ℝ) ^ k) := fun h => hne (hg_zero _ h)
    push Not at h1
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have hpos : 0 < x / (2 : ℝ) ^ k := div_pos hx h2k
    have hlo : 0 < Real.log (x / (2 : ℝ) ^ k) / Real.log 2 :=
      div_pos (Real.log_pos h1.1) hlog2
    have hhi : Real.log (x / (2 : ℝ) ^ k) / Real.log 2 < 2 := by
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; ring
      have hlt := Real.log_lt_log hpos h1.2
      rw [hlog4] at hlt
      exact (div_lt_iff₀ hlog2).mpr hlt
    rw [hlog_zpow hx k] at hlo hhi
    set t := Real.log x / Real.log 2
    have hm_le : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hm_gt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have hk1 : (⌊t⌋ - 2 : ℤ) < k := by
      have : ((⌊t⌋ - 2 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hk2 : k < ⌊t⌋ + 1 := by
      have : (k : ℝ) < ((⌊t⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  let S : ℝ → ℝ := fun x =>
    if x ≤ 0 then 1 else
      ∑ k ∈ Finset.Icc (⌊Real.log x / Real.log 2⌋ - 2) (⌊Real.log x / Real.log 2⌋ + 2),
        g (x / (2 : ℝ) ^ k)
  have hS_ge_one : ∀ x, 1 ≤ S x := by
    intro x
    simp only [S]
    by_cases hx0 : x ≤ 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte]
      have hx : 0 < x := lt_of_not_ge hx0
      set t := Real.log x / Real.log 2
      set m : ℤ := ⌊t⌋
      have hm_le : (m : ℝ) ≤ t := Int.floor_le t
      have hm_gt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
      by_cases hhalf : 1 / 2 ≤ t - (m : ℝ)
      · have hmem : m ∈ Finset.Icc (m - 2) (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgm : g (x / (2 : ℝ) ^ m) = 1 := by
          apply hg_one _ (div_pos hx (zpow_pos (by norm_num) m))
          · rw [hlog_zpow hx m]; linarith
          · rw [hlog_zpow hx m]; linarith
        calc (1 : ℝ) = g (x / (2 : ℝ) ^ m) := hgm.symm
          _ ≤ ∑ k ∈ Finset.Icc (m - 2) (m + 2), g (x / (2 : ℝ) ^ k) :=
              Finset.single_le_sum (fun k _ => hg_nonneg _) hmem
      · have hmem : m - 1 ∈ Finset.Icc (m - 2) (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgm : g (x / (2 : ℝ) ^ (m - 1)) = 1 := by
          apply hg_one _ (div_pos hx (zpow_pos (by norm_num) (m - 1)))
          · rw [hlog_zpow hx (m - 1)]; push_cast; linarith
          · rw [hlog_zpow hx (m - 1)]; push_cast; linarith
        calc (1 : ℝ) = g (x / (2 : ℝ) ^ (m - 1)) := hgm.symm
          _ ≤ ∑ k ∈ Finset.Icc (m - 2) (m + 2), g (x / (2 : ℝ) ^ k) :=
              Finset.single_le_sum (fun k _ => hg_nonneg _) hmem
  have hS_eq_of_superset : ∀ {x : ℝ} (hx : 0 < x) (T : Finset ℤ),
      Finset.Icc (⌊Real.log x / Real.log 2⌋ - 1) ⌊Real.log x / Real.log 2⌋ ⊆ T →
      S x = ∑ k ∈ T, g (x / (2 : ℝ) ^ k) := by
    intro x hx T hT
    simp only [S, not_le.mpr hx, ↓reduceIte]
    set m := ⌊Real.log x / Real.log 2⌋
    have h1 : ∑ k ∈ Finset.Icc (m - 2) (m + 2), g (x / (2 : ℝ) ^ k) =
        ∑ k ∈ Finset.Icc (m - 1) m, g (x / (2 : ℝ) ^ k) := by
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hk).1; omega, by have := (Finset.mem_Icc.mp hk).2; omega⟩) ?_
      intro k _ hk
      by_contra hne
      have hsup := hg_supp_k hx k hne
      exact hk (Finset.mem_Icc.mpr hsup)
    have h2 : ∑ k ∈ T, g (x / (2 : ℝ) ^ k) = ∑ k ∈ Finset.Icc (m - 1) m, g (x / (2 : ℝ) ^ k) := by
      symm
      refine Finset.sum_subset hT ?_
      intro k _ hk
      by_contra hne
      have hsup := hg_supp_k hx k hne
      exact hk (Finset.mem_Icc.mpr hsup)
    rw [h1, h2]
  have hS_shift : ∀ {x : ℝ} (hx : 0 < x) (j : ℕ), S (x / (2 : ℝ) ^ j) = S x := by
    intro x hx j
    have hxj : 0 < x / (2 : ℝ) ^ j := div_pos hx (by positivity)
    set m := ⌊Real.log x / Real.log 2⌋
    have hlog_eq : Real.log (x / (2 : ℝ) ^ j) / Real.log 2 = Real.log x / Real.log 2 - (j : ℤ) := by
      have := hlog_zpow hx (j : ℤ)
      simpa using this
    have hfl : ⌊Real.log (x / (2 : ℝ) ^ j) / Real.log 2⌋ = m - (j : ℤ) := by
      rw [hlog_eq, Int.floor_sub_intCast]
    rw [hS_eq_of_superset hxj (Finset.Icc (m - (j : ℤ) - 1) (m - (j : ℤ))) (by rw [hfl]),
      hS_eq_of_superset hx (Finset.Icc (m - 1) m) Finset.Subset.rfl]
    refine Finset.sum_bij (fun k _ => k + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk; refine ⟨k - (j : ℤ), Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩, by omega⟩
    · intro k _
      congr 1
      rw [div_div, ← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
  have hS_contDiffAt : ∀ {x₀ : ℝ}, 0 < x₀ → ContDiffAt ℝ (⊤ : ℕ∞) S x₀ := by
    intro x₀ hx₀
    set m₀ := ⌊Real.log x₀ / Real.log 2⌋
    have hmem : Set.Ioo (x₀ / 2) (2 * x₀) ∈ nhds x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hev : S =ᶠ[nhds x₀] fun y => ∑ k ∈ Finset.Icc (m₀ - 2) (m₀ + 1), g (y / (2 : ℝ) ^ k) := by
      filter_upwards [hmem] with y hy
      have hypos : 0 < y := by linarith [hy.1]
      apply hS_eq_of_superset hypos
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hlog_lo : Real.log x₀ / Real.log 2 - 1 < Real.log y / Real.log 2 := by
        have h1 := Real.log_lt_log (by linarith) hy.1
        rw [Real.log_div hx₀.ne' (by norm_num)] at h1
        have hdiv : (Real.log x₀ - Real.log 2) / Real.log 2 < Real.log y / Real.log 2 :=
          div_lt_div_of_pos_right h1 hlog2
        have : (Real.log x₀ - Real.log 2) / Real.log 2 = Real.log x₀ / Real.log 2 - 1 := by
          have hne : Real.log 2 ≠ 0 := hlog2.ne'
          field_simp [hne]
        linarith
      have hlog_hi : Real.log y / Real.log 2 < Real.log x₀ / Real.log 2 + 1 := by
        have h1 := Real.log_lt_log hypos hy.2
        rw [Real.log_mul (by norm_num) hx₀.ne'] at h1
        have hdiv : Real.log y / Real.log 2 < (Real.log 2 + Real.log x₀) / Real.log 2 :=
          div_lt_div_of_pos_right h1 hlog2
        have : (Real.log 2 + Real.log x₀) / Real.log 2 = Real.log x₀ / Real.log 2 + 1 := by
          have hne : Real.log 2 ≠ 0 := hlog2.ne'
          field_simp [hne]; ring
        linarith
      have hmy_lo : m₀ - 1 ≤ ⌊Real.log y / Real.log 2⌋ := by
        have h1 : ((m₀ - 1 : ℤ) : ℝ) < Real.log y / Real.log 2 := by
          have := Int.floor_le (Real.log x₀ / Real.log 2)
          push_cast; linarith
        exact Int.le_floor.mpr h1.le
      have hmy_hi : ⌊Real.log y / Real.log 2⌋ ≤ m₀ + 1 := by
        have h1 : (⌊Real.log y / Real.log 2⌋ : ℝ) < ((m₀ + 2 : ℤ) : ℝ) := by
          have := Int.floor_le (Real.log y / Real.log 2)
          have := Int.lt_floor_add_one (Real.log x₀ / Real.log 2)
          push_cast; linarith
        have h2 : ⌊Real.log y / Real.log 2⌋ < m₀ + 2 := by exact_mod_cast h1
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => ∑ k ∈ Finset.Icc (m₀ - 2) (m₀ + 1), g (y / (2 : ℝ) ^ k)) x₀ := by
      refine ContDiffAt.sum fun k _ => ?_
      exact hg_contDiff.contDiffAt.comp x₀ (contDiffAt_id.div_const ((2 : ℝ) ^ k))
    exact hcd.congr_of_eventuallyEq hev
  let η : ℝ → ℝ := fun x => if x ≤ 0 then 0 else g x / S x
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < 1
    · have hev : η =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp only [η]
        split_ifs
        · rfl
        · rw [hg_zero y (Or.inl hy.le), zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxpos : 0 < x := by linarith
      have hev : η =ᶠ[nhds x] fun y => g y / S y := by
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        simp only [η, not_le.mpr (Set.mem_Ioi.mp hy), ↓reduceIte]
      have hS_ne : S x ≠ 0 := by linarith [hS_ge_one x]
      exact (hg_contDiff.contDiffAt.div (hS_contDiffAt hxpos) hS_ne).congr_of_eventuallyEq hev
  · intro u hu
    simp only [η]
    split_ifs
    · rfl
    · rw [hg_zero u hu, zero_div]
  · intro u
    simp only [η]
    split_ifs with hu0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hupos : 0 < u := lt_of_not_ge hu0
      have hSpos : 0 < S u := by linarith [hS_ge_one u]
      refine ⟨div_nonneg (hg_nonneg u) hSpos.le, (div_le_one hSpos).mpr ?_⟩
      by_cases hgu : g u = 0
      · linarith [hS_ge_one u]
      · have hsup := hg_supp_k hupos 0 (by simpa using hgu)
        have h0mem : (0 : ℤ) ∈ Finset.Icc (⌊Real.log u / Real.log 2⌋ - 2) (⌊Real.log u / Real.log 2⌋ + 2) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hterm : g u = g (u / (2 : ℝ) ^ (0 : ℤ)) := by simp
        rw [hterm]
        simp only [S, hu0, ↓reduceIte]
        exact Finset.single_le_sum (fun k _ => hg_nonneg _) h0mem
  · intro x hx2 N hxlt
    have hxpos : 0 < x := by linarith
    have hSpos : 0 < S x := by linarith [hS_ge_one x]
    have hsum_eq : ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) =
        (∑ j ∈ Finset.range (N + 1), g (x / (2 : ℝ) ^ j)) / S x := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hxj : 0 < x / (2 : ℝ) ^ j := div_pos hxpos (by positivity)
      simp only [η, not_le.mpr hxj, ↓reduceIte, hS_shift hxpos j]
    rw [hsum_eq, div_eq_one_iff_eq hSpos.ne']
    have hm0 : 0 ≤ ⌊Real.log x / Real.log 2⌋ - 1 := by
      have h1 : 1 ≤ Real.log x / Real.log 2 := by
        rw [one_le_div hlog2]; exact Real.log_le_log (by norm_num) hx2
      have hfl : (1 : ℤ) ≤ ⌊Real.log x / Real.log 2⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      omega
    have hmN : ⌊Real.log x / Real.log 2⌋ ≤ (N : ℤ) := by
      have h1 : Real.log x / Real.log 2 < (N + 1 : ℕ) := by
        rw [div_lt_iff₀ hlog2]
        have hlt := Real.log_lt_log hxpos hxlt
        rwa [Real.log_pow] at hlt
      have h2 : (⌊Real.log x / Real.log 2⌋ : ℝ) < ((N + 1 : ℤ) : ℝ) := by
        have := Int.floor_le (Real.log x / Real.log 2)
        push_cast at h1 ⊢; linarith
      have h3 : ⌊Real.log x / Real.log 2⌋ < (N : ℤ) + 1 := by exact_mod_cast h2
      omega
    have hTsub : Finset.Icc (⌊Real.log x / Real.log 2⌋ - 1) ⌊Real.log x / Real.log 2⌋ ⊆
        (Finset.range (N + 1)).image (fun j : ℕ => (j : ℤ)) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      refine Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    rw [hS_eq_of_superset hxpos _ hTsub, Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
    refine Finset.sum_congr rfl fun j _ => by simp

private lemma extract_3spaced_subset {B k : ℕ} {J : Finset ℕ}
    (hJ : J ∈ (Finset.range B).powersetCard (3 * k)) :
    ∃ Jp ∈ (Finset.range B).powersetCard k,
      Jp ⊆ J ∧ (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) := by
  classical
  rcases Finset.mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
  let e : Fin (3 * k) ↪o ℕ := J.orderEmbOfFin hJcard
  let f : Fin k → ℕ := fun i => e ⟨3 * i.1, by omega⟩
  have hf_strict : StrictMono f := fun a b hab => by
    have hlt : (⟨3 * a.1, by omega⟩ : Fin (3 * k)) < ⟨3 * b.1, by omega⟩ := by
      change 3 * a.1 < 3 * b.1; exact Nat.mul_lt_mul_of_pos_left hab (by decide)
    exact e.strictMono hlt
  set Jp := Finset.univ.image f
  have hJp_sub_J : Jp ⊆ J := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact J.orderEmbOfFin_mem hJcard _
  have hJp_card : Jp.card = k := by
    rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_fin]
  have hspaced : ∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂ := by
    intro j₁ hj₁ j₂ hj₂ hlt
    rcases Finset.mem_image.mp hj₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨i₂, _, rfl⟩
    have hi : i₁ < i₂ := hf_strict.lt_iff_lt.mp hlt
    have hstep : 3 * i₁.1 + 3 ≤ 3 * i₂.1 := by omega
    have hmono : ∀ a b : Fin (3 * k), a.1 ≤ b.1 → e a + (b.1 - a.1) ≤ e b := by
      intro a b hab
      have hdiff : ∀ d (u : ℕ) (hu : u + d < 3 * k),
          e ⟨u, by omega⟩ + d ≤ e ⟨u + d, hu⟩ := by
        intro d
        induction d with
        | zero => intro u _; simp
        | succ d ih =>
          intro u hu
          have h1 := ih u (by omega)
          have h2 : e ⟨u + d, by omega⟩ < e ⟨u + d + 1, by omega⟩ :=
            e.strictMono (show (⟨u + d, by omega⟩ : Fin (3 * k)) < ⟨u + d + 1, by omega⟩ by
              change u + d < u + d + 1; omega)
          have hfin : (⟨u + d + 1, by omega⟩ : Fin (3 * k)) = ⟨u + (d + 1), hu⟩ :=
            Fin.ext (show u + d + 1 = u + (d + 1) by omega)
          rw [hfin] at h2
          omega
      have heq : a.1 + (b.1 - a.1) = b.1 := by omega
      have hres := hdiff (b.1 - a.1) a.1 (by omega)
      have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (3 * k)) = b := Fin.ext heq
      rw [hb_eq] at hres
      exact hres
    have hres := hmono ⟨3 * i₁.1, by omega⟩ ⟨3 * i₂.1, by omega⟩ (show 3 * i₁.1 ≤ 3 * i₂.1 by omega)
    dsimp only [f] at hres ⊢
    omega
  exact ⟨Jp, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hJp_sub_J hJsub, hJp_card⟩,
    hJp_sub_J, hspaced⟩

private lemma sum_tauK_sq_le (m N : ℕ) (hm : 1 ≤ m) :
    ∑ v ∈ Finset.Icc 1 N, (tauK m v : ℝ) ^ 2 ≤
      (N : ℝ) * (Real.log (max (N : ℝ) 1) + 1) ^ (m ^ 2 - 1) := by
  have hterm : ∀ v ∈ Finset.Icc 1 N, (tauK m v : ℝ) ^ 2 ≤ (tauK (m ^ 2) v : ℝ) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    exact_mod_cast tauK_pow_le m 2 v hv1
  calc ∑ v ∈ Finset.Icc 1 N, (tauK m v : ℝ) ^ 2
      ≤ ∑ v ∈ Finset.Icc 1 N, (tauK (m ^ 2) v : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (N : ℝ) * (Real.log (max (N : ℝ) 1) + 1) ^ (m ^ 2 - 1) :=
        sum_tauK_le (m ^ 2) N (one_le_pow₀ hm)

private lemma inInt_disjoint {H : ℕ} {ε : ℝ} (hH : 4 ≤ H)
    {j₁ j₂ p : ℕ} (hne : j₁ ≠ j₂)
    (h1 : Real.exp ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8))))
    (h2 : Real.exp ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8)))) :
    False := by
  have hLpos : 0 < Real.log (H : ℝ) := by linarith [one_lt_log_of_four_le hH]
  have hLeps : 0 < (Real.log (H : ℝ)) ^ (ε / 8) := Real.rpow_pos_of_pos hLpos _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) * (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ j₂ := by
      have : j₁ + 1 ≤ j₂ := hlt
      calc (2 : ℝ) * (2 : ℝ) ^ j₁ = (2 : ℝ) ^ (j₁ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ (by norm_num) this
    have hexp : Real.exp (2 * ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8))) ≤
        Real.exp ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hpow hLeps.le
      linarith
    linarith [h1.2, h2.1, hexp]
  · have hpow : (2 : ℝ) * (2 : ℝ) ^ j₂ ≤ (2 : ℝ) ^ j₁ := by
      have : j₂ + 1 ≤ j₁ := hgt
      calc (2 : ℝ) * (2 : ℝ) ^ j₂ = (2 : ℝ) ^ (j₂ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ j₁ := pow_le_pow_right₀ (by norm_num) this
    have hexp : Real.exp (2 * ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8))) ≤
        Real.exp ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hpow hLeps.le
      linarith
    linarith [h2.2, h1.1, hexp]

private lemma squarefree_prod_distinct_primes {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hprime : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) ∧
      (∏ i ∈ s, f i).primeFactors = s.image f ∧
      ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = s.card := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [ArithmeticFunction.cardFactors_one]
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) := hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s, hcf_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := prime_dvd_finset_prod hpa s f hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert, Finset.card_insert_of_notMem ha]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_, ?_⟩
    · rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
      ext x; simp
    · rw [ArithmeticFunction.cardFactors_mul hpa.ne_zero hprod_pos.ne',
        ArithmeticFunction.cardFactors_apply_prime hpa, hcf_s, add_comm]

private lemma activeProd_props {H K : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK : 1 ≤ K) {Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K)
    {a : ℕ} :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    (∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j) →
    Squarefree a ∧
      ArithmeticFunction.cardFactors a = K ∧
      (∀ k_div : ℕ, tauK k_div a = k_div ^ K) ∧
      (∀ p : ℕ, p.Prime → p ∣ a → ∃ j ∈ Jp, inInt j p) ∧
      Real.exp (L ^ (ε / 8)) < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := by
  classical
  intro L inInt ⟨f, hf, ha_eq⟩
  rcases Finset.mem_powersetCard.mp hJp with ⟨hJp_sub, hJp_card⟩
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hLeps : (0 : ℝ) < L ^ (ε / 8) := Real.rpow_pos_of_pos hLpos _
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    by_contra hne
    have h1 := hf j₁ hj₁
    have h2 := hf j₂ hj₂
    rw [hfeq] at h1
    exact inInt_disjoint hH hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
  obtain ⟨hsq, hpf, hcf⟩ := squarefree_prod_distinct_primes Jp f (fun j hj => (hf j hj).1) hinj
  rw [← ha_eq] at hsq hpf hcf
  have ha0 : a ≠ 0 := hsq.ne_zero
  refine ⟨hsq, by rw [hcf, hJp_card], ?_, ?_, ?_, ?_⟩
  · intro k_div
    have ha_img : a = ∏ p ∈ Jp.image f, p := by
      rw [Finset.prod_image hinj, ha_eq]
    rw [ha_img, tauK_prod_distinct_primes k_div (Jp.image f) (by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      exact (hf j hj).1), Finset.card_image_of_injOn hinj, hJp_card]
  · intro p hp hpa
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    rw [hpf] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
    exact ⟨j, hj, hf j hj⟩
  · have hne : Jp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j₀, hj₀⟩
    have hfj₀ : Real.exp (L ^ (ε / 8)) < (f j₀ : ℝ) := by
      have h1 := (hf j₀ hj₀).2.2.1
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ := one_le_pow₀ (by norm_num)
      have hexp : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j₀ * L ^ (ε / 8)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right h2j hLeps.le
        linarith
      linarith
    have hle_a : f j₀ ≤ a := by
      rw [ha_eq]
      exact Nat.le_of_dvd (Finset.prod_pos fun j hj => (hf j hj).1.pos)
        (Finset.dvd_prod_of_mem f hj₀)
    have hle_r : (f j₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle_a
    linarith
  · set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    have hprod_le : (a : ℝ) ≤ Real.exp ((∑ j ∈ Jp, 2 * (2 : ℝ) ^ j) * L ^ (ε / 8)) := by
      rw [ha_eq, Nat.cast_prod]
      calc
        ∏ j ∈ Jp, (f j : ℝ)
            ≤ ∏ j ∈ Jp, Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) :=
              prod_le_prod_nonneg (fun _ _ => by positivity) (fun j hj => (hf j hj).2.2.2)
        _ = Real.exp (∑ j ∈ Jp, 2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) := (Real.exp_sum _ _).symm
        _ = Real.exp ((∑ j ∈ Jp, 2 * (2 : ℝ) ^ j) * L ^ (ε / 8)) := by
              congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_le : ∑ j ∈ Jp, 2 * (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ B := by
      have hsub : ∑ j ∈ Jp, (2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range B, (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hJp_sub fun _ _ _ => by positivity
      have hgeom : ∑ j ∈ Finset.range B, (2 : ℝ) ^ j = (2 : ℝ) ^ B - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
      rw [← Finset.mul_sum]
      linarith
    have h2B : (2 : ℝ) ^ B ≤ L ^ (1 / 2 - ε / 4) := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h12 : 0 ≤ 1 / 2 - ε / 4 := by linarith
      have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL.le
      have hB : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := Nat.floor_le (by positivity)
      have hlog : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := (le_div_iff₀ hlog2).mp hB
      calc (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp ((1 / 2 - ε / 4) * Real.log L) := Real.exp_le_exp.mpr hlog
        _ = L ^ (1 / 2 - ε / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
    refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
    calc
      (∑ j ∈ Jp, 2 * (2 : ℝ) ^ j) * L ^ (ε / 8)
          ≤ (2 * (2 : ℝ) ^ B) * L ^ (ε / 8) := mul_le_mul_of_nonneg_right hsum_le hLeps.le
      _ ≤ (2 * L ^ (1 / 2 - ε / 4)) * L ^ (ε / 8) := by gcongr
      _ = 2 * (L ^ (1 / 2 - ε / 4) * L ^ (ε / 8)) := by ring
      _ = 2 * L ^ (1 / 2 - ε / 8) := by rw [← Real.rpow_add hLpos]; congr 2; ring

open Classical in
private lemma activeProd_div_card_eq_prod {H : ℕ} {ε : ℝ} (hH : 4 ≤ H)
    (T : Finset ℕ) {u : ℕ} (hu : 1 ≤ u) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isAct : Finset ℕ → ℕ → Prop := fun S a =>
      ∃ f : ℕ → ℕ, (∀ j ∈ S, inInt j (f j)) ∧ a = ∏ j ∈ S, f j
    (u.divisors.filter (isAct T)).card =
      ∏ j ∈ T, (u.primeFactors.filter (fun p => inInt j p)).card := by
  classical
  intro L inInt isAct
  induction T using Finset.induction with
  | empty =>
    have heq : u.divisors.filter (isAct ∅) = {1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors, isAct]
      constructor
      · rintro ⟨_, f, _, rfl⟩; simp
      · rintro rfl; exact ⟨⟨one_dvd u, by omega⟩, fun _ => 1, by simp, by simp⟩
    rw [heq, Finset.card_singleton, Finset.prod_empty]
  | @insert j₀ T hj₀ ih =>
    rw [Finset.prod_insert hj₀, ← ih, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
    · intro ⟨p, a'⟩ hpa'
      rcases Finset.mem_product.mp hpa' with ⟨hp, ha'⟩
      rcases Finset.mem_filter.mp hp with ⟨hpu, hpin⟩
      rcases Finset.mem_filter.mp ha' with ⟨ha'u, f, hf, rfl⟩
      have hnotdvd : ¬ p ∣ ∏ j ∈ T, f j := by
        intro hdvd
        obtain ⟨j, hj, hpj⟩ := prime_dvd_finset_prod hpin.1 T f hdvd
        have heq : p = f j := (Nat.prime_dvd_prime_iff_eq hpin.1 (hf j hj).1).mp hpj
        have hjne : j₀ ≠ j := fun h => hj₀ (h ▸ hj)
        exact inInt_disjoint hH hjne ⟨hpin.2.2.1, hpin.2.2.2⟩
          (heq ▸ ⟨(hf j hj).2.2.1, (hf j hj).2.2.2⟩)
      have hcop : Nat.Coprime p (∏ j ∈ T, f j) := hpin.1.coprime_iff_not_dvd.mpr hnotdvd
      have hmul_dvd : p * ∏ j ∈ T, f j ∣ u :=
        hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpu) (Nat.dvd_of_mem_divisors ha'u)
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmul_dvd, by omega⟩,
        Function.update f j₀ p, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · simpa using hpin
        · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hjT)
          simpa [Function.update_of_ne hne] using hf j hjT
      · rw [Finset.prod_insert hj₀, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        exact (Function.update_of_ne (fun h : j = j₀ => hj₀ (h ▸ hj)) p f).symm
    · intro ⟨p₁, a₁⟩ h1 ⟨p₂, a₂⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨hp1, ha1⟩
      rcases Finset.mem_product.mp h2 with ⟨hp2, ha2⟩
      dsimp only at hp1 ha1 hp2 ha2 heq
      rcases Finset.mem_filter.mp hp1 with ⟨_, hpin1⟩
      rcases Finset.mem_filter.mp hp2 with ⟨_, hpin2⟩
      rcases Finset.mem_filter.mp ha2 with ⟨_, f₂, hf₂, ha2_eq⟩
      have hp1_dvd : p₁ ∣ p₂ * a₂ := ⟨a₁, heq.symm⟩
      rcases hpin1.1.dvd_mul.mp hp1_dvd with hp12 | hp1a2
      · have hpeq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hpin1.1 hpin2.1).mp hp12
        subst hpeq
        have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left hpin1.1.pos heq
        subst haeq; rfl
      · exfalso
        rw [ha2_eq] at hp1a2
        obtain ⟨j, hj, hjd⟩ := prime_dvd_finset_prod hpin1.1 T f₂ hp1a2
        have hpeq : p₁ = f₂ j := (Nat.prime_dvd_prime_iff_eq hpin1.1 (hf₂ j hj).1).mp hjd
        have hjne : j₀ ≠ j := fun h => hj₀ (h ▸ hj)
        exact inInt_disjoint hH hjne ⟨hpin1.2.2.1, hpin1.2.2.2⟩
          (hpeq ▸ ⟨(hf₂ j hj).2.2.1, (hf₂ j hj).2.2.2⟩)
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hau, f, hf, rfl⟩
      have hdvd_u := Nat.dvd_of_mem_divisors hau
      rw [Finset.prod_insert hj₀] at hdvd_u ⊢
      have hpf0 : f j₀ ∈ u.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(hf j₀ (Finset.mem_insert_self j₀ T)).1,
          dvd_trans (dvd_mul_right _ _) hdvd_u, by omega⟩
      have ha'u : ∏ j ∈ T, f j ∈ u.divisors :=
        Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) hdvd_u, by omega⟩
      exact ⟨(f j₀, ∏ j ∈ T, f j),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpf0, hf j₀ (Finset.mem_insert_self j₀ T)⟩,
          Finset.mem_filter.mpr ⟨ha'u, f, fun j hj => hf j (Finset.mem_insert_of_mem hj), rfl⟩⟩, rfl⟩

open Classical in
private lemma active_prime_square_tail_gk {m_div H : ℕ} (hm : 1 ≤ m_div) (hH : 4 ≤ H)
    {P₀ : ℝ} (hP₀ : 2 ≤ P₀) :
    let L := Real.log (H : ℝ)
    ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ P₀ < (p : ℝ) ∧ p ^ 2 ∣ u),
      (tauK m_div u : ℝ) * ((H - u).divisors.card : ℝ) ≤
      (m_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (m_div ^ 2 + 2) / Real.sqrt (⌊P₀⌋₊ : ℝ) := by
  classical
  intro L
  set E := (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ P₀ < (p : ℝ) ∧ p ^ 2 ∣ u)
  set K := ⌊P₀⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by norm_num; linarith)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK1
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq E
    (fun u => (tauK m_div u : ℝ)) (fun u => ((H - u).divisors.card : ℝ))
  have hF1 : ∑ u ∈ E, (tauK m_div u : ℝ) ^ 2 ≤
      (m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) / (K : ℝ) := by
    have hcover : E ⊆ ((Finset.Icc (K + 1) H).filter Nat.Prime).biUnion
        (fun p => (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, p, hp, hpP₀, hp2⟩
      rcases Finset.mem_Ioo.mp huI with ⟨hu0, huH⟩
      have hpK : K + 1 ≤ p := by
        have := (Nat.floor_lt (by linarith : 0 ≤ P₀)).mpr hpP₀; omega
      have hpH : p ≤ H := le_trans (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) p)
        (Nat.le_of_dvd hu0 hp2)) huH.le
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpK, hpH⟩, hp⟩,
        Finset.mem_filter.mpr ⟨huI, hp2⟩⟩
    have hper_p : ∀ p ∈ (Finset.Icc (K + 1) H).filter Nat.Prime,
        ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u), (tauK m_div u : ℝ) ^ 2 ≤
          (m_div : ℝ) ^ 4 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2) := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2pos : 0 < p ^ 2 := pow_pos hpr.pos 2
      have hsub : ((Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)).image (· / p ^ 2) ⊆
          Finset.Icc 1 (H / p ^ 2) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨huI, hdvd⟩
        rcases Finset.mem_Ioo.mp huI with ⟨hu0, huH⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu0 hdvd) hp2pos,
          Nat.div_le_div_right huH.le⟩
      have hinj : Set.InjOn (· / p ^ 2) (((Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        calc a = p ^ 2 * (a / p ^ 2) := (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm
          _ = p ^ 2 * (b / p ^ 2) := by rw [hab]
          _ = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
      have hterm : ∀ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u),
          (tauK m_div u : ℝ) ^ 2 ≤ (m_div : ℝ) ^ 4 * (tauK m_div (u / p ^ 2) : ℝ) ^ 2 := by
        intro u hu
        have hdvd := (Finset.mem_filter.mp hu).2
        have hle_nat : tauK m_div u ≤ m_div ^ 2 * tauK m_div (u / p ^ 2) := by
          have hp2_le : tauK m_div (p ^ 2) ≤ m_div ^ 2 := by
            calc tauK m_div (p ^ 2) = tauK m_div (p * p) := by rw [sq]
              _ ≤ tauK m_div p * tauK m_div p := tauK_mul_le m_div p p
              _ = m_div ^ 2 := by rw [tauK_prime m_div p hpr, sq]
          calc tauK m_div u = tauK m_div (p ^ 2 * (u / p ^ 2)) := by rw [Nat.mul_div_cancel' hdvd]
            _ ≤ tauK m_div (p ^ 2) * tauK m_div (u / p ^ 2) := tauK_mul_le m_div _ _
            _ ≤ m_div ^ 2 * tauK m_div (u / p ^ 2) := Nat.mul_le_mul_right _ hp2_le
        have hle_r : (tauK m_div u : ℝ) ≤ (m_div : ℝ) ^ 2 * (tauK m_div (u / p ^ 2) : ℝ) := by
          exact_mod_cast hle_nat
        have hsq := pow_le_pow_left₀ (by positivity) hle_r 2
        calc (tauK m_div u : ℝ) ^ 2
            ≤ ((m_div : ℝ) ^ 2 * (tauK m_div (u / p ^ 2) : ℝ)) ^ 2 := hsq
          _ = (m_div : ℝ) ^ 4 * (tauK m_div (u / p ^ 2) : ℝ) ^ 2 := by ring
      have htau := sum_tauK_sq_le m_div (H / p ^ 2) hm
      have hlog_le : Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) ≤ L := by
        apply Real.log_le_log (by positivity)
        apply max_le
        · exact_mod_cast Nat.div_le_self H (p ^ 2)
        · exact_mod_cast (by omega : 1 ≤ H)
      have hpow_le : (Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) + 1) ^ (m_div ^ 2 - 1) ≤
          (L + 1) ^ (m_div ^ 2) := by
        have h1 : (Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) + 1) ^ (m_div ^ 2 - 1) ≤
            (L + 1) ^ (m_div ^ 2 - 1) :=
          pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right ((H / p ^ 2 : ℕ) : ℝ) 1); linarith)
            (by linarith) _
        have h2 : (L + 1) ^ (m_div ^ 2 - 1) ≤ (L + 1) ^ (m_div ^ 2) :=
          pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
        exact le_trans h1 h2
      have hdiv_le : ((H / p ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / ((p : ℝ) ^ 2) := by
        have := (Nat.cast_div_le (m := H) (n := p ^ 2) (α := ℝ))
        simpa [Nat.cast_pow] using this
      calc
        ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u), (tauK m_div u : ℝ) ^ 2
            ≤ ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u),
                (m_div : ℝ) ^ 4 * (tauK m_div (u / p ^ 2) : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ = (m_div : ℝ) ^ 4 * ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u),
              (tauK m_div (u / p ^ 2) : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (m_div : ℝ) ^ 4 * ∑ v ∈ ((Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)).image (· / p ^ 2),
              (tauK m_div v : ℝ) ^ 2 := by
              congr 1
              exact (Finset.sum_image (f := fun v : ℕ => (tauK m_div v : ℝ) ^ 2)
                (g := (· / p ^ 2)) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ (m_div : ℝ) ^ 4 * ∑ v ∈ Finset.Icc 1 (H / p ^ 2), (tauK m_div v : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
        _ ≤ (m_div : ℝ) ^ 4 * (((H / p ^ 2 : ℕ) : ℝ) *
              (Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) + 1) ^ (m_div ^ 2 - 1)) :=
              mul_le_mul_of_nonneg_left htau (by positivity)
        _ ≤ (m_div : ℝ) ^ 4 * (((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hdiv_le hpow_le
                (pow_nonneg (by have := Real.log_nonneg (le_max_right ((H / p ^ 2 : ℕ) : ℝ) 1); linarith) _)
                (by positivity)) (by positivity)
        _ = (m_div : ℝ) ^ 4 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2) := by ring
    calc
      ∑ u ∈ E, (tauK m_div u : ℝ) ^ 2
          ≤ ∑ u ∈ ((Finset.Icc (K + 1) H).filter Nat.Prime).biUnion
              (fun p => (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)), (tauK m_div u : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ p ∈ (Finset.Icc (K + 1) H).filter Nat.Prime,
            ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u), (tauK m_div u : ℝ) ^ 2 :=
            sum_biUnion_le_nonneg _ _ _ fun _ => by positivity
      _ ≤ ∑ p ∈ (Finset.Icc (K + 1) H).filter Nat.Prime,
            (m_div : ℝ) ^ 4 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2) :=
            Finset.sum_le_sum hper_p
      _ ≤ ∑ p ∈ Finset.Icc (K + 1) H,
            (m_div : ℝ) ^ 4 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) *
            ∑ p ∈ Finset.Icc (K + 1) H, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) * ((1 : ℝ) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le K H hK1) (by positivity)
      _ = (m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) / (K : ℝ) := by ring
  have hF2 : ∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ 4 := by
    have hsub : E.image (fun u => H - u) ⊆ Finset.Icc 1 H := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1 with ⟨hu0, huH⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun u => H - u) (E : Set ℕ) := by
      intro a ha b hb hab
      have haH := (Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1).2
      have hbH := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1).2
      dsimp only at hab; omega
    have htau2 : ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) ≤ (H : ℝ) * (L + 1) ^ 4 := by
      have h1 := sum_tauK_sq_le 2 H (by norm_num)
      rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at h1
      have h2 : ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) =
          ∑ v ∈ Finset.Icc 1 H, (tauK 2 v : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun v _ => by rw [tauK_two]
      rw [h2]
      calc ∑ v ∈ Finset.Icc 1 H, (tauK 2 v : ℝ) ^ 2
          ≤ (H : ℝ) * (L + 1) ^ (2 ^ 2 - 1) := h1
        _ ≤ (H : ℝ) * (L + 1) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
    calc
      ∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2
          = ∑ v ∈ E.image (fun u => H - u), ((v.divisors.card : ℝ) ^ 2) :=
            (Finset.sum_image (f := fun v : ℕ => (v.divisors.card : ℝ) ^ 2)
              (g := fun u => H - u) (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ (H : ℝ) * (L + 1) ^ 4 := htau2
  have hsq : (∑ u ∈ E, (tauK m_div u : ℝ) * ((H - u).divisors.card : ℝ)) ^ 2 ≤
      ((m_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (m_div ^ 2 + 2) / Real.sqrt (K : ℝ)) ^ 2 := by
    have hprod : (∑ u ∈ E, (tauK m_div u : ℝ) ^ 2) * (∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2) ≤
        ((m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) / (K : ℝ)) * ((H : ℝ) * (L + 1) ^ 4) :=
      mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hpow_le : (L + 1) ^ (m_div ^ 2 + 4) ≤ (L + 1) ^ (2 * m_div ^ 2 + 4) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hrhs : ((m_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (m_div ^ 2 + 2) / Real.sqrt (K : ℝ)) ^ 2 =
        (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * (L + 1) ^ (2 * m_div ^ 2 + 4) / (K : ℝ) := by
      rw [div_pow, Real.sq_sqrt hKpos.le]
      have hring : ((m_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (m_div ^ 2 + 2)) ^ 2 =
          (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * ((L + 1) ^ (m_div ^ 2 + 2)) ^ 2 := by ring
      rw [hring, ← pow_mul, show (m_div ^ 2 + 2) * 2 = 2 * m_div ^ 2 + 4 by ring]
    have hmid : ((m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) / (K : ℝ)) *
          ((H : ℝ) * (L + 1) ^ 4) =
        (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * (L + 1) ^ (m_div ^ 2 + 4) / (K : ℝ) := by
      rw [pow_add]; ring
    rw [hrhs]
    calc (∑ u ∈ E, (tauK m_div u : ℝ) * ((H - u).divisors.card : ℝ)) ^ 2
        ≤ (∑ u ∈ E, (tauK m_div u : ℝ) ^ 2) * (∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2) := hCS
      _ ≤ (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * (L + 1) ^ (m_div ^ 2 + 4) / (K : ℝ) := hprod.trans_eq hmid
      _ ≤ (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * (L + 1) ^ (2 * m_div ^ 2 + 4) / (K : ℝ) := by
            gcongr
  exact le_of_sq_le_sq hsq (by positivity)


open Classical in
private lemma ramare_active_core {H K : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hK : 1 ≤ K) {J Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K)
    {a q : ℕ} (hq : 1 ≤ q) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let pat_q := fun m : ℕ =>
      let S := (Finset.range B).filter (fun j => hitBlock ε H j m ∨ j ∈ Jp)
      S.filter (fun j => (S.filter (· < j)).card < J.card) = J
    let isActiveProd := fun x : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ x = ∏ j ∈ Jp, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    isActiveProd a → noActiveSq (a * q) →
      Nat.Coprime a q ∧
      ((a * q).divisors.filter isActiveProd).card =
        ∏ j ∈ Jp, ((q.primeFactors.filter (fun p => inInt j p)).card + 1) ∧
      (patBlock ε H J (a * q) ↔ pat_q q) ∧
      (ArithmeticFunction.moebius (a * q) : ℝ) = (-1 : ℝ) ^ K * (ArithmeticFunction.moebius q : ℝ) := by
  classical
  intro L B inInt pat_q isActiveProd noActiveSq ha hnosq
  obtain ⟨f, hf, ha_eq⟩ := ha
  obtain ⟨hsq_a, hcf_a, _, hpa, _, _⟩ := activeProd_props hH hε0 hε1 hK hJp ⟨f, hf, ha_eq⟩
  have ha0 : a ≠ 0 := hsq_a.ne_zero
  have haq_pos : 1 ≤ a * q := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (by omega)
  have hLpos : 0 < L := by linarith [one_lt_log_of_four_le hH]
  have hLeps : 0 < L ^ (ε / 8) := Real.rpow_pos_of_pos hLpos _
  have hcop : Nat.Coprime a q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd a q).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpa' : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpq' : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    obtain ⟨j, hj, hpin⟩ := hpa p hp hpa'
    have hpgt : Real.exp (L ^ (ε / 8)) < (p : ℝ) := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hexp : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) :=
        Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right h2j hLeps.le; linarith)
      linarith [hpin.2.2.1]
    have hp2 : p ^ 2 ∣ a * q := by rw [sq]; exact mul_dvd_mul hpa' hpq'
    exact hnosq p hp hpgt hp2
  have hcard_eq : ((a * q).divisors.filter isActiveProd).card =
      ∏ j ∈ Jp, ((q.primeFactors.filter (fun p => inInt j p)).card + 1) := by
    rw [activeProd_div_card_eq_prod (ε := ε) hH Jp haq_pos]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hpf : (a * q).primeFactors = a.primeFactors ∪ q.primeFactors :=
      Nat.primeFactors_mul ha0 (by omega)
    have hdisj : Disjoint (a.primeFactors.filter (fun p => inInt j p))
        (q.primeFactors.filter (fun p => inInt j p)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hcop.disjoint_primeFactors
    have haf_eq : a.primeFactors.filter (fun p => inInt j p) = {f j} := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · intro ⟨⟨hp, hpda, _⟩, hpin⟩
        obtain ⟨j', hj', hpin'⟩ := hpa p hp hpda
        have hjj' : j = j' := by
          by_contra hne
          exact inInt_disjoint hH hne ⟨hpin.2.2.1, hpin.2.2.2⟩ ⟨hpin'.2.2.1, hpin'.2.2.2⟩
        subst hjj'
        rw [ha_eq] at hpda
        obtain ⟨j₂, hj₂, hpj₂⟩ := prime_dvd_finset_prod hp Jp f hpda
        have hpeq : p = f j₂ := (Nat.prime_dvd_prime_iff_eq hp (hf j₂ hj₂).1).mp hpj₂
        have hjj₂ : j = j₂ := by
          by_contra hne
          exact inInt_disjoint hH hne ⟨hpin.2.2.1, hpin.2.2.2⟩
            (hpeq ▸ ⟨(hf j₂ hj₂).2.2.1, (hf j₂ hj₂).2.2.2⟩)
        subst hjj₂; exact hpeq
      · rintro rfl
        refine ⟨⟨(hf j hj).1, ?_, ha0⟩, hf j hj⟩
        rw [ha_eq]; exact Finset.dvd_prod_of_mem f hj
    rw [hpf, Finset.filter_union, Finset.card_union_of_disjoint hdisj, haf_eq, Finset.card_singleton, add_comm]
  have hpat_iff : patBlock ε H J (a * q) ↔ pat_q q := by
    have hSeq : (Finset.range B).filter (fun j => hitBlock ε H j (a * q)) =
        (Finset.range B).filter (fun j => hitBlock ε H j q ∨ j ∈ Jp) := by
      ext j
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨p, hpr, hpH, hlo, hhi, hpaq⟩
        rcases hpr.dvd_mul.mp hpaq with hpda | hpdq
        · right
          obtain ⟨j', hj', hpin'⟩ := hpa p hpr hpda
          have hjj' : j = j' := by
            by_contra hne
            exact inInt_disjoint hH hne ⟨hlo, hhi⟩ ⟨hpin'.2.2.1, hpin'.2.2.2⟩
          exact hjj' ▸ hj'
        · left; exact ⟨p, hpr, hpH, hlo, hhi, hpdq⟩
      · rintro (⟨p, hpr, hpH, hlo, hhi, hpdq⟩ | hjJp)
        · exact ⟨p, hpr, hpH, hlo, hhi, dvd_mul_of_dvd_right hpdq a⟩
        · have hfj := hf j hjJp
          exact ⟨f j, hfj.1, hfj.2.1, hfj.2.2.1, hfj.2.2.2,
            dvd_mul_of_dvd_left (ha_eq ▸ Finset.dvd_prod_of_mem f hjJp) q⟩
    unfold patBlock
    simp only [pat_q, B, L]
    rw [hSeq]
  have hmu_eq : (ArithmeticFunction.moebius (a * q) : ℝ) =
      (-1 : ℝ) ^ K * (ArithmeticFunction.moebius q : ℝ) := by
    have h1 : ArithmeticFunction.moebius (a * q) =
        ArithmeticFunction.moebius a * ArithmeticFunction.moebius q :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    have h2 : ArithmeticFunction.moebius a = (-1 : ℤ) ^ K := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_a, hcf_a]
    rw [h1, h2]; push_cast; rfl
  exact ⟨hcop, hcard_eq, hpat_iff, hmu_eq⟩

open Classical in
private lemma ramare_drop_noActiveSq_err_gk {k_div H M₁ M₂ N₁ N₂ Y : ℕ} {ε C_β F_max : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hM2N2 : M₂ * N₂ < H) (hFmax : 0 ≤ F_max)
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    {I_M I_N A_Y : Finset ℕ}
    (hIM_sub : I_M ⊆ Finset.Ioc M₁ M₂) (hIN_sub : I_N ⊆ Finset.Ioc N₁ N₂)
    {η : ℝ → ℝ} (hη_range : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    {b f_q : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (hf_q : ∀ q, |f_q q| ≤ F_max * (tauK k_div q : ℝ)) :
    let L := Real.log (H : ℝ)
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    |(∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) -
     (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0)| ≤
      L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
        Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
  classical
  intro L noActiveSq
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hsub_eq :
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) -
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) =
      ∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ ¬ noActiveSq (H - m * n) then
          -(f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n))
        else 0 := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun a _ => by
        by_cases h1 : a ∣ H - m * n <;> by_cases h2 : noActiveSq (H - m * n) <;> simp [h1, h2]
  rw [hsub_eq]
  set E := (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ Real.exp (L ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ∣ u)
  have hstep1 :
      |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ ¬ noActiveSq (H - m * n) then
          -(f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n))
        else 0| ≤
      L ^ C_β * F_max * ∑ m ∈ I_M, ∑ n ∈ I_N,
        if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0 := by
    calc
      |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, _|
          ≤ ∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, |_| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
                Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ m ∈ I_M, ∑ n ∈ I_N,
            (L ^ C_β * F_max) *
              (if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0) := by
            refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
            have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul
              (Finset.mem_Ioc.mp (hIM_sub hm)).2 (Finset.mem_Ioc.mp (hIN_sub hn)).2) hM2N2
            have hu1 : 1 ≤ H - m * n := by omega
            by_cases hnsq : noActiveSq (H - m * n)
            · simp [hnsq]
            · simp only [hnsq, not_false_eq_true, and_true, ↓reduceIte]
              have hsubD : A_Y.filter (fun a => a ∣ H - m * n) ⊆ (H - m * n).divisors := fun a ha =>
                Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2, by omega⟩
              have heq_f :
                  ∑ a ∈ A_Y, |if a ∣ H - m * n then
                      -(f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n))
                      else 0| =
                    ∑ a ∈ A_Y.filter (fun a => a ∣ H - m * n),
                      |f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)| := by
                conv_rhs => rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
              rw [heq_f]
              have htau_prod : ((H - m * n).divisors.card : ℝ) * (tauK k_div (H - m * n) : ℝ) ≤
                  (tauK (2 * k_div) (H - m * n) : ℝ) := by
                rw [← tauK_two]
                exact_mod_cast tauK_mul_tauK_le 2 k_div (H - m * n)
              calc
                ∑ a ∈ A_Y.filter (fun a => a ∣ H - m * n),
                    |f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)|
                    ≤ ∑ _a ∈ A_Y.filter (fun a => a ∣ H - m * n),
                        (L ^ C_β * F_max * (tauK k_div (H - m * n) : ℝ)) := by
                      refine Finset.sum_le_sum fun a ha => ?_
                      have hadvd : a ∣ H - m * n := (Finset.mem_filter.mp ha).2
                      have htau_div : (tauK k_div ((H - m * n) / a) : ℝ) ≤ (tauK k_div (H - m * n) : ℝ) := by
                        exact_mod_cast tauK_le_of_dvd hkd (Nat.div_dvd_of_dvd hadvd) hu1
                      rw [abs_mul, abs_mul, abs_mul]
                      have h1 : |f_q ((H - m * n) / a)| ≤ F_max * (tauK k_div (H - m * n) : ℝ) :=
                        (hf_q _).trans (mul_le_mul_of_nonneg_left htau_div hFmax)
                      have h2 : |η ((a : ℝ) / (Y : ℝ))| ≤ 1 := by
                        rw [abs_of_nonneg (hη_range _).1]; exact (hη_range _).2
                      have h3 := abs_moebius_real_le_one m
                      have h23 : |η ((a : ℝ) / (Y : ℝ))| * |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 :=
                        (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
                      have h23b : |η ((a : ℝ) / (Y : ℝ))| * |(ArithmeticFunction.moebius m : ℝ)| * |b n| ≤
                          L ^ C_β :=
                        le_trans (mul_le_of_le_one_left (abs_nonneg _) h23) (hb n)
                      calc |f_q ((H - m * n) / a)| *
                            (|η ((a : ℝ) / (Y : ℝ))| * |(ArithmeticFunction.moebius m : ℝ)| * |b n|)
                          ≤ (F_max * (tauK k_div (H - m * n) : ℝ)) * L ^ C_β :=
                            mul_le_mul h1 h23b (by positivity) (by positivity)
                        _ = L ^ C_β * F_max * (tauK k_div (H - m * n) : ℝ) := by ring
                _ = ((A_Y.filter (fun a => a ∣ H - m * n)).card : ℝ) *
                      (L ^ C_β * F_max * (tauK k_div (H - m * n) : ℝ)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((H - m * n).divisors.card : ℝ) *
                      (L ^ C_β * F_max * (tauK k_div (H - m * n) : ℝ)) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubD) (by positivity)
                _ = (L ^ C_β * F_max) * (((H - m * n).divisors.card : ℝ) * (tauK k_div (H - m * n) : ℝ)) := by
                      ring
                _ ≤ (L ^ C_β * F_max) * (tauK (2 * k_div) (H - m * n) : ℝ) :=
                      mul_le_mul_of_nonneg_left htau_prod (by positivity)
      _ = L ^ C_β * F_max * ∑ m ∈ I_M, ∑ n ∈ I_N,
            if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  have hstep2 :
      ∑ m ∈ I_M, ∑ n ∈ I_N,
        (if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0) ≤
      ∑ u ∈ E, (tauK (2 * k_div) u : ℝ) * ((H - u).divisors.card : ℝ) := by
    set P_bad := (I_M ×ˢ I_N).filter (fun p => ¬ noActiveSq (H - p.1 * p.2))
    have hPeq : ∑ m ∈ I_M, ∑ n ∈ I_N,
          (if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0) =
        ∑ p ∈ P_bad, (tauK (2 * k_div) (H - p.1 * p.2) : ℝ) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    rw [hPeq]
    have hmaps : ∀ p ∈ P_bad, H - p.1 * p.2 ∈ E := by
      intro ⟨m, n⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hnsq⟩
      dsimp only at hprod hnsq ⊢
      rcases Finset.mem_product.mp hprod with ⟨hm, hn⟩
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp (hIM_sub hm)).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp (hIN_sub hn)).1; omega
      have hmn_pos : 0 < m * n := Nat.mul_pos hm1 hn1
      have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul
        (Finset.mem_Ioc.mp (hIM_sub hm)).2 (Finset.mem_Ioc.mp (hIN_sub hn)).2) hM2N2
      simp only [noActiveSq] at hnsq
      push Not at hnsq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hnsq⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun u hu => ?_
    have hfib : ∑ p ∈ P_bad.filter (fun p => H - p.1 * p.2 = u), (tauK (2 * k_div) (H - p.1 * p.2) : ℝ) =
        ((P_bad.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) * (tauK (2 * k_div) u : ℝ) := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have huH : u < H := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2
    have hcard : (P_bad.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      have hsub : (P_bad.filter (fun p => H - p.1 * p.2 = u)).image Prod.fst ⊆ (H - u).divisors := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨⟨m', n'⟩, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hpP, hueq⟩
        dsimp only at hpP hueq
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hpP).1 with ⟨hm', hn'⟩
        have hmn_lt : m' * n' < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm')).2 (Finset.mem_Ioc.mp (hIN_sub hn')).2) hM2N2
        have hmneq : m' * n' = H - u := by omega
        exact Nat.mem_divisors.mpr ⟨⟨n', hmneq.symm⟩, by omega⟩
      have hinj : Set.InjOn Prod.fst ((P_bad.filter (fun p => H - p.1 * p.2 = u)) : Set (ℕ × ℕ)) := by
        intro ⟨m₁, n₁⟩ h1 ⟨m₂, n₂⟩ h2 heq
        dsimp only at heq
        subst heq
        rcases Finset.mem_filter.mp h1 with ⟨hp1, hu1⟩
        rcases Finset.mem_filter.mp h2 with ⟨hp2, hu2⟩
        dsimp only at hp1 hu1 hp2 hu2
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp1).1 with ⟨hm1, hn1⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp2).1 with ⟨hm2, hn2⟩
        have hm1_pos : 0 < m₁ := by have := (Finset.mem_Ioc.mp (hIM_sub hm1)).1; omega
        have hmn1_lt : m₁ * n₁ < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm1)).2 (Finset.mem_Ioc.mp (hIN_sub hn1)).2) hM2N2
        have hmn2_lt : m₁ * n₂ < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm2)).2 (Finset.mem_Ioc.mp (hIN_sub hn2)).2) hM2N2
        have hmul_eq : m₁ * n₁ = m₁ * n₂ := by omega
        have hn_eq : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hm1_pos hmul_eq
        subst hn_eq; rfl
      calc (P_bad.filter (fun p => H - p.1 * p.2 = u)).card
          = ((P_bad.filter (fun p => H - p.1 * p.2 = u)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (H - u).divisors.card := Finset.card_le_card hsub
    exact_mod_cast hcard
  have htail := active_prime_square_tail_gk (m_div := 2 * k_div) (by omega) hH hexp_ge2
  calc
    |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, _|
        ≤ L ^ C_β * F_max * ∑ u ∈ E, (tauK (2 * k_div) u : ℝ) * ((H - u).divisors.card : ℝ) :=
          le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ ≤ L ^ C_β * F_max * (((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
    _ = L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by ring

open Classical in
private lemma ramare_cauchy_schwarz_step_gk {k_div H M N₀ M₁ M₂ N₁ N₂ Y : ℕ} {A_Q C_Y F_max : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hY1 : 1 ≤ Y) (hCY : 0 ≤ C_Y) (hFmax : 0 ≤ F_max)
    (hMN : M * N₀ ≤ M₂ * N₂) (hM2N2 : M₂ * N₂ < H)
    {I_M I_N A_Y : Finset ℕ}
    (hIM_sub : I_M ⊆ Finset.Ioc M₁ M₂) (hIN_sub : I_N ⊆ Finset.Ioc N₁ N₂)
    (hAY_sub : A_Y ⊆ Finset.Icc Y (4 * Y))
    {η : ℝ → ℝ} {b f_q : ℕ → ℝ} (hf_q : ∀ q, |f_q q| ≤ F_max * (tauK k_div q : ℝ))
    (hSY : ∑ q ∈ Finset.Icc 1 H,
      ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
        ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
      C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / (Real.log (H : ℝ)) ^ A_Q) :
    |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
      if a ∣ (H - m * n) then
        f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
      else 0| ≤
      F_max * Real.sqrt C_Y * (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k_div ^ 2) /
        (Real.log (H : ℝ)) ^ (A_Q / 2) := by
  classical
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  let innerR : ℕ → ℝ := fun q =>
    ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
      η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n
  have hTclean_eq :
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) =
      ∑ q ∈ Finset.Icc 1 (H / Y), f_q q * innerR q := by
    set Tri := ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => p.1.1 ∣ H - p.1.2 * p.2)
    have hL :
        (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
          if a ∣ (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0) =
        ∑ p ∈ Tri, f_q ((H - p.1.2 * p.2) / p.1.1) *
          (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) := by
      trans ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N,
          if a ∣ (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0
      · calc
          ∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, _
              = ∑ m ∈ I_M, ∑ a ∈ A_Y, ∑ n ∈ I_N, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N, _ := Finset.sum_comm
      · simp only [Tri, Finset.sum_filter, Finset.sum_product]
    have hR : ∑ q ∈ Finset.Icc 1 (H / Y), f_q q * innerR q =
        ∑ p ∈ Tri, f_q ((H - p.1.2 * p.2) / p.1.1) *
          (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) := by
      have hmaps : ∀ p ∈ Tri, (H - p.1.2 * p.2) / p.1.1 ∈ Finset.Icc 1 (H / Y) := by
        intro ⟨⟨a, m⟩, n⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hadvd⟩
        dsimp only at hprod hadvd ⊢
        rcases Finset.mem_product.mp hprod with ⟨ham, hn⟩
        rcases Finset.mem_product.mp ham with ⟨ha, hm⟩
        have haY : Y ≤ a := (Finset.mem_Icc.mp (hAY_sub ha)).1
        have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm)).2 (Finset.mem_Ioc.mp (hIN_sub hn)).2) hM2N2
        have hq1 : 1 ≤ (H - m * n) / a := Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) (by omega)
        have hqHY : (H - m * n) / a ≤ H / Y := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc ((H - m * n) / a) * Y ≤ ((H - m * n) / a) * a := Nat.mul_le_mul_left _ haY
            _ = H - m * n := Nat.div_mul_cancel hadvd
            _ ≤ H := Nat.sub_le H (m * n)
        exact Finset.mem_Icc.mpr ⟨hq1, hqHY⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [innerR, Finset.mul_sum]
      have hfib_eq : Tri.filter (fun p => (H - p.1.2 * p.2) / p.1.1 = q) =
          ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => H - p.1.2 * p.2 = p.1.1 * q) := by
        ext ⟨⟨a, m⟩, n⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨⟨ha, hm⟩, hn⟩, hadvd⟩, hqeq⟩
          refine ⟨⟨⟨ha, hm⟩, hn⟩, ?_⟩
          rw [← hqeq, Nat.mul_div_cancel' hadvd]
        · rintro ⟨⟨⟨ha, hm⟩, hn⟩, heq⟩
          have hapos : 0 < a := by have := (Finset.mem_Icc.mp (hAY_sub ha)).1; omega
          refine ⟨⟨⟨⟨ha, hm⟩, hn⟩, ⟨q, heq⟩⟩, ?_⟩
          rw [heq, Nat.mul_div_cancel_left q hapos]
      rw [hfib_eq]
      have hcongr : ∑ p ∈ ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => H - p.1.2 * p.2 = p.1.1 * q),
            f_q ((H - p.1.2 * p.2) / p.1.1) *
              (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) =
          ∑ p ∈ ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => H - p.1.2 * p.2 = p.1.1 * q),
            f_q q * (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) := by
        refine Finset.sum_congr rfl fun ⟨⟨a, m⟩, n⟩ hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hprod, heq⟩
        dsimp only at hprod heq ⊢
        have ha := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).1
        dsimp only at ha
        have hapos : 0 < a := by have := (Finset.mem_Icc.mp (hAY_sub ha)).1; omega
        rw [heq, Nat.mul_div_cancel_left q hapos]
      rw [hcongr, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
    rw [hL, hR]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (H / Y)) f_q innerR
  have hF1 : ∑ q ∈ Finset.Icc 1 (H / Y), (f_q q) ^ 2 ≤
      F_max ^ 2 * ((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2) := by
    have hlog_le : Real.log (max ((H / Y : ℕ) : ℝ) 1) ≤ L := by
      apply Real.log_le_log (by positivity)
      apply max_le
      · exact_mod_cast Nat.div_le_self H Y
      · exact_mod_cast (by omega : 1 ≤ H)
    have hpow_le : (Real.log (max ((H / Y : ℕ) : ℝ) 1) + 1) ^ (k_div ^ 2 - 1) ≤ (L + 1) ^ (k_div ^ 2) := by
      have h1 : (Real.log (max ((H / Y : ℕ) : ℝ) 1) + 1) ^ (k_div ^ 2 - 1) ≤ (L + 1) ^ (k_div ^ 2 - 1) :=
        pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right ((H / Y : ℕ) : ℝ) 1); linarith)
          (by linarith) _
      exact le_trans h1 (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
    calc
      ∑ q ∈ Finset.Icc 1 (H / Y), (f_q q) ^ 2
          ≤ ∑ q ∈ Finset.Icc 1 (H / Y), F_max ^ 2 * (tauK k_div q : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [← sq_abs]
            have hsqq := pow_le_pow_left₀ (abs_nonneg _) (hf_q q) 2
            simpa [mul_pow] using hsqq
      _ = F_max ^ 2 * ∑ q ∈ Finset.Icc 1 (H / Y), (tauK k_div q : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ F_max ^ 2 * (((H / Y : ℕ) : ℝ) *
            (Real.log (max ((H / Y : ℕ) : ℝ) 1) + 1) ^ (k_div ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left (sum_tauK_sq_le k_div (H / Y) hkd) (by positivity)
      _ ≤ F_max ^ 2 * (((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul Nat.cast_div_le hpow_le
              (pow_nonneg (by have := Real.log_nonneg (le_max_right ((H / Y : ℕ) : ℝ) 1); linarith) _)
              (by positivity)) (by positivity)
      _ = F_max ^ 2 * ((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2) := by ring
  have hF2 : ∑ q ∈ Finset.Icc 1 (H / Y), (innerR q) ^ 2 ≤
      C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hsub : Finset.Icc 1 (H / Y) ⊆ Finset.Icc 1 H := fun q hq =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 (Nat.div_le_self H Y)⟩
    have hnorm : ∀ q, (innerR q) ^ 2 =
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 := by
      intro q
      have hcast : ((innerR q : ℝ) : ℂ) =
          ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
            ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ) := by
        simp only [innerR, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      ∑ q ∈ Finset.Icc 1 (H / Y), (innerR q) ^ 2
          = ∑ q ∈ Finset.Icc 1 (H / Y),
              ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
                ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 :=
            Finset.sum_congr rfl fun q _ => hnorm q
      _ ≤ ∑ q ∈ Finset.Icc 1 H,
            ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
              ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := hSY
  have hMN_le_H : (M : ℝ) * (N₀ : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_trans hMN hM2N2.le
  have hsq : |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
      if a ∣ (H - m * n) then
        f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
      else 0| ^ 2 ≤ (F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) ^ 2 := by
    rw [sq_abs, hTclean_eq]
    have hprod : (∑ q ∈ Finset.Icc 1 (H / Y), (f_q q) ^ 2) *
          (∑ q ∈ Finset.Icc 1 (H / Y), (innerR q) ^ 2) ≤
        (F_max ^ 2 * ((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2)) *
          (C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) :=
      mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hY_cancel : (F_max ^ 2 * ((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2)) *
          (C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) =
        F_max ^ 2 * C_Y * (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2) / L ^ A_Q := by
      have hYne : (Y : ℝ) ≠ 0 := hYpos.ne'
      field_simp [hYne]
    have hLpow_sq : (L + 1) ^ (k_div ^ 2) ≤ ((L + 1) ^ (k_div ^ 2)) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (L + 1) ^ (k_div ^ 2) := one_le_pow₀ (by linarith)
      nlinarith
    have hle_H2 : F_max ^ 2 * C_Y * (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2) / L ^ A_Q ≤
        F_max ^ 2 * C_Y * (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2 / L ^ A_Q := by
      have h1 : (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) ≤ (H : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hMN_le_H (by positivity)
      have h2 : (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2) ≤
          (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2 :=
        mul_le_mul h1 hLpow_sq (by positivity) (by positivity)
      have h3 : F_max ^ 2 * C_Y * ((H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2)) ≤
          F_max ^ 2 * C_Y * ((H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : F_max ^ 2 * C_Y * (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2) ≤
          F_max ^ 2 * C_Y * (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2 := by linarith
      exact div_le_div_of_nonneg_right h4 (Real.rpow_pos_of_pos hLpos _).le
    have hrhs : (F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) ^ 2 =
        F_max ^ 2 * C_Y * (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2 / L ^ A_Q := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCY,
        ← Real.rpow_natCast (L ^ (A_Q / 2)), ← Real.rpow_mul hLpos.le]
      congr 2; ring
    linarith [hCS, hprod, hY_cancel, hle_H2, hrhs]
  exact le_of_sq_le_sq hsq (by positivity)


open Classical in
private lemma ramare_box_bound_gen {k_div H K M N₀ M₁ M₂ N₁ N₂ : ℕ} {ε C_β A_Q C_Y : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K) (hCY : 0 ≤ C_Y)
    (hMN : M * N₀ ≤ M₂ * N₂) (hM2N2 : M₂ * N₂ < H)
    {J Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K)
    {η : ℝ → ℝ}
    (hη_supp : ∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0)
    (hη_range : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hη_part : ∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x < (2 : ℝ) ^ (N + 1) →
      ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) = 1)
    {b f_u f_q : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (hf_q_abs : ∀ q, |f_q q| ≤ (k_div : ℝ) ^ K * (tauK k_div q : ℝ))
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hexp_lt : Real.exp (2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8)) <
      (2 : ℝ) ^ (Nat.ceil (4 * Real.log (H : ℝ)) + 1)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isActiveProd := fun a : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    let I_M := (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let Y_set := (Finset.range (Nat.ceil (4 * L) + 1)).filter (fun t =>
      Real.exp (L ^ (ε / 8)) / 4 ≤ ((2 ^ t : ℕ) : ℝ) ∧
        ((2 ^ t : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)))
    (∀ u, 1 ≤ u → patBlock ε H J u → noActiveSq u →
      f_u u = ∑ a ∈ u.divisors.filter isActiveProd, f_q (u / a)) →
    (∀ u, 1 ≤ u → ¬ patBlock ε H J u → noActiveSq u →
      ∀ a ∈ u.divisors.filter isActiveProd, f_q (u / a) = 0) →
    (∀ t ∈ Y_set,
      let Y := 2 ^ t
      let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
      ∑ q ∈ Finset.Icc 1 H,
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
        C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) →
    |∑ m ∈ I_M, ∑ n ∈ I_N,
      if patBlock ε H J (H - m * n) ∧ noActiveSq (H - m * n) then
        (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)
      else 0| ≤
      (Y_set.card : ℝ) *
        ((k_div : ℝ) ^ K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
         L ^ C_β * (k_div : ℝ) ^ K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
           (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by
  classical
  intro L z inInt isActiveProd noActiveSq I_M I_N Y_set hramare_pos hramare_neg hSY
  let F_max : ℝ := (k_div : ℝ) ^ K
  have hFmax : 0 ≤ F_max := by positivity
  have hpointwise : ∀ m ∈ I_M, ∀ n ∈ I_N,
      (if patBlock ε H J (H - m * n) ∧ noActiveSq (H - m * n) then
        (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)
       else 0) =
      ∑ t ∈ Y_set, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
        if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0 := by
    intro m hm n hn
    have hmle : m ≤ M₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    have hnle : n ≤ N₂ := (Finset.mem_Ioc.mp hn).2
    have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul hmle hnle) hM2N2
    set u := H - m * n
    have hu1 : 1 ≤ u := by omega
    by_cases hnsq : noActiveSq u
    · by_cases hpat : patBlock ε H J u
      · conv_lhs => simp only [hpat, hnsq, and_self, ↓reduceIte]
        set D := u.divisors.filter isActiveProd
        have hsum_a : ∀ a ∈ D,
            ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
              η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) else 0) = 1 := by
          intro a ha
          have hact := (Finset.mem_filter.mp ha).2
          obtain ⟨_, _, _, _, ha_lo, ha_hi⟩ := activeProd_props hH hε0 hε1 hK hJp hact
          have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by linarith
          have ha_lt : (a : ℝ) < (2 : ℝ) ^ (Nat.ceil (4 * L) + 1) := lt_of_le_of_lt ha_hi hexp_lt
          have hpart := hη_part (a : ℝ) ha_ge2 (Nat.ceil (4 * L)) ha_lt
          rw [← hpart]
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hcast : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by push_cast; rfl
          by_cases hη0 : η ((a : ℝ) / (2 : ℝ) ^ t) = 0
          · rw [hcast]; split_ifs <;> simp [hη0]
          · have h14 : ¬ ((a : ℝ) / (2 : ℝ) ^ t ≤ 1 ∨ 4 ≤ (a : ℝ) / (2 : ℝ) ^ t) :=
              fun h => hη0 (hη_supp _ h)
            push Not at h14
            rcases h14 with ⟨h14a, h14b⟩
            have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
            have h2t_lt : (2 : ℝ) ^ t < (a : ℝ) := (one_lt_div h2t_pos).mp h14a
            have ha_lt4 : (a : ℝ) < 4 * (2 : ℝ) ^ t := (div_lt_iff₀ h2t_pos).mp h14b
            have hY_in' : Real.exp (L ^ (ε / 8)) / 4 ≤ (2 : ℝ) ^ t ∧
                (2 : ℝ) ^ t ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := ⟨by linarith, by linarith⟩
            have ha_Icc : 2 ^ t ≤ a ∧ a ≤ 4 * 2 ^ t := by
              have h1 : ((2 ^ t : ℕ) : ℝ) ≤ (a : ℝ) := by rw [hcast]; exact h2t_lt.le
              have h2 : (a : ℝ) ≤ ((4 * 2 ^ t : ℕ) : ℝ) := by push_cast; exact ha_lt4.le
              exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            have ha_mem : a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ha_Icc, hact⟩
            simp only [hcast, hY_in', ha_mem, and_self, ↓reduceIte]
        have hswap :
            ∑ t ∈ Y_set, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
              (if a ∣ u ∧ noActiveSq u then
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
            ∑ a ∈ D, ∑ t ∈ Y_set,
              (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hL : ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
                (if a ∣ u ∧ noActiveSq u then
                  f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                    (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
              ∑ a ∈ ((Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd) ∩ D,
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext a
            simp only [Finset.mem_filter, Finset.mem_inter, D, Nat.mem_divisors]
            exact ⟨fun ⟨haA, hadvd, _⟩ => ⟨haA, ⟨hadvd, by omega⟩, haA.2⟩,
              fun ⟨haA, ⟨hadvd, _⟩, _⟩ => ⟨haA, hadvd, hnsq⟩⟩
          have hR : ∑ a ∈ D,
                (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                  f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                    (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
              ∑ a ∈ ((Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd) ∩ D,
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext a; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
          rw [hL, hR]
        rw [hswap]
        have hper_a : ∀ a ∈ D,
            ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
              ((ArithmeticFunction.moebius m : ℝ) * b n) * f_q (u / a) := by
          intro a ha
          have hpull :
              ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                  f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                    (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
                (f_q (u / a) * ((ArithmeticFunction.moebius m : ℝ) * b n)) *
                  ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                    η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
          rw [hpull, hsum_a a ha, mul_one]; ring
        rw [Finset.sum_congr rfl hper_a, ← Finset.mul_sum, ← hramare_pos u hu1 hpat hnsq]
      · simp only [hpat, false_and, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun a ha => ?_
        split_ifs with hcond
        · have hadvd := hcond.1
          have hact := (Finset.mem_filter.mp ha).2
          have haD : a ∈ u.divisors.filter isActiveProd :=
            Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hadvd, by omega⟩, hact⟩
          rw [hramare_neg u hu1 hpat hnsq a haD, zero_mul]
        · rfl
    · simp only [hnsq, and_false, ↓reduceIte, Finset.sum_const_zero]
  have hswap_outer :
      ∑ m ∈ I_M, ∑ n ∈ I_N,
        (if patBlock ε H J (H - m * n) ∧ noActiveSq (H - m * n) then
          (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) else 0) =
      ∑ t ∈ Y_set, ∑ m ∈ I_M, ∑ n ∈ I_N,
        ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * b n) else 0 := by
    have h1 : ∀ m ∈ I_M,
        ∑ n ∈ I_N, (if patBlock ε H J (H - m * n) ∧ noActiveSq (H - m * n) then
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) else 0) =
          ∑ t ∈ Y_set, ∑ n ∈ I_N,
            ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
              if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
                f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0 := fun m hm => by
      rw [Finset.sum_congr rfl fun n hn => hpointwise m hm n hn, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hswap_outer]
  have hper_t : ∀ t ∈ Y_set,
      |∑ m ∈ I_M, ∑ n ∈ I_N,
        ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * b n) else 0| ≤
      F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
        L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
          (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
    intro t ht
    have hdiff := ramare_drop_noActiveSq_err_gk (k_div := k_div) (N₁ := N₁) (ε := ε) (C_β := C_β)
      (F_max := F_max) (Y := 2 ^ t) hkd hH hM2N2 hFmax hexp_ge2
      (Finset.filter_subset (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H) (Finset.Ioc M₁ M₂))
      (Finset.Subset.rfl : Finset.Ioc N₁ N₂ ⊆ Finset.Ioc N₁ N₂) hη_range hb hf_q_abs
      (A_Y := (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd)
    have hclean := ramare_cauchy_schwarz_step_gk (k_div := k_div) (M := M) (N₀ := N₀)
      (A_Q := A_Q) (C_Y := C_Y) (F_max := F_max)
      hkd hH (Nat.one_le_pow t 2 (by decide)) hCY hFmax hMN hM2N2
      (Finset.filter_subset (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H) (Finset.Ioc M₁ M₂))
      (Finset.Subset.rfl : Finset.Ioc N₁ N₂ ⊆ Finset.Ioc N₁ N₂)
      (Finset.filter_subset isActiveProd (Finset.Icc (2 ^ t) (4 * 2 ^ t)))
      hf_q_abs (hSY t ht)
    dsimp only at hdiff hclean
    have htri := abs_add_le
      ((∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0) -
       (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0))
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0)
    rw [sub_add_cancel] at htri
    linarith [htri, hdiff, hclean]
  calc
    |∑ t ∈ Y_set, ∑ m ∈ I_M, ∑ n ∈ I_N,
      ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd, _|
        ≤ ∑ t ∈ Y_set, |∑ m ∈ I_M, ∑ n ∈ I_N,
            ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd, _| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Y_set, (F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
          L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
            (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
          Finset.sum_le_sum hper_t
    _ = (Y_set.card : ℝ) * (F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
          L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
            (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Section 4B: Dyadic/Subbox Decomposition & Generalized Reflected Type II Combine -/

private lemma dyadic_partition_Ioo {W H : ℕ} (hW : 1 ≤ W) (hWH : W ^ 2 < H) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioo (W ^ 2) H, f m =
      ∑ s ∈ Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H),
        ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)), f m := by
  have hdisj : Set.PairwiseDisjoint
      (Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H) : Set ℕ)
      (fun s => Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_Ioc.mp hm₁ with ⟨h1lo, h1hi⟩
    rcases Finset.mem_Ioc.mp hm₂ with ⟨h2lo, h2hi⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 * 2 ^ s₁ ≤ 2 ^ s₂ := by
        have : s₁ + 1 ≤ s₂ := hlt
        calc
          2 * 2 ^ s₁ = 2 ^ (s₁ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ s₂ := Nat.pow_le_pow_right (by decide) this
      have : m ≤ 2 * 2 ^ s₁ := le_trans h1hi (min_le_left _ _)
      have : 2 ^ s₂ < m := lt_of_le_of_lt (le_max_left _ _) h2lo
      omega
    · have hpow : 2 * 2 ^ s₂ ≤ 2 ^ s₁ := by
        have : s₂ + 1 ≤ s₁ := hgt
        calc
          2 * 2 ^ s₂ = 2 ^ (s₂ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ s₁ := Nat.pow_le_pow_right (by decide) this
      have : m ≤ 2 * 2 ^ s₂ := le_trans h2hi (min_le_left _ _)
      have : 2 ^ s₁ < m := lt_of_le_of_lt (le_max_left _ _) h1lo
      omega
  have hunion :
      (Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H)).biUnion
        (fun s => Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))) =
      Finset.Ioo (W ^ 2) H := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Ioo]
    constructor
    · rintro ⟨s, _, hlo, hhi⟩
      have h1 : W ^ 2 < m := lt_of_le_of_lt (le_max_right _ _) hlo
      have h2 : m ≤ H - 1 := le_trans hhi (min_le_right _ _)
      omega
    · rintro ⟨hW2m, hmH⟩
      have hW2_pos : 1 ≤ W ^ 2 := by nlinarith
      refine ⟨Nat.log 2 (m - 1), ?_, ?_, ?_⟩
      · exact ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩
      · have hle : 2 ^ Nat.log 2 (m - 1) ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
        exact max_lt (by omega) hW2m
      · have hlt : m - 1 < 2 ^ (Nat.log 2 (m - 1) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (m - 1)
        rw [pow_succ, mul_comm] at hlt
        exact le_min (by omega) (by omega)
  rw [← hunion, Finset.sum_biUnion hdisj]

private lemma subbox_partition_Ioc {M lo hi K : ℕ} (hK : 1 ≤ K)
    (hMlo : M ≤ lo) (hlohi : lo ≤ hi) (hhi2M : hi ≤ 2 * M) (f : ℕ → ℝ) :
    let step := M / K + 1
    ∑ m ∈ Finset.Ioc lo hi, f m =
      ∑ i ∈ Finset.range K,
        ∑ m ∈ Finset.Ioc (min hi (lo + i * step)) (min hi (lo + (i + 1) * step)), f m := by
  intro step
  have hstep_pos : 0 < step := Nat.succ_pos _
  have hM_lt : M < K * step := by
    have hdm := Nat.div_add_mod M K
    have hmod : M % K < K := Nat.mod_lt M (by omega)
    have hmul : K * step = K * (M / K) + K := by simp only [step]; ring
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun i => Finset.Ioc (min hi (lo + i * step)) (min hi (lo + (i + 1) * step))) := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_Ioc.mp hm₁ with ⟨h1lo, h1hi⟩
    rcases Finset.mem_Ioc.mp hm₂ with ⟨h2lo, h2hi⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : lo + (i₁ + 1) * step ≤ lo + i₂ * step :=
        Nat.add_le_add_left (Nat.mul_le_mul_right step hlt) lo
      have : min hi (lo + (i₁ + 1) * step) ≤ min hi (lo + i₂ * step) :=
        min_le_min_left hi hle
      omega
    · have hle : lo + (i₂ + 1) * step ≤ lo + i₁ * step :=
        Nat.add_le_add_left (Nat.mul_le_mul_right step hgt) lo
      have : min hi (lo + (i₂ + 1) * step) ≤ min hi (lo + i₁ * step) :=
        min_le_min_left hi hle
      omega
  have hunion :
      (Finset.range K).biUnion
        (fun i => Finset.Ioc (min hi (lo + i * step)) (min hi (lo + (i + 1) * step))) =
      Finset.Ioc lo hi := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨i, _, hlo_m, hhi_m⟩
      have h1 : lo ≤ min hi (lo + i * step) := le_min hlohi (Nat.le_add_right _ _)
      have h2 : m ≤ hi := le_trans hhi_m (min_le_left _ _)
      omega
    · rintro ⟨hlom, hmhi⟩
      let i := (m - lo - 1) / step
      have hi_lt : i < K := by
        apply Nat.div_lt_of_lt_mul
        have : m - lo - 1 < M := by omega
        linarith [hM_lt]
      refine ⟨i, hi_lt, ?_, ?_⟩
      · have h1 : i * step ≤ m - lo - 1 := Nat.div_mul_le_self (m - lo - 1) step
        have h2 : lo + i * step < m := by omega
        exact lt_of_le_of_lt (min_le_right _ _) h2
      · have h1 : m - lo - 1 < (i + 1) * step := by
          have hlt := Nat.lt_div_mul_add (a := m - lo - 1) hstep_pos
          change m - lo - 1 < i * step + step at hlt
          have hmul : i * step + step = (i + 1) * step := by ring
          omega
        exact le_min hmhi (by omega)
  rw [← hunion, Finset.sum_biUnion hdisj]

private lemma boundary_box_count_le {X M N₀ M₁ M₂ lo_N hi_N K : ℕ}
    (hK : 1 ≤ K) (hKM : K ≤ M)
    (hMM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hMdiff : M₂ - M₁ ≤ M / K + 1)
    (hNhi : hi_N ≤ 2 * N₀) :
    let step_N := N₀ / K + 1
    let N₁ := fun j : ℕ => min hi_N (lo_N + j * step_N)
    let N₂ := fun j : ℕ => min hi_N (lo_N + (j + 1) * step_N)
    ((Finset.range K).filter (fun j => N₁ j < N₂ j ∧ M₁ * N₁ j < X ∧ X ≤ M₂ * N₂ j)).card ≤ 5 := by
  intro step_N N₁ N₂
  let S := (Finset.range K).filter (fun j => N₁ j < N₂ j ∧ M₁ * N₁ j < X ∧ X ≤ M₂ * N₂ j)
  by_cases hne : S.Nonempty
  · let j₀ := S.min' hne
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ Finset.Icc j₀ (j₀ + 4) := by
      intro j hj
      have hj₀_le : j₀ ≤ j := Finset.min'_le S j hj
      refine Finset.mem_Icc.mpr ⟨hj₀_le, ?_⟩
      by_contra hgt
      have hgap : 4 ≤ j - j₀ - 1 := by omega
      have h0_cond := (Finset.mem_filter.mp hj₀_mem).2
      have hj_cond := (Finset.mem_filter.mp hj).2
      have hN1_eq : N₁ j = lo_N + j * step_N := by
        have hlt_hi : N₁ j < hi_N := lt_of_lt_of_le hj_cond.1 (min_le_left _ _)
        exact min_eq_right (by
          by_contra h
          have : hi_N ≤ lo_N + j * step_N := le_of_not_ge h
          have : N₁ j = hi_N := min_eq_left this
          omega)
      have hN2_le : N₂ j₀ ≤ lo_N + (j₀ + 1) * step_N := min_le_right _ _
      have hN2_2N : N₂ j₀ ≤ 2 * N₀ := le_trans (min_le_left _ _) hNhi
      have hstep_gap : N₂ j₀ + (j - j₀ - 1) * step_N ≤ N₁ j := by
        rw [hN1_eq]
        have heq : (j₀ + 1) * step_N + (j - j₀ - 1) * step_N = j * step_N := by
          rw [← add_mul]
          congr 1; omega
        omega
      have hlt_prod : M₁ * N₁ j < M₂ * N₂ j₀ := lt_of_lt_of_le hj_cond.2.1 h0_cond.2.2
      have hM2_split : M₂ * N₂ j₀ = M₁ * N₂ j₀ + (M₂ - M₁) * N₂ j₀ := by
        rw [← add_mul, Nat.add_sub_cancel' hM12]
      have hM1_mul : M₁ * N₂ j₀ + M₁ * ((j - j₀ - 1) * step_N) ≤ M₁ * N₁ j := by
        rw [← mul_add]; exact Nat.mul_le_mul_left M₁ hstep_gap
      have hcore : M₁ * ((j - j₀ - 1) * step_N) < (M₂ - M₁) * N₂ j₀ := by omega
      have hLHS : 4 * M * step_N ≤ M₁ * ((j - j₀ - 1) * step_N) := by
        calc
          4 * M * step_N = M * (4 * step_N) := by ring
          _ ≤ M₁ * ((j - j₀ - 1) * step_N) :=
            Nat.mul_le_mul hMM1 (Nat.mul_le_mul_right step_N hgap)
      have hRHS : (M₂ - M₁) * N₂ j₀ ≤ (M / K + 1) * (2 * N₀) :=
        Nat.mul_le_mul hMdiff hN2_2N
      have hstrict : 4 * M * step_N < (M / K + 1) * (2 * N₀) := lt_of_le_of_lt hLHS (lt_of_lt_of_le hcore hRHS)
      have hmulK : 4 * M * (K * step_N) < ((M / K + 1) * K) * (2 * N₀) := by
        have := Nat.mul_lt_mul_of_pos_left hstrict (by omega : 0 < K)
        have h1 : K * (4 * M * step_N) = 4 * M * (K * step_N) := by ring
        have h2 : K * ((M / K + 1) * (2 * N₀)) = ((M / K + 1) * K) * (2 * N₀) := by ring
        omega
      have hMK : (M / K + 1) * K ≤ 2 * M := by
        have hdm : M / K * K ≤ M := Nat.div_mul_le_self M K
        have : (M / K + 1) * K = M / K * K + K := by ring
        omega
      have hNK : N₀ ≤ K * step_N := by
        have hdm := Nat.div_add_mod N₀ K
        have hmod : N₀ % K < K := Nat.mod_lt N₀ (by omega)
        have : K * step_N = K * (N₀ / K) + K := by simp only [step_N]; ring
        omega
      have hcontra : ((M / K + 1) * K) * (2 * N₀) ≤ 4 * M * (K * step_N) := by
        calc
          ((M / K + 1) * K) * (2 * N₀) ≤ (2 * M) * (2 * (K * step_N)) :=
            Nat.mul_le_mul hMK (Nat.mul_le_mul_left 2 hNK)
          _ = 4 * M * (K * step_N) := by ring
      omega
    calc
      S.card ≤ (Finset.Icc j₀ (j₀ + 4)).card := Finset.card_le_card hsub
      _ = 5 := by rw [Nat.card_Icc]; omega
  · change S.card ≤ 5
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma sum_tauK2_mul_tauK_sq_le (k_div H : ℕ) (hkd : 1 ≤ k_div) (hH : 4 ≤ H) :
    ∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) * (tauK k_div u : ℝ) ^ 2 ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k_div ^ 4 + 4) := by
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioo 0 H)
    (fun u => ((H - u).divisors.card : ℝ)) (fun u => (tauK k_div u : ℝ) ^ 2)
  have hF1 : ∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ 4 := by
    have hsub : (Finset.Ioo 0 H).image (fun u => H - u) ⊆ Finset.Icc 1 H := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Finset.mem_Ioo.mp hu with ⟨hu0, huH⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun u => H - u) ((Finset.Ioo 0 H) : Set ℕ) := by
      intro a ha b hb hab
      have haH := (Finset.mem_Ioo.mp ha).2
      have hbH := (Finset.mem_Ioo.mp hb).2
      dsimp only at hab; omega
    have htau2 := sum_tauK_sq_le 2 H (by norm_num)
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at htau2
    calc ∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) ^ 2
        = ∑ v ∈ (Finset.Ioo 0 H).image (fun u => H - u), ((v.divisors.card : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun v : ℕ => (v.divisors.card : ℝ) ^ 2)
            (g := fun u => H - u) (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ v ∈ Finset.Icc 1 H, (tauK 2 v : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun v _ => by rw [tauK_two]
      _ ≤ (H : ℝ) * (L + 1) ^ (2 ^ 2 - 1) := htau2
      _ ≤ (H : ℝ) * (L + 1) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
  have hF2 : ∑ u ∈ Finset.Ioo 0 H, ((tauK k_div u : ℝ) ^ 2) ^ 2 ≤ (H : ℝ) * (L + 1) ^ (k_div ^ 4) := by
    have hsub : Finset.Ioo 0 H ⊆ Finset.Icc 1 H := fun u hu => by
      rcases Finset.mem_Ioo.mp hu with ⟨hu0, huH⟩
      exact Finset.mem_Icc.mpr ⟨by omega, huH.le⟩
    have htau4 := sum_tauK_le (k_div ^ 4) H (one_le_pow₀ hkd)
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at htau4
    calc ∑ u ∈ Finset.Ioo 0 H, ((tauK k_div u : ℝ) ^ 2) ^ 2
        ≤ ∑ u ∈ Finset.Icc 1 H, ((tauK k_div u : ℝ) ^ 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ u ∈ Finset.Icc 1 H, (tauK (k_div ^ 4) u : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
          have hpow : ((tauK k_div u : ℝ) ^ 2) ^ 2 = (tauK k_div u : ℝ) ^ 4 := by ring
          rw [hpow]
          exact_mod_cast tauK_pow_le k_div 4 u hu1
      _ ≤ (H : ℝ) * (L + 1) ^ (k_div ^ 4 - 1) := htau4
      _ ≤ (H : ℝ) * (L + 1) ^ (k_div ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)) (by positivity)
  have hsq : (∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) * (tauK k_div u : ℝ) ^ 2) ^ 2 ≤
      ((H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by
    have hprod : (∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) ^ 2) *
          (∑ u ∈ Finset.Ioo 0 H, ((tauK k_div u : ℝ) ^ 2) ^ 2) ≤
        ((H : ℝ) * (L + 1) ^ 4) * ((H : ℝ) * (L + 1) ^ (k_div ^ 4)) :=
      mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hpow_le : (L + 1) ^ (k_div ^ 4 + 4) ≤ ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (L + 1) ^ (k_div ^ 4 + 4) := one_le_pow₀ (by linarith)
      nlinarith
    have hmid : ((H : ℝ) * (L + 1) ^ 4) * ((H : ℝ) * (L + 1) ^ (k_div ^ 4)) =
        (H : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 4 + 4) := by
      rw [pow_add]; ring
    have hrhs : ((H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) ^ 2 =
        (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by ring
    rw [hrhs]
    calc (∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) * (tauK k_div u : ℝ) ^ 2) ^ 2
        ≤ (∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) ^ 2) *
            (∑ u ∈ Finset.Ioo 0 H, ((tauK k_div u : ℝ) ^ 2) ^ 2) := hCS
      _ ≤ (H : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 4 + 4) := hprod.trans_eq hmid
      _ ≤ (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact le_of_sq_le_sq hsq (by positivity)

open Classical in
private lemma sum_pairs_tauK_le_sqrt_card {k_div H : ℕ} (hkd : 1 ≤ k_div) (hH : 4 ≤ H)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 < H) :
    ∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ) ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k_div ^ 4 + 4) := by
  classical
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun p => (tauK k_div (H - p.1 * p.2) : ℝ))
  have hF1 : ∑ _p ∈ S, (1 : ℝ) ^ 2 = (S.card : ℝ) := by simp
  have hF2 : ∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) := by
    have hmaps : ∀ p ∈ S, H - p.1 * p.2 ∈ Finset.Ioo 0 H := by
      intro p hp
      rcases hS p hp with ⟨hp1, hp2, hlt⟩
      have hpos : 0 < p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine le_trans (Finset.sum_le_sum fun u hu => ?_) (sum_tauK2_mul_tauK_sq_le k_div H hkd hH)
    rcases Finset.mem_Ioo.mp hu with ⟨hu0, huH⟩
    have hfib : ∑ p ∈ S.filter (fun p => H - p.1 * p.2 = u), (tauK k_div (H - p.1 * p.2) : ℝ) ^ 2 =
        ((S.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) * (tauK k_div u : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hcard : (S.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · have hpS := (Finset.mem_filter.mp hp).1
        have hlt := (hS p hpS).2.2
        have hsub := (Finset.mem_filter.mp hp).2
        have hprod : p.1 * p.2 = H - u := by omega
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, by omega⟩
      · have hp1S := (Finset.mem_filter.mp hp₁).1
        have hp2S := (Finset.mem_filter.mp hp₂).1
        have hlt1 := (hS p₁ hp1S).2.2
        have hlt2 := (hS p₂ hp2S).2.2
        have hp1_pos : 0 < p₁.1 := by have := (hS p₁ hp1S).1; omega
        have hsub1 := (Finset.mem_filter.mp hp₁).2
        have hsub2 := (Finset.mem_filter.mp hp₂).2
        have hprod1 : p₁.1 * p₁.2 = H - u := by omega
        have hprod2 : p₂.1 * p₂.2 = H - u := by omega
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [hprod1, ← hprod2, heq]))
    exact_mod_cast hcard
  have hsq : (∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ)) ^ 2 ≤
      (Real.sqrt (S.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by
    have hpow_le : (L + 1) ^ (k_div ^ 4 + 4) ≤ ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (L + 1) ^ (k_div ^ 4 + 4) := one_le_pow₀ (by linarith)
      nlinarith
    have hCS' : (∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ)) ^ 2 ≤
        (S.card : ℝ) * ∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ) ^ 2 := by
      simpa [hF1] using hCS
    have hrhs : (Real.sqrt (S.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) ^ 2 =
        (S.card : ℝ) * ((H : ℝ) * ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [hrhs]
    calc (∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ)) ^ 2
        ≤ (S.card : ℝ) * ∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ) ^ 2 := hCS'
      _ ≤ (S.card : ℝ) * ((H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) :=
          mul_le_mul_of_nonneg_left hF2 (Nat.cast_nonneg _)
      _ ≤ (S.card : ℝ) * ((H : ℝ) * ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact le_of_sq_le_sq hsq (by positivity)

open Classical in
private lemma coprime_H_rough_strip_tail_gen {k_div H X U : ℕ} (hkd : 1 ≤ k_div) (hH : 4 ≤ H)
    (hXH : X ≤ H) {C_β : ℝ} (b : ℕ → ℝ) (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (P : ℕ → Prop) (f_u : ℕ → ℝ) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    |∑ m ∈ (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
      ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| ≤
      2 * L ^ C_β * (H : ℝ) * L * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt z := by
  classical
  intro L z
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hzpos : (0 : ℝ) < z := Real.exp_pos _
  set M_bad := (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H)
  set Pairs := (M_bad ×ˢ Finset.Ioo U H).filter (fun p => p.1 * p.2 < X)
  have htri :
      |∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| ≤
      L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := by
    calc |∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)), _|
        ≤ ∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)),
            |(ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X),
            L ^ C_β * (tauK k_div (H - m * r) : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hsub : (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)) ⊆
              (Finset.Ioo U H).filter (fun r => m * r < X) := fun r hr => by
            rcases Finset.mem_filter.mp hr with ⟨hrI, hmr, _⟩
            exact Finset.mem_filter.mpr ⟨hrI, hmr⟩
          refine le_trans (Finset.sum_le_sum fun r _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          rw [abs_mul, abs_mul]
          have h12 : |(ArithmeticFunction.moebius m : ℝ)| * |b r| ≤ 1 * L ^ C_β :=
            mul_le_mul (abs_moebius_real_le_one m) (hb r) (abs_nonneg _) zero_le_one
          calc |(ArithmeticFunction.moebius m : ℝ)| * |b r| * |f_u (H - m * r)|
              ≤ (1 * L ^ C_β) * (tauK k_div (H - m * r) : ℝ) :=
                mul_le_mul h12 (hf_u _) (abs_nonneg _) (by positivity)
            _ = L ^ C_β * (tauK k_div (H - m * r) : ℝ) := by ring
      _ = L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := by
          rw [Finset.mul_sum]
          simp only [Pairs, Finset.sum_filter, Finset.sum_product]
  set PH := H.primeFactors.filter (fun p : ℕ => z < (p : ℝ))
  have hPH_card : (PH.card : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
    have hprod_dvd : ∏ p ∈ PH, p ∣ H :=
      Finset.prod_primes_dvd H (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    have hprod_le : (∏ p ∈ PH, (p : ℝ)) ≤ (H : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
    have hz_pow : z ^ PH.card ≤ ∏ p ∈ PH, (p : ℝ) := by
      rw [← Finset.prod_const]
      exact prod_le_prod_nonneg (fun _ _ => hzpos.le) (fun p hp => (Finset.mem_filter.mp hp).2.le)
    have hlog : (PH.card : ℝ) * Real.log z ≤ L := by
      have := Real.log_le_log (pow_pos hzpos _) (le_trans hz_pow hprod_le)
      rwa [Real.log_pow] at this
    rw [show Real.log z = L ^ ((3 : ℝ) / 4) from Real.log_exp _] at hlog
    have hL34pos : 0 < L ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hLpos _
    rw [← le_div_iff₀ hL34pos] at hlog
    have hdiv : L / L ^ ((3 : ℝ) / 4) = L ^ ((1 : ℝ) / 4) := by
      rw [div_eq_iff hL34pos.ne', ← Real.rpow_add hLpos]; norm_num
    exact hlog.trans_eq hdiv
  have hcover : M_bad ⊆ PH.biUnion (fun p => (Finset.Icc 1 H).filter (fun m => p ∣ m)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hmR, hncop⟩
    rcases Finset.mem_Ioo.mp hmI with ⟨hmU, hmH⟩
    rw [Nat.coprime_iff_gcd_eq_one] at hncop
    set p := (Nat.gcd m H).minFac
    have hp : p.Prime := Nat.minFac_prime hncop
    have hpm : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpH : p ∣ H := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hpz : z < (p : ℝ) := by
      rcases hmR with rfl | hgt
      · exact absurd hpm hp.not_dvd_one
      · exact lt_of_lt_of_le hgt (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpm)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpH, by omega⟩, hpz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmH.le⟩, hpm⟩⟩
  have hper_p : ∀ p ∈ PH,
      ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
        ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) ≤
        (H : ℝ) * (L + 1) / z := by
    intro p hp
    have hpz : z < (p : ℝ) := (Finset.mem_filter.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hbij :
        ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
          (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ) ≤
        ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) := by
      have hsub : ((Finset.Icc 1 H).filter (fun m => p ∣ m)).image (· / p) ⊆ Finset.Icc 1 H := by
        intro m' hm'
        rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
        rcases Finset.mem_filter.mp hm with ⟨hmI, hpm⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hmI).1; omega) hpm) hprime.pos,
          le_trans (Nat.div_le_self m p) (Finset.mem_Icc.mp hmI).2⟩
      have hinj : Set.InjOn (· / p) (((Finset.Icc 1 H).filter (fun m => p ∣ m)) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        calc a = p * (a / p) := (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm
          _ = p * (b / p) := by rw [hab]
          _ = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
      have hterm : ∀ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
          (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ) ≤
            (H : ℝ) / ((p : ℝ) * ((m / p : ℕ) : ℝ)) := by
        intro m hm
        have hpm := (Finset.mem_filter.mp hm).2
        have hmpos : 0 < m := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
        have hsubR : (Finset.Icc 1 H).filter (fun r => m * r ≤ H) ⊆ Finset.Icc 1 (H / m) := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrI, hmr⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hrI).1, (Nat.le_div_iff_mul_le hmpos).mpr (by rwa [mul_comm])⟩
        have hcard : ((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card ≤ H / m := by
          calc ((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card
              ≤ (Finset.Icc 1 (H / m)).card := Finset.card_le_card hsubR
            _ = H / m := by simp
        have hmeq : (p : ℝ) * ((m / p : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hpm
        rw [hmeq]
        exact le_trans (by exact_mod_cast hcard) Nat.cast_div_le
      calc
        ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
            (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ)
            ≤ ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
                (H : ℝ) / ((p : ℝ) * ((m / p : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = ∑ m' ∈ ((Finset.Icc 1 H).filter (fun m => p ∣ m)).image (· / p),
              (H : ℝ) / ((p : ℝ) * (m' : ℝ)) :=
              (Finset.sum_image (f := fun m' : ℕ => (H : ℝ) / ((p : ℝ) * (m' : ℝ)))
                (g := (· / p)) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hharm := harmonic_le_log_add_one H
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at hharm
    have hsum_eq : ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) =
        ((H : ℝ) / (p : ℝ)) * ∑ m' ∈ Finset.Icc 1 H, (1 : ℝ) / (m' : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
    calc
      ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
          ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ)
          = ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
              (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ) := by simp
      _ ≤ ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) := hbij
      _ = ((H : ℝ) / (p : ℝ)) * ∑ m' ∈ Finset.Icc 1 H, (1 : ℝ) / (m' : ℝ) := hsum_eq
      _ ≤ ((H : ℝ) / z) * (L + 1) :=
            mul_le_mul (div_le_div_of_nonneg_left hHpos.le hzpos hpz.le) hharm
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (H : ℝ) * (L + 1) / z := by ring
  have hcard : (Pairs.card : ℝ) ≤ 2 * (H : ℝ) * L ^ 2 / z := by
    have h1 : (Pairs.card : ℝ) = ∑ m ∈ M_bad, ∑ _r ∈ (Finset.Ioo U H).filter (fun r => m * r < X), (1 : ℝ) := by
      have hnat : Pairs.card = ∑ p ∈ Pairs, (1 : ℕ) := by simp
      rw [hnat, Nat.cast_sum]
      simp only [Nat.cast_one, Pairs, Finset.sum_filter, Finset.sum_product]
    have h2 : (Pairs.card : ℝ) ≤ (PH.card : ℝ) * ((H : ℝ) * (L + 1) / z) := by
      rw [h1]
      calc ∑ m ∈ M_bad, ∑ _r ∈ (Finset.Ioo U H).filter (fun r => m * r < X), (1 : ℝ)
          ≤ ∑ m ∈ M_bad, ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) := by
            refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => zero_le_one
            intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrI, hmr⟩
            rcases Finset.mem_Ioo.mp hrI with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2.le⟩, by omega⟩
        _ ≤ ∑ m ∈ PH.biUnion (fun p => (Finset.Icc 1 H).filter (fun m => p ∣ m)),
              ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
        _ ≤ ∑ p ∈ PH, ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
              ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) :=
            sum_biUnion_le_nonneg PH _ _ fun _ => Finset.sum_nonneg fun _ _ => zero_le_one
        _ ≤ ∑ _p ∈ PH, ((H : ℝ) * (L + 1) / z) := Finset.sum_le_sum hper_p
        _ = (PH.card : ℝ) * ((H : ℝ) * (L + 1) / z) := by simp
    have hL14 : L ^ ((1 : ℝ) / 4) ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num : (1 : ℝ) / 4 ≤ 1)
    have hL2 : L ^ ((1 : ℝ) / 4) * (L + 1) ≤ 2 * L ^ 2 := by
      have : L + 1 ≤ 2 * L := by linarith
      have hmul := mul_le_mul hL14 this (by linarith) hLpos.le
      linarith [show L * (2 * L) = 2 * L ^ 2 by ring]
    calc (Pairs.card : ℝ)
        ≤ (PH.card : ℝ) * ((H : ℝ) * (L + 1) / z) := h2
      _ ≤ L ^ ((1 : ℝ) / 4) * ((H : ℝ) * (L + 1) / z) := by gcongr
      _ = (H : ℝ) * (L ^ ((1 : ℝ) / 4) * (L + 1)) / z := by ring
      _ ≤ (H : ℝ) * (2 * L ^ 2) / z := by gcongr
      _ = 2 * (H : ℝ) * L ^ 2 / z := by ring
  have hPairs_ok : ∀ p ∈ Pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 < H := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩
    rcases Finset.mem_product.mp hpP with ⟨hm, hr⟩
    have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).1; omega
    have hr1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hr).1; omega
    exact ⟨hm1, hr1, lt_of_lt_of_le hlt hXH⟩
  have hsum := sum_pairs_tauK_le_sqrt_card hkd hH Pairs hPairs_ok
  have hsqrt_card : Real.sqrt (Pairs.card : ℝ) * Real.sqrt (H : ℝ) ≤ 2 * (H : ℝ) * L / Real.sqrt z := by
    have hsq1 : Real.sqrt (Pairs.card : ℝ) ≤ Real.sqrt (2 * (H : ℝ) * L ^ 2 / z) :=
      Real.sqrt_le_sqrt hcard
    have h2 : Real.sqrt (2 * (H : ℝ) * L ^ 2 / z) * Real.sqrt (H : ℝ) =
        Real.sqrt 2 * (H : ℝ) * L / Real.sqrt z := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq hLpos.le, div_mul_eq_mul_div]
      have hHsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      calc Real.sqrt 2 * Real.sqrt (H : ℝ) * L * Real.sqrt (H : ℝ) / Real.sqrt z
          = Real.sqrt 2 * (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) * L / Real.sqrt z := by ring
        _ = Real.sqrt 2 * (H : ℝ) * L / Real.sqrt z := by rw [hHsq]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : (Real.sqrt 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_sq_le_sq this (by norm_num)
    calc Real.sqrt (Pairs.card : ℝ) * Real.sqrt (H : ℝ)
        ≤ Real.sqrt (2 * (H : ℝ) * L ^ 2 / z) * Real.sqrt (H : ℝ) :=
          mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (H : ℝ) * L / Real.sqrt z := h2
      _ ≤ 2 * (H : ℝ) * L / Real.sqrt z := by gcongr
  calc |∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)), _|
      ≤ L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := htri
    _ ≤ L ^ C_β * (Real.sqrt (Pairs.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ L ^ C_β * ((2 * (H : ℝ) * L / Real.sqrt z) * (L + 1) ^ (k_div ^ 4 + 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_card (by positivity)) (by positivity)
    _ = 2 * L ^ C_β * (H : ℝ) * L * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt z := by ring

open Classical in
private lemma typeII_step2_active_sq_err_gen {k_div H X W : ℕ} {ε C_β : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H)
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    {P_m : ℕ → Prop} {P_pat : ℕ → Prop} {b f_u : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ)) :
    let L := Real.log (H : ℝ)
    let noActiveSq : ℕ → Prop := fun u =>
      ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    |(∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)) -
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r))| ≤
      L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
        Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
  classical
  intro L noActiveSq
  have hLpos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_four_le hH)
  have hdiff_eq :
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)) -
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)) =
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsp := Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r)))
      (fun r => noActiveSq (H - m * r))
      (fun r => (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r))
    have h1 : ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r))).filter
          (fun r => noActiveSq (H - m * r)) =
        (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ noActiveSq (H - m * r)) := by
      ext r; simp [and_assoc]
    have h2 : ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r))).filter
          (fun r => ¬ noActiveSq (H - m * r)) =
        (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)) := by
      ext r; simp [and_assoc]
    rw [h1, h2] at hsp
    linarith
  rw [hdiff_eq]
  let E := (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ Real.exp (L ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ∣ u)
  let Pairs := ((Finset.Ioo (W ^ 2) H) ×ˢ (Finset.Ioo (W ^ 2) H)).filter
    (fun p => p.1 * p.2 < H ∧ ¬ noActiveSq (H - p.1 * p.2))
  have htri : |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| ≤
      L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := by
    calc |∑ m ∈ _, ∑ r ∈ _, _|
        ≤ ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)),
              |(ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ m ∈ Finset.Ioo (W ^ 2) H,
            ∑ r ∈ Finset.Ioo (W ^ 2) H,
              if m * r < H ∧ ¬ noActiveSq (H - m * r) then L ^ C_β * (tauK k_div (H - m * r) : ℝ) else 0 := by
          refine le_trans (Finset.sum_le_sum fun m _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          refine le_trans (Finset.sum_le_sum fun r hr => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by split_ifs <;> positivity)
          rcases Finset.mem_filter.mp hr with ⟨_, hmrX, _, hnsq⟩
          have hcond : m * r < H ∧ ¬ noActiveSq (H - m * r) := ⟨lt_of_lt_of_le hmrX hXH, hnsq⟩
          simp only [hcond, abs_mul]
          have h12 : |(ArithmeticFunction.moebius m : ℝ)| * |b r| ≤ 1 * L ^ C_β :=
            mul_le_mul (abs_moebius_real_le_one m) (hb r) (abs_nonneg _) zero_le_one
          calc |(ArithmeticFunction.moebius m : ℝ)| * |b r| * |f_u (H - m * r)|
              ≤ (1 * L ^ C_β) * (tauK k_div (H - m * r) : ℝ) :=
                mul_le_mul h12 (hf_u _) (abs_nonneg _) (by positivity)
            _ = L ^ C_β * (tauK k_div (H - m * r) : ℝ) := by ring
      _ = L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := by
          rw [← Finset.sum_product', ← Finset.sum_filter, Finset.mul_sum]
  have hPairs_le : ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) ≤
      ∑ u ∈ E, (tauK k_div u : ℝ) * ((H - u).divisors.card : ℝ) := by
    have hmaps : ∀ p ∈ Pairs, H - p.1 * p.2 ∈ E := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hmr, hnsq⟩
      rcases Finset.mem_product.mp hpI with ⟨hm, hr⟩
      have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Ioo.mp hm).1; omega
      have hr1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hr).1; omega
      have hmr1 : 1 ≤ p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
      simp only [noActiveSq, not_forall, not_not] at hnsq
      rcases hnsq with ⟨q, hqprime, hqgt, hqdvd⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ⟨q, hqprime, hqgt, hqdvd⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun u hu => ?_
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1 with ⟨hu0, huH⟩
    have hfib : ∑ p ∈ Pairs.filter (fun p => H - p.1 * p.2 = u), (tauK k_div (H - p.1 * p.2) : ℝ) =
        ((Pairs.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) * (tauK k_div u : ℝ) := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hcard : (Pairs.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · have hmr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        have hsub := (Finset.mem_filter.mp hp).2
        have hprod : p.1 * p.2 = H - u := by omega
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, by omega⟩
      · have hmr1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
        have hmr2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
        have hsub1 := (Finset.mem_filter.mp hp₁).2
        have hsub2 := (Finset.mem_filter.mp hp₂).2
        have hprod1 : p₁.1 * p₁.2 = H - u := by omega
        have hprod2 : p₂.1 * p₂.2 = H - u := by omega
        have hp1_pos : 0 < p₁.1 := by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1 with ⟨hm, _⟩
          have := (Finset.mem_Ioo.mp hm).1; omega
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [hprod1, ← hprod2, heq]))
    exact_mod_cast hcard
  have hact := active_prime_square_tail_gk (m_div := k_div) hkd hH hexp_ge2
  calc |∑ m ∈ _, ∑ r ∈ _, _|
      ≤ L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := htri
    _ ≤ L ^ C_β * ((k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hPairs_le hact) (by positivity)
    _ = L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by ring

open Classical in
private lemma small_dyadic_boxes_bound_gen {k_div H X W K_sub : ℕ} {C_β : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H) (hW : 1 ≤ W) (hWH : W ^ 2 < H) (hK : 1 ≤ K_sub)
    {P_m : ℕ → Prop} {P_mn : ℕ → ℕ → Prop} {b f_u : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ)) :
    let L := Real.log (H : ℝ)
    let S_dyad := Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H)
    ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
      (if 4 * 2 ^ s * 2 ^ t * K_sub ≤ H then
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun n => m * n < X ∧ P_mn m n),
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)|
      else 0) ≤
      L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 6) / Real.sqrt (K_sub : ℝ) := by
  classical
  intro L S_dyad
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : 0 < L := by linarith
  have hKpos : (0 : ℝ) < (K_sub : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
  have hterm : ∀ s ∈ S_dyad, ∀ t ∈ S_dyad,
      (if 4 * 2 ^ s * 2 ^ t * K_sub ≤ H then
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun n => m * n < X ∧ P_mn m n),
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)|
      else 0) ≤
      ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
        ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
          if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0 := by
    intro s _ t _
    split_ifs with hsmall
    · calc
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun n => m * n < X ∧ P_mn m n), _|
            ≤ ∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
                ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                    (fun n => m * n < X ∧ P_mn m n),
                  |(ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
              ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
                if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0 := by
              refine le_trans (Finset.sum_le_sum fun m hm => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
              have hm_le : m ≤ 2 * 2 ^ s := le_trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2 (min_le_left _ _)
              refine le_trans (Finset.sum_le_sum fun n hn => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by split_ifs <;> positivity)
              have hn_le : n ≤ 2 * 2 ^ t := le_trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2 (min_le_left _ _)
              have hmnX : m * n < X := (Finset.mem_filter.mp hn).2.1
              have hmnH : m * n < H := lt_of_lt_of_le hmnX hXH
              have hmn_le : m * n ≤ H / K_sub := by
                apply (Nat.le_div_iff_mul_le (by omega : 0 < K_sub)).mpr
                have h1 : m * n ≤ (2 * 2 ^ s) * (2 * 2 ^ t) := Nat.mul_le_mul hm_le hn_le
                have h2 : (2 * 2 ^ s) * (2 * 2 ^ t) * K_sub = 4 * 2 ^ s * 2 ^ t * K_sub := by ring
                calc m * n * K_sub ≤ (2 * 2 ^ s) * (2 * 2 ^ t) * K_sub := Nat.mul_le_mul_right K_sub h1
                  _ = 4 * 2 ^ s * 2 ^ t * K_sub := h2
                  _ ≤ H := hsmall
              simp only [hmn_le, hmnH, and_self, ↓reduceIte, abs_mul]
              have h12 : |(ArithmeticFunction.moebius m : ℝ)| * |b n| ≤ 1 * L ^ C_β :=
                mul_le_mul (abs_moebius_real_le_one m) (hb n) (abs_nonneg _) zero_le_one
              calc |(ArithmeticFunction.moebius m : ℝ)| * |b n| * |f_u (H - m * n)|
                  ≤ (1 * L ^ C_β) * (tauK k_div (H - m * n) : ℝ) :=
                    mul_le_mul h12 (hf_u _) (abs_nonneg _) (by positivity)
                _ = L ^ C_β * (tauK k_div (H - m * n) : ℝ) := by ring
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hcollapse :
      ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
          ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
            (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) =
      ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ n ∈ Finset.Ioo (W ^ 2) H,
        (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) := by
    have hinner : ∀ s ∈ S_dyad,
        ∑ t ∈ S_dyad,
          ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
            ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
              (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) =
        ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
          ∑ n ∈ Finset.Ioo (W ^ 2) H,
            (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) := fun s _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ =>
        (dyadic_partition_Ioo hW hWH (fun n =>
          if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0)).symm
    rw [Finset.sum_congr rfl hinner]
    exact (dyadic_partition_Ioo hW hWH (fun m => ∑ n ∈ Finset.Ioo (W ^ 2) H,
      if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0)).symm
  let P_sm := ((Finset.Ioo (W ^ 2) H) ×ˢ (Finset.Ioo (W ^ 2) H)).filter
    (fun p => p.1 * p.2 ≤ H / K_sub ∧ p.1 * p.2 < H)
  have hPeq :
      ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ n ∈ Finset.Ioo (W ^ 2) H,
        (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) =
      L ^ C_β * ∑ p ∈ P_sm, (tauK k_div (H - p.1 * p.2) : ℝ) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.mul_sum]
  have hPsm_card : (P_sm.card : ℝ) ≤ (H : ℝ) * (L + 1) ^ 4 / (K_sub : ℝ) := by
    have hmaps : ∀ p ∈ P_sm, p.1 * p.2 ∈ Finset.Icc 1 (H / K_sub) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp', hle, _⟩
      rcases Finset.mem_product.mp hp' with ⟨hm, hn⟩
      have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Ioo.mp hm).1; omega
      have hn1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hn).1; omega
      exact Finset.mem_Icc.mpr ⟨by nlinarith, hle⟩
    have hfib : (P_sm.card : ℝ) =
        ∑ u ∈ Finset.Icc 1 (H / K_sub), ((P_sm.filter (fun p => p.1 * p.2 = u)).card : ℝ) := by
      have h1 : P_sm.card = ∑ u ∈ Finset.Icc 1 (H / K_sub), (P_sm.filter (fun p => p.1 * p.2 = u)).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
          (f := fun _ => (1 : ℕ)) hmaps).symm
      exact_mod_cast h1
    have hdiv_le : (P_sm.card : ℝ) ≤ ∑ u ∈ Finset.Icc 1 (H / K_sub), (u.divisors.card : ℝ) := by
      rw [hfib]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hcard : (P_sm.filter (fun p => p.1 * p.2 = u)).card ≤ u.divisors.card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        · have hmul := (Finset.mem_filter.mp hp).2
          exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
        · have hm1 := (Finset.mem_filter.mp hp₁).2
          have hm2 := (Finset.mem_filter.mp hp₂).2
          have hpos : 0 < p₁.1 := by
            rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1 with ⟨h1, _⟩
            have := (Finset.mem_Ioo.mp h1).1; omega
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hpos (by rw [hm1, ← hm2, heq]))
      exact_mod_cast hcard
    have htau2 := sum_tauK_le 2 (H / K_sub) (by norm_num)
    have hlog_le : Real.log (max ((H / K_sub : ℕ) : ℝ) 1) ≤ L := by
      refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) ?_
      exact max_le (by exact_mod_cast Nat.div_le_self H K_sub) (by exact_mod_cast (by omega : 1 ≤ H))
    have hlog_nn : 0 ≤ Real.log (max ((H / K_sub : ℕ) : ℝ) 1) + 1 := by
      have := Real.log_nonneg (le_max_right ((H / K_sub : ℕ) : ℝ) 1); linarith
    have hL4 : L + 1 ≤ (L + 1) ^ 4 := by
      have h1 : (L + 1) ^ 1 ≤ (L + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
      simpa using h1
    calc (P_sm.card : ℝ)
        ≤ ∑ u ∈ Finset.Icc 1 (H / K_sub), (u.divisors.card : ℝ) := hdiv_le
      _ = ∑ u ∈ Finset.Icc 1 (H / K_sub), (tauK 2 u : ℝ) :=
          Finset.sum_congr rfl fun u _ => by rw [tauK_two]
      _ ≤ ((H / K_sub : ℕ) : ℝ) * (Real.log (max ((H / K_sub : ℕ) : ℝ) 1) + 1) ^ (2 - 1) := htau2
      _ ≤ ((H : ℝ) / (K_sub : ℝ)) * (L + 1) ^ 4 := by
          rw [show (2 - 1 : ℕ) = 1 by decide, pow_one]
          exact mul_le_mul Nat.cast_div_le (le_trans (by linarith) hL4) hlog_nn (by positivity)
      _ = (H : ℝ) * (L + 1) ^ 4 / (K_sub : ℝ) := by ring
  have hPsm_ok : ∀ p ∈ P_sm, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 < H := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp', _, hlt⟩
    rcases Finset.mem_product.mp hp' with ⟨hm, hn⟩
    exact ⟨by have := (Finset.mem_Ioo.mp hm).1; omega, by have := (Finset.mem_Ioo.mp hn).1; omega, hlt⟩
  have hsum := sum_pairs_tauK_le_sqrt_card hkd hH P_sm hPsm_ok
  have hsqrt_bd : Real.sqrt (P_sm.card : ℝ) * Real.sqrt (H : ℝ) ≤
      (H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ) := by
    have h1 : Real.sqrt (P_sm.card : ℝ) ≤ Real.sqrt ((H : ℝ) * (L + 1) ^ 4 / (K_sub : ℝ)) :=
      Real.sqrt_le_sqrt hPsm_card
    have h2 : Real.sqrt ((H : ℝ) * (L + 1) ^ 4 / (K_sub : ℝ)) * Real.sqrt (H : ℝ) =
        (H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ) := by
      have h4 : (L + 1) ^ 4 = ((L + 1) ^ 2) ^ 2 := by ring
      rw [h4, Real.sqrt_div (by positivity), Real.sqrt_mul hHpos.le,
        Real.sqrt_sq (by positivity : 0 ≤ (L + 1) ^ 2), div_mul_eq_mul_div]
      have hHsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      calc Real.sqrt (H : ℝ) * (L + 1) ^ 2 * Real.sqrt (H : ℝ) / Real.sqrt (K_sub : ℝ)
          = (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ) := by ring
        _ = (H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ) := by rw [hHsq]
    exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq h2
  calc
    ∑ s ∈ S_dyad, ∑ t ∈ S_dyad, _
        ≤ ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
            ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
              ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
                (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) :=
          Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hterm s hs t ht
    _ = L ^ C_β * ∑ p ∈ P_sm, (tauK k_div (H - p.1 * p.2) : ℝ) := by rw [hcollapse, hPeq]
    _ ≤ L ^ C_β * (Real.sqrt (P_sm.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ L ^ C_β * (((H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ)) * (L + 1) ^ (k_div ^ 4 + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_bd (by positivity)) (by positivity)
    _ = L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 6) / Real.sqrt (K_sub : ℝ) := by
          have hpow : (L + 1) ^ 2 * (L + 1) ^ (k_div ^ 4 + 4) = (L + 1) ^ (k_div ^ 4 + 6) := by
            rw [← pow_add]; congr 1; omega
          calc L ^ C_β * (((H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ)) * (L + 1) ^ (k_div ^ 4 + 4))
              = L ^ C_β * (H : ℝ) * ((L + 1) ^ 2 * (L + 1) ^ (k_div ^ 4 + 4)) / Real.sqrt (K_sub : ℝ) := by ring
            _ = L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 6) / Real.sqrt (K_sub : ℝ) := by rw [hpow]

open Classical in
private lemma large_dyadic_box_bound_gen {k_div H X M N₀ lo_M hi_M lo_N hi_N K_sub : ℕ} {C_β B_int : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H) (hK : 1 ≤ K_sub) (hKM : K_sub ≤ M) (hKN : K_sub ≤ N₀)
    (hMlo : M ≤ lo_M) (hMhi : hi_M ≤ 2 * M)
    (hNlo : N₀ ≤ lo_N) (hNhi : hi_N ≤ 2 * N₀)
    (hBint : 0 ≤ B_int)
    {P_m : ℕ → Prop} {P_u : ℕ → Prop} {b f_u : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ))
    (hint : ∀ M₁ M₂ N₁ N₂ : ℕ,
      M ≤ M₁ → M₁ < M₂ → M₂ ≤ 2 * M →
      N₀ ≤ N₁ → N₁ < N₂ → N₂ ≤ 2 * N₀ →
      M₂ * N₂ < H →
      |∑ m ∈ (Finset.Ioc M₁ M₂).filter P_m,
        ∑ n ∈ Finset.Ioc N₁ N₂,
          if P_u (H - m * n) then (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) else 0| ≤
        B_int) :
    let L := Real.log (H : ℝ)
    |∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
      ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < X ∧ P_u (H - m * n)),
        (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)| ≤
      (K_sub : ℝ) ^ 2 * B_int +
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ) := by
  classical
  intro L
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : 0 < L := by linarith
  have hKpos : (0 : ℝ) < (K_sub : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
  by_cases hnonempty : lo_M ≤ hi_M ∧ lo_N ≤ hi_N
  · rcases hnonempty with ⟨hlohi_M, hlohi_N⟩
    let step_M := M / K_sub + 1
    let step_N := N₀ / K_sub + 1
    let M₁ := fun i : ℕ => min hi_M (lo_M + i * step_M)
    let M₂ := fun i : ℕ => min hi_M (lo_M + (i + 1) * step_M)
    let N₁ := fun j : ℕ => min hi_N (lo_N + j * step_N)
    let N₂ := fun j : ℕ => min hi_N (lo_N + (j + 1) * step_N)
    let term := fun m n : ℕ =>
      if P_m m ∧ m * n < X ∧ P_u (H - m * n) then
        (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)
      else 0
    let boxSum := fun ij : ℕ × ℕ =>
      ∑ m ∈ Finset.Ioc (M₁ ij.1) (M₂ ij.1), ∑ n ∈ Finset.Ioc (N₁ ij.2) (N₂ ij.2), term m n
    have hrewrite :
        ∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
          ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < X ∧ P_u (H - m * n)),
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) =
        ∑ ij ∈ Finset.range K_sub ×ˢ Finset.range K_sub, boxSum ij := by
      have h1 :
          ∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
            ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < X ∧ P_u (H - m * n)),
              (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) =
          ∑ m ∈ Finset.Ioc lo_M hi_M, ∑ n ∈ Finset.Ioc lo_N hi_N, term m n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hPm
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => by simp [term, hPm]
        · symm; exact Finset.sum_eq_zero fun n _ => by simp [term, hPm]
      rw [h1, subbox_partition_Ioc hK hMlo hlohi_M hMhi, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∀ m ∈ Finset.Ioc (M₁ i) (M₂ i),
          ∑ n ∈ Finset.Ioc lo_N hi_N, term m n =
          ∑ j ∈ Finset.range K_sub, ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n := fun m _ =>
        subbox_partition_Ioc hK hNlo hlohi_N hNhi (term m)
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    let isInt : ℕ × ℕ → Prop := fun ij => M₁ ij.1 < M₂ ij.1 ∧ N₁ ij.2 < N₂ ij.2 ∧ M₂ ij.1 * N₂ ij.2 < X
    let isBnd : ℕ × ℕ → Prop := fun ij =>
      M₁ ij.1 < M₂ ij.1 ∧ N₁ ij.2 < N₂ ij.2 ∧ M₁ ij.1 * N₁ ij.2 < X ∧ X ≤ M₂ ij.1 * N₂ ij.2
    let IntBoxes := (Finset.range K_sub ×ˢ Finset.range K_sub).filter isInt
    let BndBoxes := (Finset.range K_sub ×ˢ Finset.range K_sub).filter isBnd
    have hsplit : ∑ ij ∈ Finset.range K_sub ×ˢ Finset.range K_sub, boxSum ij =
        (∑ ij ∈ IntBoxes, boxSum ij) + (∑ ij ∈ BndBoxes, boxSum ij) := by
      have hdisjIB : Disjoint IntBoxes BndBoxes := by
        rw [Finset.disjoint_left]
        intro ij h1 h2
        have hlt := (Finset.mem_filter.mp h1).2.2.2
        have hge := (Finset.mem_filter.mp h2).2.2.2.2
        omega
      rw [← Finset.sum_union hdisjIB]
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro ij hij hnot
      rw [Finset.mem_union, not_or] at hnot
      by_cases hMne : M₁ ij.1 < M₂ ij.1
      · by_cases hNne : N₁ ij.2 < N₂ ij.2
        · by_cases hltX : M₂ ij.1 * N₂ ij.2 < X
          · exact absurd (Finset.mem_filter.mpr ⟨hij, hMne, hNne, hltX⟩) hnot.1
          · by_cases hloX : M₁ ij.1 * N₁ ij.2 < X
            · exact absurd (Finset.mem_filter.mpr ⟨hij, hMne, hNne, hloX, Nat.le_of_not_lt hltX⟩) hnot.2
            · refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
              have hmgt : M₁ ij.1 < m := (Finset.mem_Ioc.mp hm).1
              have hngt : N₁ ij.2 < n := (Finset.mem_Ioc.mp hn).1
              have hge : X ≤ m * n := le_trans (Nat.le_of_not_lt hloX) (Nat.mul_le_mul hmgt.le hngt.le)
              have hnotlt : ¬ m * n < X := by omega
              simp [term, hnotlt]
        · have hemp : Finset.Ioc (N₁ ij.2) (N₂ ij.2) = ∅ := Finset.Ioc_eq_empty (by omega)
          simp [boxSum, hemp]
      · have hemp : Finset.Ioc (M₁ ij.1) (M₂ ij.1) = ∅ := Finset.Ioc_eq_empty (by omega)
        simp [boxSum, hemp]
    have hint_bd : |∑ ij ∈ IntBoxes, boxSum ij| ≤ (K_sub : ℝ) ^ 2 * B_int := by
      have hcard_le : (IntBoxes.card : ℝ) ≤ (K_sub : ℝ) ^ 2 := by
        have h1 : IntBoxes.card ≤ (Finset.range K_sub ×ˢ Finset.range K_sub).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_product, Finset.card_range] at h1
        have h2 : (IntBoxes.card : ℝ) ≤ ((K_sub * K_sub : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith [sq (K_sub : ℝ)]
      calc |∑ ij ∈ IntBoxes, boxSum ij|
          ≤ ∑ ij ∈ IntBoxes, |boxSum ij| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ij ∈ IntBoxes, B_int := by
            refine Finset.sum_le_sum fun ij hij => ?_
            rcases (Finset.mem_filter.mp hij).2 with ⟨hMne, hNne, hM2N2X⟩
            have hMM1 : M ≤ M₁ ij.1 := le_trans hMlo (le_min hlohi_M (Nat.le_add_right _ _))
            have hM2_le : M₂ ij.1 ≤ 2 * M := le_trans (min_le_left _ _) hMhi
            have hNN1 : N₀ ≤ N₁ ij.2 := le_trans hNlo (le_min hlohi_N (Nat.le_add_right _ _))
            have hN2_le : N₂ ij.2 ≤ 2 * N₀ := le_trans (min_le_left _ _) hNhi
            have hM2N2H : M₂ ij.1 * N₂ ij.2 < H := lt_of_lt_of_le hM2N2X hXH
            have heq : boxSum ij =
                ∑ m ∈ (Finset.Ioc (M₁ ij.1) (M₂ ij.1)).filter P_m, ∑ n ∈ Finset.Ioc (N₁ ij.2) (N₂ ij.2),
                  if P_u (H - m * n) then (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) else 0 := by
              simp only [boxSum]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun m hm => ?_
              have hm_le : m ≤ M₂ ij.1 := (Finset.mem_Ioc.mp hm).2
              split_ifs with hPm
              · refine Finset.sum_congr rfl fun n hn => ?_
                have hn_le : n ≤ N₂ ij.2 := (Finset.mem_Ioc.mp hn).2
                have hmn_lt : m * n < X := lt_of_le_of_lt (Nat.mul_le_mul hm_le hn_le) hM2N2X
                simp [term, hPm, hmn_lt]
              · exact Finset.sum_eq_zero fun n _ => by simp [term, hPm]
            rw [heq]
            exact hint (M₁ ij.1) (M₂ ij.1) (N₁ ij.2) (N₂ ij.2) hMM1 hMne hM2_le hNN1 hNne hN2_le hM2N2H
        _ = (IntBoxes.card : ℝ) * B_int := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_sub : ℝ) ^ 2 * B_int := mul_le_mul_of_nonneg_right hcard_le hBint
    have hbnd_bd : |∑ ij ∈ BndBoxes, boxSum ij| ≤
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ) := by
      let rect : ℕ × ℕ → Finset (ℕ × ℕ) := fun ij =>
        Finset.Ioc (M₁ ij.1) (M₂ ij.1) ×ˢ Finset.Ioc (N₁ ij.2) (N₂ ij.2)
      have hdisj_rect : Set.PairwiseDisjoint (BndBoxes : Set (ℕ × ℕ)) rect := by
        intro ij₁ _ ij₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro mn h1 h2
        rcases Finset.mem_product.mp h1 with ⟨hm1, hn1⟩
        rcases Finset.mem_product.mp h2 with ⟨hm2, hn2⟩
        rcases Finset.mem_Ioc.mp hm1 with ⟨hm1lo, hm1hi⟩
        rcases Finset.mem_Ioc.mp hm2 with ⟨hm2lo, hm2hi⟩
        rcases Finset.mem_Ioc.mp hn1 with ⟨hn1lo, hn1hi⟩
        rcases Finset.mem_Ioc.mp hn2 with ⟨hn2lo, hn2hi⟩
        by_cases hfst : ij₁.1 = ij₂.1
        · have hsnd : ij₁.2 ≠ ij₂.2 := fun h => hne (Prod.ext hfst h)
          rcases lt_or_gt_of_ne hsnd with hlt | hgt
          · have hle : lo_N + (ij₁.2 + 1) * step_N ≤ lo_N + ij₂.2 * step_N :=
              Nat.add_le_add_left (Nat.mul_le_mul_right step_N hlt) lo_N
            have : N₂ ij₁.2 ≤ N₁ ij₂.2 := min_le_min_left hi_N hle
            omega
          · have hle : lo_N + (ij₂.2 + 1) * step_N ≤ lo_N + ij₁.2 * step_N :=
              Nat.add_le_add_left (Nat.mul_le_mul_right step_N hgt) lo_N
            have : N₂ ij₂.2 ≤ N₁ ij₁.2 := min_le_min_left hi_N hle
            omega
        · rcases lt_or_gt_of_ne hfst with hlt | hgt
          · have hle : lo_M + (ij₁.1 + 1) * step_M ≤ lo_M + ij₂.1 * step_M :=
              Nat.add_le_add_left (Nat.mul_le_mul_right step_M hlt) lo_M
            have : M₂ ij₁.1 ≤ M₁ ij₂.1 := min_le_min_left hi_M hle
            omega
          · have hle : lo_M + (ij₂.1 + 1) * step_M ≤ lo_M + ij₁.1 * step_M :=
              Nat.add_le_add_left (Nat.mul_le_mul_right step_M hgt) lo_M
            have : M₂ ij₂.1 ≤ M₁ ij₁.1 := min_le_min_left hi_M hle
            omega
      let BndPairs := (BndBoxes.biUnion rect).filter (fun mn => mn.1 * mn.2 < X)
      have htri_bnd : |∑ ij ∈ BndBoxes, boxSum ij| ≤
          L ^ C_β * ∑ mn ∈ BndPairs, (tauK k_div (H - mn.1 * mn.2) : ℝ) := by
        calc |∑ ij ∈ BndBoxes, boxSum ij|
            ≤ ∑ ij ∈ BndBoxes, ∑ mn ∈ rect ij, |term mn.1 mn.2| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
              simp only [boxSum, rect, Finset.sum_product]
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ = ∑ mn ∈ BndBoxes.biUnion rect, |term mn.1 mn.2| := (Finset.sum_biUnion hdisj_rect).symm
          _ = ∑ mn ∈ BndPairs, |term mn.1 mn.2| := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun mn _ hnot => ?_
              have hnotlt : ¬ mn.1 * mn.2 < X := fun hlt =>
                hnot (Finset.mem_filter.mpr ⟨by assumption, hlt⟩)
              simp [term, hnotlt]
          _ ≤ ∑ mn ∈ BndPairs, L ^ C_β * (tauK k_div (H - mn.1 * mn.2) : ℝ) := by
              refine Finset.sum_le_sum fun mn _ => ?_
              simp only [term]
              split_ifs
              · rw [abs_mul, abs_mul]
                have h12 : |(ArithmeticFunction.moebius mn.1 : ℝ)| * |b mn.2| ≤ 1 * L ^ C_β :=
                  mul_le_mul (abs_moebius_real_le_one mn.1) (hb mn.2) (abs_nonneg _) zero_le_one
                calc |(ArithmeticFunction.moebius mn.1 : ℝ)| * |b mn.2| *
                      |f_u (H - mn.1 * mn.2)|
                    ≤ (1 * L ^ C_β) * (tauK k_div (H - mn.1 * mn.2) : ℝ) :=
                      mul_le_mul h12 (hf_u _) (abs_nonneg _) (by positivity)
                  _ = L ^ C_β * (tauK k_div (H - mn.1 * mn.2) : ℝ) := by ring
              · simp; positivity
          _ = L ^ C_β * ∑ mn ∈ BndPairs, (tauK k_div (H - mn.1 * mn.2) : ℝ) := (Finset.mul_sum _ _ _).symm
      have hBndBoxes_card : BndBoxes.card ≤ 5 * K_sub := by
        have hfib : BndBoxes.card = ∑ i ∈ Finset.range K_sub,
            ((Finset.range K_sub).filter (fun j => isBnd (i, j))).card := by
          have h1 : BndBoxes.card = ∑ ij ∈ BndBoxes, (1 : ℕ) := by simp
          rw [h1]
          simp only [BndBoxes, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hfib]
        calc ∑ i ∈ Finset.range K_sub, ((Finset.range K_sub).filter (fun j => isBnd (i, j))).card
            ≤ ∑ _i ∈ Finset.range K_sub, 5 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hMne : M₁ i < M₂ i
              · have hMM1 : M ≤ M₁ i := le_trans hMlo (le_min hlohi_M (Nat.le_add_right _ _))
                have hMdiff : M₂ i - M₁ i ≤ M / K_sub + 1 := by
                  have h1 : M₁ i = lo_M + i * step_M := by
                    have hlt : M₁ i < hi_M := lt_of_lt_of_le hMne (min_le_left _ _)
                    exact min_eq_right (by
                      by_contra h
                      have : M₁ i = hi_M := min_eq_left (le_of_not_ge h)
                      omega)
                  have h2 : M₂ i ≤ lo_M + (i + 1) * step_M := min_le_right _ _
                  have : lo_M + (i + 1) * step_M - (lo_M + i * step_M) = step_M := by
                    have : (i + 1) * step_M = i * step_M + step_M := by ring
                    omega
                  omega
                have hsub : (Finset.range K_sub).filter (fun j => isBnd (i, j)) ⊆
                    (Finset.range K_sub).filter (fun j => N₁ j < N₂ j ∧ M₁ i * N₁ j < X ∧ X ≤ M₂ i * N₂ j) := by
                  intro j hj
                  rcases Finset.mem_filter.mp hj with ⟨hjr, _, hNne, hlo, hhi⟩
                  exact Finset.mem_filter.mpr ⟨hjr, hNne, hlo, hhi⟩
                exact le_trans (Finset.card_le_card hsub)
                  (boundary_box_count_le hK hKM hMM1 hMne.le hMdiff hNhi)
              · have hemp : (Finset.range K_sub).filter (fun j => isBnd (i, j)) = ∅ := by
                  ext j; simp [isBnd, hMne]
                rw [hemp, Finset.card_empty]; omega
          _ = 5 * K_sub := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      have hBndPairs_card : (BndPairs.card : ℝ) ≤ 20 * (H : ℝ) / (K_sub : ℝ) := by
        have h1 : BndPairs.card ≤ ∑ ij ∈ BndBoxes, (rect ij).card := by
          calc BndPairs.card ≤ (BndBoxes.biUnion rect).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = ∑ ij ∈ BndBoxes, (rect ij).card := Finset.card_biUnion hdisj_rect
        have hper_rect : ∀ ij ∈ BndBoxes, ((rect ij).card : ℝ) ≤ 4 * (H : ℝ) / (K_sub : ℝ) ^ 2 := by
          intro ij hij
          rcases (Finset.mem_filter.mp hij).2 with ⟨hMne, hNne, hloX, _⟩
          have hMM1 : M ≤ M₁ ij.1 := le_trans hMlo (le_min hlohi_M (Nat.le_add_right _ _))
          have hNN1 : N₀ ≤ N₁ ij.2 := le_trans hNlo (le_min hlohi_N (Nat.le_add_right _ _))
          have hMdiff : M₂ ij.1 - M₁ ij.1 ≤ M / K_sub + 1 := by
            have h1 : M₁ ij.1 = lo_M + ij.1 * step_M := by
              have hlt : M₁ ij.1 < hi_M := lt_of_lt_of_le hMne (min_le_left _ _)
              exact min_eq_right (by by_contra h; have : M₁ ij.1 = hi_M := min_eq_left (le_of_not_ge h); omega)
            have h2 : M₂ ij.1 ≤ lo_M + (ij.1 + 1) * step_M := min_le_right _ _
            have : lo_M + (ij.1 + 1) * step_M - (lo_M + ij.1 * step_M) = step_M := by
              have : (ij.1 + 1) * step_M = ij.1 * step_M + step_M := by ring
              omega
            omega
          have hNdiff : N₂ ij.2 - N₁ ij.2 ≤ N₀ / K_sub + 1 := by
            have h1 : N₁ ij.2 = lo_N + ij.2 * step_N := by
              have hlt : N₁ ij.2 < hi_N := lt_of_lt_of_le hNne (min_le_left _ _)
              exact min_eq_right (by by_contra h; have : N₁ ij.2 = hi_N := min_eq_left (le_of_not_ge h); omega)
            have h2 : N₂ ij.2 ≤ lo_N + (ij.2 + 1) * step_N := min_le_right _ _
            have : lo_N + (ij.2 + 1) * step_N - (lo_N + ij.2 * step_N) = step_N := by
              have : (ij.2 + 1) * step_N = ij.2 * step_N + step_N := by ring
              omega
            omega
          have hcard_M : ((Finset.Ioc (M₁ ij.1) (M₂ ij.1)).card : ℝ) ≤ 2 * (M : ℝ) / (K_sub : ℝ) := by
            rw [Nat.card_Ioc]
            have h1 : ((M₂ ij.1 - M₁ ij.1 : ℕ) : ℝ) ≤ ((M / K_sub + 1 : ℕ) : ℝ) := by exact_mod_cast hMdiff
            have h2 : ((M / K_sub : ℕ) : ℝ) ≤ (M : ℝ) / (K_sub : ℝ) := Nat.cast_div_le
            have h3 : (1 : ℝ) ≤ (M : ℝ) / (K_sub : ℝ) := by rw [one_le_div hKpos]; exact_mod_cast hKM
            push_cast at h1; linarith [show 2 * (M : ℝ) / (K_sub : ℝ) = (M : ℝ) / (K_sub : ℝ) + (M : ℝ) / (K_sub : ℝ) by ring]
          have hcard_N : ((Finset.Ioc (N₁ ij.2) (N₂ ij.2)).card : ℝ) ≤ 2 * (N₀ : ℝ) / (K_sub : ℝ) := by
            rw [Nat.card_Ioc]
            have h1 : ((N₂ ij.2 - N₁ ij.2 : ℕ) : ℝ) ≤ ((N₀ / K_sub + 1 : ℕ) : ℝ) := by exact_mod_cast hNdiff
            have h2 : ((N₀ / K_sub : ℕ) : ℝ) ≤ (N₀ : ℝ) / (K_sub : ℝ) := Nat.cast_div_le
            have h3 : (1 : ℝ) ≤ (N₀ : ℝ) / (K_sub : ℝ) := by rw [one_le_div hKpos]; exact_mod_cast hKN
            push_cast at h1; linarith [show 2 * (N₀ : ℝ) / (K_sub : ℝ) = (N₀ : ℝ) / (K_sub : ℝ) + (N₀ : ℝ) / (K_sub : ℝ) by ring]
          have hMN_le_H : (M : ℝ) * (N₀ : ℝ) ≤ (H : ℝ) := by
            exact_mod_cast le_trans (Nat.mul_le_mul hMM1 hNN1) (le_trans hloX.le hXH)
          rw [Finset.card_product, Nat.cast_mul]
          calc ((Finset.Ioc (M₁ ij.1) (M₂ ij.1)).card : ℝ) * ((Finset.Ioc (N₁ ij.2) (N₂ ij.2)).card : ℝ)
              ≤ (2 * (M : ℝ) / (K_sub : ℝ)) * (2 * (N₀ : ℝ) / (K_sub : ℝ)) :=
                mul_le_mul hcard_M hcard_N (by positivity) (by positivity)
            _ = 4 * ((M : ℝ) * (N₀ : ℝ)) / (K_sub : ℝ) ^ 2 := by ring
            _ ≤ 4 * (H : ℝ) / (K_sub : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h1R : (BndPairs.card : ℝ) ≤ ∑ ij ∈ BndBoxes, ((rect ij).card : ℝ) := by exact_mod_cast h1
        have hBndR : (BndBoxes.card : ℝ) ≤ 5 * (K_sub : ℝ) := by exact_mod_cast hBndBoxes_card
        calc (BndPairs.card : ℝ)
            ≤ ∑ ij ∈ BndBoxes, ((rect ij).card : ℝ) := h1R
          _ ≤ ∑ _ij ∈ BndBoxes, (4 * (H : ℝ) / (K_sub : ℝ) ^ 2) := Finset.sum_le_sum hper_rect
          _ = (BndBoxes.card : ℝ) * (4 * (H : ℝ) / (K_sub : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (5 * (K_sub : ℝ)) * (4 * (H : ℝ) / (K_sub : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hBndR (by positivity)
          _ = 20 * (H : ℝ) / (K_sub : ℝ) := by
              have hKne : (K_sub : ℝ) ≠ 0 := hKpos.ne'
              field_simp [hKne]; ring
      have hBnd_ok : ∀ mn ∈ BndPairs, 1 ≤ mn.1 ∧ 1 ≤ mn.2 ∧ mn.1 * mn.2 < H := by
        intro mn hmn
        rcases Finset.mem_filter.mp hmn with ⟨hmem, hltX⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨ij, _, hrect⟩
        rcases Finset.mem_product.mp hrect with ⟨hm, hn⟩
        have hm1 : 1 ≤ mn.1 := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hn1 : 1 ≤ mn.2 := by have := (Finset.mem_Ioc.mp hn).1; omega
        exact ⟨hm1, hn1, lt_of_lt_of_le hltX hXH⟩
      have hsum := sum_pairs_tauK_le_sqrt_card hkd hH BndPairs hBnd_ok
      have hsqrt_bd : Real.sqrt (BndPairs.card : ℝ) * Real.sqrt (H : ℝ) ≤
          5 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := by
        have h1 : Real.sqrt (BndPairs.card : ℝ) ≤ Real.sqrt (20 * (H : ℝ) / (K_sub : ℝ)) :=
          Real.sqrt_le_sqrt hBndPairs_card
        have h2 : Real.sqrt (20 * (H : ℝ) / (K_sub : ℝ)) * Real.sqrt (H : ℝ) =
            Real.sqrt 20 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20), div_mul_eq_mul_div]
          have hHsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
          calc Real.sqrt 20 * Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) / Real.sqrt (K_sub : ℝ)
              = Real.sqrt 20 * (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) / Real.sqrt (K_sub : ℝ) := by ring
            _ = Real.sqrt 20 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := by rw [hHsq]
        have hsqrt20 : Real.sqrt 20 ≤ 5 := by
          have : (Real.sqrt 20) ^ 2 ≤ (5 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          exact le_of_sq_le_sq this (by norm_num)
        calc Real.sqrt (BndPairs.card : ℝ) * Real.sqrt (H : ℝ)
            ≤ Real.sqrt (20 * (H : ℝ) / (K_sub : ℝ)) * Real.sqrt (H : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = Real.sqrt 20 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := h2
          _ ≤ 5 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := by gcongr
      calc |∑ ij ∈ BndBoxes, boxSum ij|
          ≤ L ^ C_β * ∑ mn ∈ BndPairs, (tauK k_div (H - mn.1 * mn.2) : ℝ) := htri_bnd
        _ ≤ L ^ C_β * (Real.sqrt (BndPairs.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ L ^ C_β * ((5 * (H : ℝ) / Real.sqrt (K_sub : ℝ)) * (L + 1) ^ (k_div ^ 4 + 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_bd (by positivity)) (by positivity)
        _ = 5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ) := by ring
    rw [hrewrite, hsplit]
    exact le_trans (abs_add_le _ _) (add_le_add hint_bd hbnd_bd)
  · have hzero :
        ∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
          ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < X ∧ P_u (H - m * n)),
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) = 0 := by
      rcases not_and_or.mp hnonempty with hMempty | hNempty
      · have : Finset.Ioc lo_M hi_M = ∅ := Finset.Ioc_eq_empty (by omega)
        simp [this]
      · have : Finset.Ioc lo_N hi_N = ∅ := Finset.Ioc_eq_empty (by omega)
        simp [this]
    rw [hzero, abs_zero]
    positivity

private lemma typeII_threshold_bounds_gk {k_div H : ℕ} {ε C_β A : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hCβ : 0 < C_β) (hA : 0 < A)
    (hL10000 : (10000 : ℝ) ≤ Real.log (H : ℝ))
    (hLe1 : (Real.log (H : ℝ)) ^ (2 * (A + 2 * (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) +
      C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 15) + 2) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hL100 : (Real.log (H : ℝ)) ^ (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10) + 1) ≤
      Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2))) :
    let L := Real.log (H : ℝ)
    let E_k : ℕ := 4 * k_div ^ 4 + 10
    let P_K : ℝ := 2 * (A + C_β + (E_k : ℝ) + 10)
    let P_sq : ℝ := A + 2 * P_K + C_β + (E_k : ℝ) + 15
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let K_sub := Nat.ceil (L ^ P_K)
    (1 ≤ W) ∧ (W ^ 2 < H) ∧ (2 * (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (W : ℝ) ^ 2) ∧
    (1 ≤ K_sub) ∧ (L ^ P_K ≤ (K_sub : ℝ)) ∧ ((K_sub : ℝ) ≤ 2 * L ^ P_K) ∧
    ((K_sub : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100)) ∧
    (16 * (K_sub : ℝ) ≤ Real.exp (L ^ (ε / 8))) ∧
    ((2 : ℝ) ≤ Real.exp (L ^ (ε / 8))) ∧
    (L ^ P_sq ≤ Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) ∧
    (Real.exp (2 * L ^ (1 / 2 - ε / 8)) < (2 : ℝ) ^ (Nat.ceil (4 * L) + 1)) := by
  intro L E_k P_K P_sq W K_sub
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH_rpow100 : (H : ℝ) ^ ((1 : ℝ) / 100) = Real.exp (L / 100) := by
    rw [Real.rpow_def_of_pos hHpos]; congr 1; simp only [L]; ring
  have hH100_ge20 : (20 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [hH_rpow100]
    have h5 : (5 : ℝ) ≤ L / 100 := by linarith
    have hexp5 : (20 : ℝ) ≤ Real.exp 5 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact le_trans hexp5 (Real.exp_le_exp.mpr h5)
  have hW_ge1 : 1 ≤ W := by
    have h19 : 19 ≤ W := by
      by_contra h
      have hle : W ≤ 18 := by omega
      have hleR : (W : ℝ) ≤ 18 := by exact_mod_cast hle
      have hlt : (H : ℝ) ^ ((1 : ℝ) / 100) < (W : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    omega
  have hW_le : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hW_ge_half : (H : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (W : ℝ) := by
    have hlt : (H : ℝ) ^ ((1 : ℝ) / 100) < (W : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hW2_ge : 2 * (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (W : ℝ) ^ 2 := by
    have h1 : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 ≤ (W : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hW_ge_half 2
    have h2 : 2 * (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 := by
      have hsub : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 - 2 * (H : ℝ) ^ ((1 : ℝ) / 100) =
          (H : ℝ) ^ ((1 : ℝ) / 100) * ((H : ℝ) ^ ((1 : ℝ) / 100) - 8) / 4 := by ring
      have hnn : 0 ≤ (H : ℝ) ^ ((1 : ℝ) / 100) * ((H : ℝ) ^ ((1 : ℝ) / 100) - 8) / 4 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
    exact le_trans h2 h1
  have hW2_lt_H : W ^ 2 < H := by
    have h1 : ((W ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 50) := by
      push_cast
      calc (W : ℝ) ^ 2 ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) hW_le 2
        _ = (H : ℝ) ^ ((1 : ℝ) / 50) := by
          rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 100)), ← Real.rpow_mul hHpos.le]
          congr 1; norm_num
    have h2 : (H : ℝ) ^ ((1 : ℝ) / 50) < (H : ℝ) := by
      have h1H : (1 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 1 < H)
      conv_rhs => rw [← Real.rpow_one (H : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt h1H (by norm_num)
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hPK_pos : 0 < P_K := by simp only [P_K]; positivity
  have hK_ge_rpow : L ^ P_K ≤ (K_sub : ℝ) := Nat.le_ceil _
  have hK1 : 1 ≤ K_sub := by
    have : (1 : ℝ) ≤ L ^ P_K := Real.one_le_rpow hL1 hPK_pos.le
    exact_mod_cast le_trans this hK_ge_rpow
  have hK_le_2rpow : (K_sub : ℝ) ≤ 2 * L ^ P_K := by
    have hlt := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hLpos P_K).le
    have h1 : (1 : ℝ) ≤ L ^ P_K := Real.one_le_rpow hL1 hPK_pos.le
    linarith
  have hL_PK1 : L ^ (P_K + 1) = L ^ P_K * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
  have hK_le_H100 : (K_sub : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [hH_rpow100]
    have h2 : L ^ ((1 : ℝ) / 2) ≤ L / 100 := by
      have hsq : (L ^ ((1 : ℝ) / 2)) ^ 2 = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
      have h100_le : (100 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
        have hsq2 : (100 : ℝ) ^ 2 ≤ (L ^ ((1 : ℝ) / 2)) ^ 2 := by rw [hsq]; norm_num; linarith
        exact le_of_sq_le_sq hsq2 (Real.rpow_pos_of_pos hLpos _).le
      have hmul : 100 * L ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h100_le (Real.rpow_pos_of_pos hLpos _).le
      have hsq' : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by rw [← sq, hsq]
      linarith
    have h3 : 2 * L ^ P_K ≤ L ^ (P_K + 1) := by
      rw [hL_PK1]
      have : 2 * L ^ P_K ≤ L * L ^ P_K :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hLpos P_K).le
      linarith
    exact le_trans hK_le_2rpow (le_trans h3 (le_trans hL100 (Real.exp_le_exp.mpr h2)))
  have h16K_le_exp : 16 * (K_sub : ℝ) ≤ Real.exp (L ^ (ε / 8)) := by
    have hEk0 : (0 : ℝ) ≤ (E_k : ℝ) := Nat.cast_nonneg _
    have hexp_le : P_K + 1 ≤ 2 * P_sq + 2 := by simp only [P_sq, P_K]; linarith
    have h1 : L ^ (P_K + 1) ≤ Real.exp (L ^ (ε / 8)) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hL1 hexp_le) hLe1
    have h2 : 32 * L ^ P_K ≤ L ^ (P_K + 1) := by
      rw [hL_PK1]
      have : 32 * L ^ P_K ≤ L * L ^ P_K :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hLpos P_K).le
      linarith
    linarith [hK_le_2rpow]
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (L ^ (ε / 8)) := by
    have : (1 : ℝ) ≤ (K_sub : ℝ) := by exact_mod_cast hK1
    linarith [h16K_le_exp]
  have hsqrt_floor_ge : L ^ P_sq ≤ Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
    have hfl : Real.exp (L ^ (ε / 8)) / 2 ≤ (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
      have hlt : Real.exp (L ^ (ε / 8)) < (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith [hexp_ge2]
    have hsq_le : (L ^ P_sq) ^ 2 ≤ (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
      have hpow2 : (L ^ P_sq) ^ 2 = L ^ (2 * P_sq) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring
      have hL2 : (2 : ℝ) ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith [hL10000]
      have hstep : 2 * L ^ (2 * P_sq) ≤ L ^ (2 * P_sq + 2) := by
        have hsplit : L ^ (2 * P_sq + 2) = L ^ (2 * P_sq) * L ^ (2 : ℝ) := by
          rw [← Real.rpow_add hLpos]
        rw [hsplit]
        have := mul_le_mul_of_nonneg_left hL2 (Real.rpow_pos_of_pos hLpos (2 * P_sq)).le
        linarith
      rw [hpow2]; linarith
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le] at this
  have hexp_lt : Real.exp (2 * L ^ (1 / 2 - ε / 8)) < (2 : ℝ) ^ (Nat.ceil (4 * L) + 1) := by
    have h1 : L ^ (1 / 2 - ε / 8) ≤ L := by
      calc L ^ (1 / 2 - ε / 8) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ = L := Real.rpow_one L
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hceil : 4 * L ≤ ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (4 * L)]
    have h2 : 2 * L ^ (1 / 2 - ε / 8) < ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hmul : (4 * L) * (0.69 : ℝ) < ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_lt_mul' hceil hlog2 (by norm_num) (by linarith)
      linarith
    calc Real.exp (2 * L ^ (1 / 2 - ε / 8))
        < Real.exp (((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr h2
      _ = (2 : ℝ) ^ (Nat.ceil (4 * L) + 1) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  exact ⟨hW_ge1, hW2_lt_H, hW2_ge, hK1, hK_ge_rpow, hK_le_2rpow, hK_le_H100,
    h16K_le_exp, hexp_ge2, hsqrt_floor_ge, hexp_lt⟩

private lemma typeII_large_algebra_gk {k_div H K : ℕ} {ε C_β A C_Y S_card K_val Y_card : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (_hCY : 0 ≤ C_Y)
    (hS0 : 0 ≤ S_card) (hK0 : 0 < K_val) (hY0 : 0 ≤ Y_card)
    (hLbase : max 10000 (180 * (2 : ℝ) ^ (2 * (4 * k_div ^ 4 + 10) + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) ≤
      Real.log (H : ℝ))
    (hS_le : S_card ≤ 3 * Real.log (H : ℝ))
    (hK_ge : (Real.log (H : ℝ)) ^ (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) ≤ K_val)
    (hK_le : K_val ≤ 2 * (Real.log (H : ℝ)) ^ (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)))
    (hY_le : Y_card ≤ 5 * Real.log (H : ℝ))
    (hsqrt_ge : (Real.log (H : ℝ)) ^ (A + 2 * (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) +
      C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 15) ≤
      Real.sqrt (⌊Real.exp ((Real.log (H : ℝ)) ^ (ε / 8))⌋₊ : ℝ)) :
    let L := Real.log (H : ℝ)
    let E_k : ℕ := 4 * k_div ^ 4 + 10
    let P_K : ℝ := 2 * (A + C_β + (E_k : ℝ) + 10)
    let A_Q : ℝ := 2 * (A + 2 * P_K + (E_k : ℝ) + 10)
    let F_K : ℝ := (k_div : ℝ) ^ K
    let B_int := Y_card *
      (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
       L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
         Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ))
    S_card ^ 2 * (K_val ^ 2 * B_int +
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) ≤
      (F_K * (Real.sqrt C_Y + 1) + 1) * (H : ℝ) / L ^ A := by
  intro L E_k P_K A_Q F_K B_int
  have hL10000 : (10000 : ℝ) ≤ L := le_trans (le_max_left _ _) hLbase
  have hLconst : 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤ L :=
    le_trans (le_max_right _ _) hLbase
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hsqrt_pos : 0 < Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hsqrt_ge
  have hsqrtK_ge : L ^ (A + C_β + (E_k : ℝ) + 10) ≤ Real.sqrt K_val := by
    have h1 : (L ^ (A + C_β + (E_k : ℝ) + 10)) ^ 2 = L ^ P_K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; simp only [P_K]; ring
    have h2 := Real.sqrt_le_sqrt (h1.symm ▸ hK_ge)
    rwa [Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le] at h2
  have hk2_le_k4 : k_div ^ 2 ≤ k_div ^ 4 := by
    have h1 : k_div ^ 2 ≤ k_div ^ 2 * k_div ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    calc k_div ^ 2 ≤ k_div ^ 2 * k_div ^ 2 := h1
      _ = k_div ^ 4 := by ring
  have hEk1 : k_div ^ 2 ≤ E_k := by simp only [E_k]; omega
  have hEk2 : (2 * k_div) ^ 2 + 2 ≤ E_k := by
    have : (2 * k_div) ^ 2 = 4 * k_div ^ 2 := by ring
    simp only [E_k]; omega
  have hEk3 : k_div ^ 4 + 4 ≤ E_k := by simp only [E_k]; omega
  have hLp1_Ek : (L + 1) ^ E_k ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) := by
    rw [Real.rpow_natCast]
    have h1 : L + 1 ≤ 2 * L := by linarith
    calc (L + 1) ^ E_k ≤ (2 * L) ^ E_k := pow_le_pow_left₀ (by linarith) h1 E_k
      _ = (2 : ℝ) ^ E_k * L ^ E_k := mul_pow 2 L E_k
  have h2Ek_le : (2 : ℝ) ^ E_k ≤ (2 : ℝ) ^ (2 * E_k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2kd_ge1 : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k_div)
    nlinarith
  have h180_le_L : 180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤ L := by
    have h1 : 180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤
        180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by gcongr
    exact le_trans h1 hLconst
  have hS2 : S_card ^ 2 ≤ 9 * L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have := pow_le_pow_left₀ hS0 hS_le 2
    linarith
  have hK2 : K_val ^ 2 ≤ 4 * L ^ (2 * P_K) := by
    calc K_val ^ 2 ≤ (2 * L ^ P_K) ^ 2 := pow_le_pow_left₀ hK0.le hK_le 2
      _ = 4 * (L ^ P_K) ^ 2 := by ring
      _ = 4 * L ^ (2 * P_K) := by
        rw [← Real.rpow_natCast (L ^ P_K), ← Real.rpow_mul hLpos.le]; congr 2; ring
  have hpart_bnd : S_card ^ 2 * (5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) ≤
      (H : ℝ) / L ^ A := by
    have hLp : (L + 1) ^ (k_div ^ 4 + 4) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
      le_trans (pow_le_pow_right₀ (by linarith) hEk3) hLp1_Ek
    have h1 : S_card ^ 2 * (5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) ≤
        (9 * L ^ (2 : ℝ)) * (5 * L ^ C_β * (H : ℝ) * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) /
          L ^ (A + C_β + (E_k : ℝ) + 10)) := by
      refine mul_le_mul hS2 ?_ (by positivity) (by positivity)
      exact div_le_div₀ (by positivity) (by gcongr) (Real.rpow_pos_of_pos hLpos _) hsqrtK_ge
    have h45_le_L : 45 * (2 : ℝ) ^ E_k ≤ L := by
      have : 45 * (2 : ℝ) ^ E_k ≤ 180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
        have h1 : 45 * (2 : ℝ) ^ E_k ≤ 180 * (2 : ℝ) ^ E_k := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) E_k]
        calc 45 * (2 : ℝ) ^ E_k ≤ (180 * (2 : ℝ) ^ E_k) * 1 := by linarith
          _ ≤ (180 * (2 : ℝ) ^ E_k) * ((2 * k_div : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2kd_ge1 (by positivity)
      exact le_trans this h180_le_L
    have hpow : (45 * (2 : ℝ) ^ E_k) * L ^ (C_β + (E_k : ℝ) + 2) / L ^ (A + C_β + (E_k : ℝ) + 10) ≤
        1 / L ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul]
      calc (45 * (2 : ℝ) ^ E_k) * L ^ (C_β + (E_k : ℝ) + 2) * L ^ A
          ≤ L * L ^ (C_β + (E_k : ℝ) + 2) * L ^ A := by gcongr
        _ = L ^ (A + C_β + (E_k : ℝ) + 3) := by
            have : L * L ^ (C_β + (E_k : ℝ) + 2) * L ^ A =
                L ^ (1 : ℝ) * L ^ (C_β + (E_k : ℝ) + 2) * L ^ A := by rw [Real.rpow_one]
            rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        _ ≤ L ^ (A + C_β + (E_k : ℝ) + 10) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (9 * L ^ (2 : ℝ)) * (5 * L ^ C_β * (H : ℝ) * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) /
          L ^ (A + C_β + (E_k : ℝ) + 10)) =
        (H : ℝ) * ((45 * (2 : ℝ) ^ E_k) * L ^ (C_β + (E_k : ℝ) + 2) / L ^ (A + C_β + (E_k : ℝ) + 10)) := by
      have hm : L ^ (2 : ℝ) * L ^ C_β * L ^ (E_k : ℝ) = L ^ (C_β + (E_k : ℝ) + 2) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      rw [← hm]; ring
    calc S_card ^ 2 * (5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val)
        ≤ (H : ℝ) * ((45 * (2 : ℝ) ^ E_k) * L ^ (C_β + (E_k : ℝ) + 2) / L ^ (A + C_β + (E_k : ℝ) + 10)) :=
          h1.trans_eq h2
      _ ≤ (H : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow hHpos.le
      _ = (H : ℝ) / L ^ A := by ring
  have hpart_int : S_card ^ 2 * (K_val ^ 2 * B_int) ≤ F_K * (Real.sqrt C_Y + 1) * (H : ℝ) / L ^ A := by
    have hcoeff : S_card ^ 2 * K_val ^ 2 * Y_card ≤ 180 * L ^ (2 * P_K + 3) := by
      have h1 : S_card ^ 2 * K_val ^ 2 ≤ (9 * L ^ (2 : ℝ)) * (4 * L ^ (2 * P_K)) :=
        mul_le_mul hS2 hK2 (by positivity) (by positivity)
      have h2 : S_card ^ 2 * K_val ^ 2 * Y_card ≤ ((9 * L ^ (2 : ℝ)) * (4 * L ^ (2 * P_K))) * (5 * L) :=
        mul_le_mul h1 hY_le hY0 (by positivity)
      have h3 : ((9 * L ^ (2 : ℝ)) * (4 * L ^ (2 * P_K))) * (5 * L) = 180 * L ^ (2 * P_K + 3) := by
        have : L ^ (2 : ℝ) * L ^ (2 * P_K) * L ^ (1 : ℝ) = L ^ (2 * P_K + 3) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        rw [← this, Real.rpow_one]; ring
      exact h2.trans_eq h3
    have hterm1 : 180 * L ^ (2 * P_K + 3) *
          (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) ≤
        F_K * Real.sqrt C_Y * (H : ℝ) / L ^ A := by
      have hLp : (L + 1) ^ (k_div ^ 2) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) hEk1) hLp1_Ek
      have h180_2Ek : 180 * (2 : ℝ) ^ E_k ≤ L := by
        have : 180 * (2 : ℝ) ^ E_k ≤ 180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
          calc 180 * (2 : ℝ) ^ E_k = (180 * (2 : ℝ) ^ E_k) * 1 := (mul_one _).symm
            _ ≤ (180 * (2 : ℝ) ^ E_k) * ((2 * k_div : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h2kd_ge1 (by positivity)
        exact le_trans this h180_le_L
      have hpow : 180 * L ^ (2 * P_K + 3) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul]
        calc 180 * L ^ (2 * P_K + 3) * (L + 1) ^ (k_div ^ 2) * L ^ A
            ≤ 180 * L ^ (2 * P_K + 3) * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
          _ = (180 * (2 : ℝ) ^ E_k) * (L ^ (2 * P_K + 3) * L ^ (E_k : ℝ) * L ^ A) := by ring
          _ ≤ L * (L ^ (2 * P_K + 3) * L ^ (E_k : ℝ) * L ^ A) := by gcongr
          _ = L ^ (A + 2 * P_K + (E_k : ℝ) + 4) := by
              have : L * (L ^ (2 * P_K + 3) * L ^ (E_k : ℝ) * L ^ A) =
                  L ^ (1 : ℝ) * L ^ (2 * P_K + 3) * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]; ring
              rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
              congr 1; ring
          _ ≤ L ^ (A_Q / 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by simp only [A_Q]; linarith)
      calc 180 * L ^ (2 * P_K + 3) *
              (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2))
          = (F_K * Real.sqrt C_Y * (H : ℝ)) *
              (180 * L ^ (2 * P_K + 3) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) := by ring
        _ ≤ (F_K * Real.sqrt C_Y * (H : ℝ)) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = F_K * Real.sqrt C_Y * (H : ℝ) / L ^ A := by ring
    have hterm2 : 180 * L ^ (2 * P_K + 3) *
          (L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
            Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) ≤
        F_K * (H : ℝ) / L ^ A := by
      have hLp : (L + 1) ^ ((2 * k_div) ^ 2 + 2) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) hEk2) hLp1_Ek
      have hpow : 180 * L ^ (2 * P_K + 3) * L ^ C_β * ((2 * k_div : ℕ) : ℝ) ^ 2 *
            (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ hsqrt_pos (Real.rpow_pos_of_pos hLpos _), one_mul]
        calc 180 * L ^ (2 * P_K + 3) * L ^ C_β * ((2 * k_div : ℕ) : ℝ) ^ 2 *
              (L + 1) ^ ((2 * k_div) ^ 2 + 2) * L ^ A
            ≤ 180 * L ^ (2 * P_K + 3) * L ^ C_β * ((2 * k_div : ℕ) : ℝ) ^ 2 *
              ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
          _ = (180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2) *
              (L ^ (2 * P_K + 3) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by ring
          _ ≤ L * (L ^ (2 * P_K + 3) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by gcongr
          _ = L ^ (A + 2 * P_K + C_β + (E_k : ℝ) + 4) := by
              have : L * (L ^ (2 * P_K + 3) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A) =
                  L ^ (1 : ℝ) * L ^ (2 * P_K + 3) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]; ring
              rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
              congr 1; ring
          _ ≤ L ^ (A + 2 * P_K + C_β + (E_k : ℝ) + 15) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          _ ≤ Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := hsqrt_ge
      calc 180 * L ^ (2 * P_K + 3) *
              (L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
                Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ))
          = (F_K * (H : ℝ)) *
              (180 * L ^ (2 * P_K + 3) * L ^ C_β * ((2 * k_div : ℕ) : ℝ) ^ 2 *
                (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by ring
        _ ≤ (F_K * (H : ℝ)) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = F_K * (H : ℝ) / L ^ A := by ring
    calc S_card ^ 2 * (K_val ^ 2 * B_int)
        = (S_card ^ 2 * K_val ^ 2 * Y_card) *
            (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
             L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
               Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by simp only [B_int]; ring
      _ ≤ (180 * L ^ (2 * P_K + 3)) *
            (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
             L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
               Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 180 * L ^ (2 * P_K + 3) *
            (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) +
          180 * L ^ (2 * P_K + 3) *
            (L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
              Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by ring
      _ ≤ F_K * Real.sqrt C_Y * (H : ℝ) / L ^ A + F_K * (H : ℝ) / L ^ A := add_le_add hterm1 hterm2
      _ = F_K * (Real.sqrt C_Y + 1) * (H : ℝ) / L ^ A := by ring
  have hdistrib : S_card ^ 2 * (K_val ^ 2 * B_int +
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) =
      S_card ^ 2 * (K_val ^ 2 * B_int) +
      S_card ^ 2 * (5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) := by ring
  have hsum_tot : F_K * (Real.sqrt C_Y + 1) * (H : ℝ) / L ^ A + (H : ℝ) / L ^ A =
      (F_K * (Real.sqrt C_Y + 1) + 1) * (H : ℝ) / L ^ A := by ring
  linarith [hdistrib, hpart_int, hpart_bnd, hsum_tot]

open Classical in
private lemma typeII_steps12_err_gen {k_div H X W : ℕ} {ε C_β A : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H) (hCβ : 0 < C_β) (hA : 0 < A)
    (hLbase : max 10000 (180 * (2 : ℝ) ^ (2 * (4 * k_div ^ 4 + 10) + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) ≤
      Real.log (H : ℝ))
    (hLz : (Real.log (H : ℝ)) ^ (2 * A + 2 * C_β + 2 * ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 3) ≤
      Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)))
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hsqrt_floor_ge : (Real.log (H : ℝ)) ^ (A + 2 * (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) +
      C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 15) ≤
      Real.sqrt (⌊Real.exp ((Real.log (H : ℝ)) ^ (ε / 8))⌋₊ : ℝ))
    (J : Finset ℕ) {b f_u : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let noActiveSq : ℕ → Prop := fun u =>
      ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    let P_m : ℕ → Prop := fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H
    let P_u : ℕ → Prop := fun u => patBlock ε H J u ∧ noActiveSq u
    let S_orig : ℝ :=
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
    let S_cop : ℝ :=
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
    let S_clean : ℝ :=
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_u (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
    |S_orig - S_cop| ≤ (H : ℝ) / L ^ A ∧ |S_cop - S_clean| ≤ (H : ℝ) / L ^ A := by
  classical
  intro L z noActiveSq P_m P_u S_orig S_cop S_clean
  let E_k : ℕ := 4 * k_div ^ 4 + 10
  let P_K : ℝ := 2 * (A + C_β + (E_k : ℝ) + 10)
  let P_sq : ℝ := A + 2 * P_K + C_β + (E_k : ℝ) + 15
  have hL10000 : (10000 : ℝ) ≤ L := le_trans (le_max_left _ _) hLbase
  have hLconst : 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤ L :=
    le_trans (le_max_right _ _) hLbase
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hsqrt_pos : 0 < Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hsqrt_floor_ge
  have hLp1_Ek : (L + 1) ^ E_k ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) := by
    rw [Real.rpow_natCast]
    calc (L + 1) ^ E_k ≤ (2 * L) ^ E_k := pow_le_pow_left₀ (by linarith) (by linarith) E_k
      _ = (2 : ℝ) ^ E_k * L ^ E_k := mul_pow 2 L E_k
  have hk2_le_k4 : k_div ^ 2 ≤ k_div ^ 4 := by
    have h1 : k_div ^ 2 ≤ k_div ^ 2 * k_div ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    calc k_div ^ 2 ≤ k_div ^ 2 * k_div ^ 2 := h1
      _ = k_div ^ 4 := by ring
  have h2kd_ge1 : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k_div)
    nlinarith
  have h2Ek_le : (2 : ℝ) ^ E_k ≤ (2 : ℝ) ^ (2 * E_k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · have hdiff_eq : S_orig - S_cop =
        ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r) := by
      have hsplit : S_orig = S_cop +
          ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r) := by
        simp only [S_orig, S_cop, P_m]
        rw [← Finset.sum_filter_add_sum_filter_not
          ((Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))) (fun m => Nat.Coprime m H)]
        congr 1 <;> refine Finset.sum_congr ?_ fun _ _ => rfl <;> (ext m; simp [and_assoc])
      linarith
    rw [hdiff_eq]
    have htail := coprime_H_rough_strip_tail_gen (k_div := k_div) (U := W ^ 2) hkd hH hXH b hb (patBlock ε H J) f_u hf_u
    have hzpos : 0 < z := Real.exp_pos _
    have hsq_le : (2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A) ^ 2 ≤ z := by
      have hLp : (L + 1) ^ (k_div ^ 4 + 4) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) (by simp only [E_k]; omega)) hLp1_Ek
      have h2const : (2 : ℝ) ^ (2 * E_k + 2) ≤ L := by
        have h1 : (2 : ℝ) ^ (2 * E_k + 2) ≤ 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
          have : (2 : ℝ) ^ (2 * E_k + 2) ≤ 180 * (2 : ℝ) ^ (2 * E_k + 2) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * E_k + 2)]
          calc (2 : ℝ) ^ (2 * E_k + 2) ≤ (180 * (2 : ℝ) ^ (2 * E_k + 2)) * 1 := by linarith
            _ ≤ (180 * (2 : ℝ) ^ (2 * E_k + 2)) * ((2 * k_div : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h2kd_ge1 (by positivity)
        exact le_trans h1 hLconst
      have hbase : 2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A ≤
          (2 : ℝ) ^ (E_k + 1) * L ^ (A + C_β + (E_k : ℝ) + 1) := by
        have hm : L ^ C_β * L * L ^ (E_k : ℝ) * L ^ A = L ^ (A + C_β + (E_k : ℝ) + 1) := by
          have : L ^ C_β * L * L ^ (E_k : ℝ) * L ^ A =
              L ^ C_β * L ^ (1 : ℝ) * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]
          rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        calc 2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A
            ≤ 2 * L ^ C_β * L * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
          _ = (2 * (2 : ℝ) ^ E_k) * (L ^ C_β * L * L ^ (E_k : ℝ) * L ^ A) := by ring
          _ = (2 : ℝ) ^ (E_k + 1) * L ^ (A + C_β + (E_k : ℝ) + 1) := by rw [hm, ← pow_succ']
      calc (2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A) ^ 2
          ≤ ((2 : ℝ) ^ (E_k + 1) * L ^ (A + C_β + (E_k : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hbase 2
        _ = (2 : ℝ) ^ (2 * E_k + 2) * L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 2) := by
            rw [mul_pow, ← pow_mul, show (E_k + 1) * 2 = 2 * E_k + 2 by ring,
              ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLpos.le]
            congr 2; ring
        _ ≤ L * L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 2) := by gcongr
        _ = L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 3) := by
            have : L * L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 2) =
                L ^ (1 : ℝ) * L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 2) := by rw [Real.rpow_one]
            rw [this, ← Real.rpow_add hLpos]; congr 1; ring
        _ ≤ z := hLz
    have hdiv : 2 * L ^ C_β * (H : ℝ) * L * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt z ≤ (H : ℝ) / L ^ A := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hzpos) (Real.rpow_pos_of_pos hLpos A)]
      have hrt : 2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A ≤ Real.sqrt z := by
        have := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity)] at this
      calc 2 * L ^ C_β * (H : ℝ) * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A
          = (H : ℝ) * (2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A) := by ring
        _ ≤ (H : ℝ) * Real.sqrt z := mul_le_mul_of_nonneg_left hrt hHpos.le
    exact le_trans htail hdiv
  · have hcomb := typeII_step2_active_sq_err_gen (k_div := k_div) (W := W) hkd hH hXH hexp_ge2
      (P_m := P_m) (P_pat := patBlock ε H J) hb hf_u
    have hkill : L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) ≤ (H : ℝ) / L ^ A := by
      rw [div_le_div_iff₀ hsqrt_pos (Real.rpow_pos_of_pos hLpos A)]
      have hLp : (L + 1) ^ (k_div ^ 2 + 2) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) (by simp only [E_k]; omega)) hLp1_Ek
      have hconst : (k_div : ℝ) ^ 2 * (2 : ℝ) ^ E_k ≤ L := by
        have hk2 : (k_div : ℝ) ^ 2 ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 := by
          have : (k_div : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) := by exact_mod_cast (by omega : k_div ≤ 2 * k_div)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
        have h1 : (k_div : ℝ) ^ 2 * (2 : ℝ) ^ E_k ≤
            180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
          calc (k_div : ℝ) ^ 2 * (2 : ℝ) ^ E_k
              ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * E_k + 2) :=
                mul_le_mul hk2 h2Ek_le (by positivity) (by positivity)
            _ = 1 * ((2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) := by ring
            _ ≤ 180 * ((2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by ring
        exact le_trans h1 hLconst
      have hpoly : L ^ C_β * (k_div : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 2 + 2) * L ^ A ≤ L ^ P_sq := by
        calc L ^ C_β * (k_div : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 2 + 2) * L ^ A
            ≤ L ^ C_β * (k_div : ℝ) ^ 2 * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
          _ = ((k_div : ℝ) ^ 2 * (2 : ℝ) ^ E_k) * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by ring
          _ ≤ L * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by gcongr
          _ = L ^ (A + C_β + (E_k : ℝ) + 1) := by
              have : L * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) =
                  L ^ (1 : ℝ) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]; ring
              rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
          _ ≤ L ^ P_sq := Real.rpow_le_rpow_of_exponent_le hL1 (by simp only [P_sq, P_K]; linarith)
      calc L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) * L ^ A
          = (H : ℝ) * (L ^ C_β * (k_div : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 2 + 2) * L ^ A) := by ring
        _ ≤ (H : ℝ) * L ^ P_sq := mul_le_mul_of_nonneg_left hpoly hHpos.le
        _ ≤ (H : ℝ) * Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_floor_ge hHpos.le
    have hcomb' : |S_cop - S_clean| ≤
        L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
      refine le_trans (le_of_eq ?_) hcomb
      congr 1
      dsimp only [S_cop, S_clean, P_u, noActiveSq]
      congr 1
      · refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
          Finset.sum_congr (by ext r; simp only [Finset.mem_filter]) fun _ _ => rfl
      · refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
          Finset.sum_congr (by ext r; simp only [Finset.mem_filter]; exact Iff.rfl) fun _ _ => rfl
    exact le_trans hcomb' hkill

open Classical in
private lemma typeII_dyadic_combine_gen {k_div H X K : ℕ} {ε C_β A C_Y : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K)
    (hCβ : 0 < C_β) (hA : 0 < A) (hCY : 0 ≤ C_Y)
    (hLbase : max 10000 (180 * (2 : ℝ) ^ (2 * (4 * k_div ^ 4 + 10) + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) ≤
      Real.log (H : ℝ))
    (hLz : (Real.log (H : ℝ)) ^ (2 * A + 2 * C_β + 2 * ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 3) ≤
      Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)))
    (hLe1 : (Real.log (H : ℝ)) ^ (2 * (A + 2 * (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) +
      C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 15) + 2) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hL100 : (Real.log (H : ℝ)) ^ (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10) + 1) ≤
      Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2)))
    {η : ℝ → ℝ}
    (hη_supp : ∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0)
    (hη_range : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hη_part : ∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x < (2 : ℝ) ^ (N + 1) →
      ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) = 1)
    {J Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K)
    {b f_u f_q : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ))
    (hf_q_abs : ∀ q, |f_q q| ≤ (k_div : ℝ) ^ K * (tauK k_div q : ℝ)) :
    let L := Real.log (H : ℝ)
    let E_k : ℕ := 4 * k_div ^ 4 + 10
    let P_K : ℝ := 2 * (A + C_β + (E_k : ℝ) + 10)
    let A_Q : ℝ := 2 * (A + 2 * P_K + (E_k : ℝ) + 10)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isActiveProd := fun a : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    (∀ u, 1 ≤ u → patBlock ε H J u → noActiveSq u →
      f_u u = ∑ a ∈ u.divisors.filter isActiveProd, f_q (u / a)) →
    (∀ u, 1 ≤ u → ¬ patBlock ε H J u → noActiveSq u →
      ∀ a ∈ u.divisors.filter isActiveProd, f_q (u / a) = 0) →
    (∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
      (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
      M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
      N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
      M₂ * N₂ < H →
      1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
      (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
      (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
      ∑ q ∈ Finset.Icc 1 H,
        ‖∑ a ∈ (Finset.Icc Y (4 * Y)).filter isActiveProd,
          ∑ m ∈ (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
            ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => H - m * n = a * q),
              ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
        C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) →
    |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| ≤
      ((k_div : ℝ) ^ K * (Real.sqrt C_Y + 1) + 4) * (H : ℝ) / L ^ A := by
  intro L E_k P_K A_Q z W inInt isActiveProd noActiveSq hramare_pos hramare_neg hSY_all
  have hL10000 : (10000 : ℝ) ≤ L := le_trans (le_max_left _ _) hLbase
  have hLconst : 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤ L :=
    le_trans (le_max_right _ _) hLbase
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let K_sub : ℕ := Nat.ceil (L ^ P_K)
  obtain ⟨hW_ge1, hW2_lt_H, hW2_ge, hK1, hK_ge_rpow, hK_le_2rpow, hK_le_H100,
    h16K_le_exp, hexp_ge2, hsqrt_floor_ge, hexp_lt⟩ :=
    typeII_threshold_bounds_gk (k_div := k_div) hH hε0 hε1 hCβ hA hL10000 hLe1 hL100
  have hKpos : (0 : ℝ) < (K_sub : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK1
  have hsqrt_pos : 0 < Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hsqrt_floor_ge
  have hLp1_Ek : (L + 1) ^ E_k ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) := by
    rw [Real.rpow_natCast]
    calc (L + 1) ^ E_k ≤ (2 * L) ^ E_k := pow_le_pow_left₀ (by linarith) (by linarith) E_k
      _ = (2 : ℝ) ^ E_k * L ^ E_k := mul_pow 2 L E_k
  have h2kd_ge1 : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k_div)
    nlinarith
  have h2Ek_le : (2 : ℝ) ^ E_k ≤ (2 : ℝ) ^ (2 * E_k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  let P_m : ℕ → Prop := fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H
  let P_u : ℕ → Prop := fun u => patBlock ε H J u ∧ noActiveSq u
  let S_orig : ℝ :=
    ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
  let S_cop : ℝ :=
    ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
  let S_clean : ℝ :=
    ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_u (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
  obtain ⟨hstep1, hstep2⟩ := typeII_steps12_err_gen (k_div := k_div) (W := W)
    hkd hH hXH hCβ hA hLbase hLz hexp_ge2 hsqrt_floor_ge J hb hf_u
  -- Step 3: Dyadic partition + K_sub decomposition
  let S_dyad := Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H)
  have hSdyad_card : (S_dyad.card : ℝ) ≤ 3 * L := by
    have h1 : S_dyad.card ≤ Nat.log 2 H + 1 := by rw [Nat.card_Icc]; omega
    have h2 : (Nat.log 2 H : ℝ) * Real.log 2 ≤ L := by
      have hp : ((2 ^ Nat.log 2 H : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hp
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      exact hlog
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_le : (Nat.log 2 H : ℝ) ≤ 2 * L := by
      have hmul : (Nat.log 2 H : ℝ) * (0.69 : ℝ) ≤ (Nat.log 2 H : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
      linarith
    have h1R : (S_dyad.card : ℝ) ≤ (Nat.log 2 H : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hSclean_dyad :
      S_clean = ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        ∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun r => m * r < X ∧ P_u (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r) := by
    let F := fun m r : ℕ =>
      if P_m m ∧ m * r < X ∧ P_u (H - m * r) then
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
      else 0
    have hL_eq : S_clean = ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ r ∈ Finset.Ioo (W ^ 2) H, F m r := by
      simp only [S_clean]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hPm
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hPm' : P_m m := hPm
        simp only [F, hPm', true_and]
      · symm
        refine Finset.sum_eq_zero fun r _ => ?_
        have hPm' : ¬ P_m m := hPm
        simp only [F, hPm', false_and, ↓reduceIte]
    rw [hL_eq, dyadic_partition_Ioo hW_ge1 hW2_lt_H]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner : ∀ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
        ∑ r ∈ Finset.Ioo (W ^ 2) H, F m r =
        ∑ t ∈ S_dyad, ∑ r ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)), F m r :=
      fun m _ => dyadic_partition_Ioo hW_ge1 hW2_lt_H (F m)
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hPm
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hPm' : P_m m := hPm
      simp only [F, hPm', true_and]
    · refine Finset.sum_eq_zero fun r _ => ?_
      have hPm' : ¬ P_m m := hPm
      simp only [F, hPm', false_and, ↓reduceIte]
  let Y_set := (Finset.range (Nat.ceil (4 * L) + 1)).filter (fun t =>
    Real.exp (L ^ (ε / 8)) / 4 ≤ ((2 ^ t : ℕ) : ℝ) ∧
      ((2 ^ t : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)))
  have hYset_card : (Y_set.card : ℝ) ≤ 5 * L := by
    have h1 : Y_set.card ≤ Nat.ceil (4 * L) + 1 :=
      le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    have h2 : (Y_set.card : ℝ) ≤ (Nat.ceil (4 * L) : ℝ) + 1 := by exact_mod_cast h1
    have h3 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 4 * L)
    linarith
  let B_int : ℝ :=
    (Y_set.card : ℝ) *
      ((k_div : ℝ) ^ K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
       L ^ C_β * (k_div : ℝ) ^ K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
         (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ))
  have hBint_nonneg : 0 ≤ B_int := by
    refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_)
    · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (Real.sqrt_nonneg _)) hHpos.le) (pow_nonneg (by linarith) _)) (Real.rpow_pos_of_pos hLpos _).le
    · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_pos_of_pos hLpos _).le (pow_nonneg (Nat.cast_nonneg _) _))
        (sq_nonneg _)) hHpos.le) (pow_nonneg (by linarith) _)) hsqrt_pos.le
  have hSclean_split :
      |S_clean| ≤
        (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
          if 4 * 2 ^ s * 2 ^ t * K_sub ≤ H then
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < X ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
          else 0) +
        (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
          if H < 4 * 2 ^ s * 2 ^ t * K_sub then
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < X ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
          else 0) := by
    rw [hSclean_dyad]
    calc |∑ s ∈ S_dyad, ∑ t ∈ S_dyad, _|
        ≤ ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < X ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hle : 4 * 2 ^ s * 2 ^ t * K_sub ≤ H
          · have hnot : ¬ H < 4 * 2 ^ s * 2 ^ t * K_sub := by omega
            simp only [hle, hnot, ↓reduceIte, add_zero]
          · have hgt : H < 4 * 2 ^ s * 2 ^ t * K_sub := by omega
            simp only [hle, hgt, ↓reduceIte, zero_add]
  have hsmall_bound :
      (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        if 4 * 2 ^ s * 2 ^ t * K_sub ≤ H then
          |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
            ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                (fun r => m * r < X ∧ P_u (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
        else 0) ≤ (H : ℝ) / L ^ A := by
    have hsb := small_dyadic_boxes_bound_gen (k_div := k_div) (W := W) (K_sub := K_sub) hkd hH hXH
      hW_ge1 hW2_lt_H hK1 (P_m := P_m) (P_mn := fun m r => P_u (H - m * r)) hb hf_u
    refine le_trans (le_of_eq ?_) (le_trans hsb ?_)
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      by_cases h : 4 * 2 ^ s * 2 ^ t * K_sub ≤ H
      · simp only [h, ↓reduceIte]
        congr 1
        refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
          Finset.sum_congr (by ext r; simp only [Finset.mem_filter]) fun _ _ => rfl
      · simp only [h, ↓reduceIte]
    have hsqrtK_ge : L ^ (A + C_β + (E_k : ℝ) + 10) ≤ Real.sqrt (K_sub : ℝ) := by
      have h1 : (L ^ (A + C_β + (E_k : ℝ) + 10)) ^ 2 = L ^ P_K := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; simp only [P_K]; ring
      have h2 := Real.sqrt_le_sqrt (le_trans (le_of_eq h1) hK_ge_rpow)
      rwa [Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le] at h2
    have h2Ek_L : (2 : ℝ) ^ E_k ≤ L := by
      have h1 : (2 : ℝ) ^ E_k ≤ 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
        calc (2 : ℝ) ^ E_k ≤ (2 : ℝ) ^ (2 * E_k + 2) := h2Ek_le
          _ = 1 * (2 : ℝ) ^ (2 * E_k + 2) * 1 := by ring
          _ ≤ 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) h2kd_ge1 zero_le_one (by positivity)
      exact le_trans h1 hLconst
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hKpos) (Real.rpow_pos_of_pos hLpos A)]
    have hLp : (L + 1) ^ (k_div ^ 4 + 6) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
      le_trans (pow_le_pow_right₀ (by linarith) (by simp only [E_k]; omega)) hLp1_Ek
    have h1 : L ^ C_β * (L + 1) ^ (k_div ^ 4 + 6) * L ^ A ≤ Real.sqrt (K_sub : ℝ) := by
      calc L ^ C_β * (L + 1) ^ (k_div ^ 4 + 6) * L ^ A
          ≤ L ^ C_β * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
        _ = (2 : ℝ) ^ E_k * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by ring
        _ ≤ L * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by gcongr
        _ = L ^ (A + C_β + (E_k : ℝ) + 1) := by
            have : L * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) =
                L ^ (1 : ℝ) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]; ring
            rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        _ ≤ L ^ (A + C_β + (E_k : ℝ) + 10) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ ≤ Real.sqrt (K_sub : ℝ) := hsqrtK_ge
    calc L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 6) * L ^ A
        = (H : ℝ) * (L ^ C_β * (L + 1) ^ (k_div ^ 4 + 6) * L ^ A) := by ring
      _ ≤ (H : ℝ) * Real.sqrt (K_sub : ℝ) := mul_le_mul_of_nonneg_left h1 hHpos.le
  have hpow_ge_H100 : ∀ s ∈ S_dyad, (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 ^ s : ℕ) : ℝ) := by
    intro s hs
    have hs_ge : Nat.log 2 (W ^ 2) ≤ s := (Finset.mem_Icc.mp hs).1
    have hlt : W ^ 2 < 2 ^ (s + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W ^ 2)
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hs_ge))
    have h2 : ((W ^ 2 : ℕ) : ℝ) ≤ ((2 * 2 ^ s : ℕ) : ℝ) := by
      rw [← pow_succ']; exact_mod_cast hlt.le
    push_cast at h2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith [hW2_ge]
  have hlarge_per : ∀ s ∈ S_dyad, ∀ t ∈ S_dyad,
      (if H < 4 * 2 ^ s * 2 ^ t * K_sub then
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun r => m * r < X ∧ P_u (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
      else 0) ≤ (K_sub : ℝ) ^ 2 * B_int +
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ) := by
    intro s hs t ht
    split_ifs with hlarge
    · have hM_H100 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 ^ s : ℕ) : ℝ) := hpow_ge_H100 s hs
      have hN_H100 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 ^ t : ℕ) : ℝ) := hpow_ge_H100 t ht
      have hKM : K_sub ≤ 2 ^ s := by exact_mod_cast le_trans hK_le_H100 hM_H100
      have hKN : K_sub ≤ 2 ^ t := by exact_mod_cast le_trans hK_le_H100 hN_H100
      have hinner_box := large_dyadic_box_bound_gen (k_div := k_div) (H := H) (X := X) (M := 2 ^ s) (N₀ := 2 ^ t)
        (lo_M := max (2 ^ s) (W ^ 2)) (hi_M := min (2 * 2 ^ s) (H - 1))
        (lo_N := max (2 ^ t) (W ^ 2)) (hi_N := min (2 * 2 ^ t) (H - 1))
        (K_sub := K_sub) (C_β := C_β) (B_int := B_int) (P_m := P_m) (P_u := P_u)
        hkd hH hXH hK1 hKM hKN (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _)
        hBint_nonneg hb hf_u (fun M₁ M₂ N₁ N₂ hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2 => by
          have hMN_le : 2 ^ s * 2 ^ t ≤ M₂ * N₂ :=
            Nat.mul_le_mul (le_trans hMM1 hM12.le) (le_trans hNN1 hN12.le)
          have hSY_box : ∀ tY ∈ Y_set,
              let Y := 2 ^ tY
              let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
              ∑ q ∈ Finset.Icc 1 H,
                ‖∑ a ∈ A_Y,
                  ∑ m ∈ (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
                    ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => H - m * n = a * q),
                      ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
                C_Y * (((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) * (Y : ℝ) / L ^ A_Q := by
            intro tY htY
            rcases (Finset.mem_filter.mp htY).2 with ⟨hY_lo, hY_hi⟩
            have hY1 : 1 ≤ 2 ^ tY := Nat.one_le_pow tY 2 (by decide)
            have hH_le_YMN : (H : ℝ) ≤ ((2 ^ tY : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) := by
              have h4K : 4 * (K_sub : ℝ) ≤ ((2 ^ tY : ℕ) : ℝ) := by linarith [h16K_le_exp, hY_lo]
              have hhl : (H : ℝ) ≤ 4 * ((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) * (K_sub : ℝ) := by
                exact_mod_cast hlarge.le
              calc (H : ℝ) ≤ 4 * (K_sub : ℝ) * (((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) := by linarith
                _ ≤ ((2 ^ tY : ℕ) : ℝ) * (((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_right h4K (by positivity)
                _ = ((2 ^ tY : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) := by ring
            exact hSY_all (2 ^ s) (2 ^ t) M₁ M₂ N₁ N₂ (2 ^ tY)
              hM_H100 hN_H100 hMM1 hM12.le hM2 hNN1 hN12.le hN2 hM2N2 hY1 hY_lo hY_hi hH_le_YMN
          have hram := ramare_box_bound_gen (k_div := k_div) (M := 2 ^ s) (N₀ := 2 ^ t) (M₁ := M₁) (M₂ := M₂)
            (N₁ := N₁) (N₂ := N₂) (A_Q := A_Q) (C_Y := C_Y)
            hkd hH hε0 hε1 hK hCY hMN_le hM2N2 hJp
            hη_supp hη_range hη_part hb hf_q_abs hexp_ge2 hexp_lt hramare_pos hramare_neg hSY_box
          refine le_trans (le_of_eq ?_) hram
          congr 1
          refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter, P_m]; exact Iff.rfl) fun m _ =>
            Finset.sum_congr rfl fun n _ => ite_congr (propext Iff.rfl) (fun _ => rfl) (fun _ => rfl))
      refine le_trans (le_of_eq ?_) hinner_box
      congr 1
      refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
        Finset.sum_congr (by ext r; simp only [Finset.mem_filter]) fun _ _ => rfl
    · exact add_nonneg (mul_nonneg (sq_nonneg _) hBint_nonneg) (by positivity)
  have hlarge_bound :
      (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        if H < 4 * 2 ^ s * 2 ^ t * K_sub then
          |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
            ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                (fun r => m * r < X ∧ P_u (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
        else 0) ≤ ((k_div : ℝ) ^ K * (Real.sqrt C_Y + 1) + 1) * (H : ℝ) / L ^ A := by
    have hsum1 :
        ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
          (if H < 4 * 2 ^ s * 2 ^ t * K_sub then
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < X ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
          else 0) ≤
        (S_dyad.card : ℝ) ^ 2 * ((K_sub : ℝ) ^ 2 * B_int +
          5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ)) := by
      calc ∑ s ∈ S_dyad, ∑ t ∈ S_dyad, _
          ≤ ∑ _s ∈ S_dyad, ∑ _t ∈ S_dyad, ((K_sub : ℝ) ^ 2 * B_int +
              5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ)) :=
            Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hlarge_per s hs t ht
        _ = (S_dyad.card : ℝ) ^ 2 * ((K_sub : ℝ) ^ 2 * B_int +
              5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]; ring
    have halg := typeII_large_algebra_gk (k_div := k_div) (K := K) (ε := ε) (C_β := C_β) (A := A) (C_Y := C_Y)
      hkd hH hCY (Nat.cast_nonneg S_dyad.card) hKpos (Nat.cast_nonneg Y_set.card)
      hLbase hSdyad_card hK_ge_rpow hK_le_2rpow hYset_card hsqrt_floor_ge
    exact le_trans hsum1 halg
  have hSorig_le : |S_orig| ≤ |S_orig - S_cop| + |S_cop - S_clean| + |S_clean| := by
    have h1 := abs_add_le (S_orig - S_cop) S_cop
    rw [sub_add_cancel] at h1
    have h2 := abs_add_le (S_cop - S_clean) S_clean
    rw [sub_add_cancel] at h2
    linarith
  have htot :
      (H : ℝ) / L ^ A + (H : ℝ) / L ^ A +
        ((H : ℝ) / L ^ A + ((k_div : ℝ) ^ K * (Real.sqrt C_Y + 1) + 1) * (H : ℝ) / L ^ A) =
      ((k_div : ℝ) ^ K * (Real.sqrt C_Y + 1) + 4) * (H : ℝ) / L ^ A := by ring
  linarith [hSorig_le, hstep1, hstep2, hSclean_split, hsmall_bound, hlarge_bound, htot]



/-! ## Section 4C: Unified Pigeonhole Ramare Identity, U-Slicing & Reflected Type II Bound for `gMid` -/

private def smallestK (k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun j => (S.filter (· < j)).card < k)

private lemma smallestK_subset (k : ℕ) (S : Finset ℕ) : smallestK k S ⊆ S :=
  Finset.filter_subset _ _

private lemma smallestK_card (k : ℕ) (S : Finset ℕ) (hk : k ≤ S.card) :
    (smallestK k S).card = k := by
  induction hn : S.card generalizing S with
  | zero =>
    have : k = 0 := by omega
    subst this
    have hS : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS; simp [smallestK]
  | succ n ih =>
    by_cases hkeq : k = n + 1
    · subst hkeq
      have heq : smallestK (n + 1) S = S := by
        ext j; simp only [smallestK, Finset.mem_filter, and_iff_left_iff_imp]
        intro hj
        have hss : S.filter (· < j) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
          have : j ∈ S.filter (· < j) := he.symm ▸ hj
          exact lt_irrefl j (Finset.mem_filter.mp this).2
        have hlt := Finset.card_lt_card hss
        omega
      rw [heq, hn]
    · have hk_le : k ≤ n := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.max' hSne
      have hmS : m ∈ S := Finset.max'_mem S hSne
      set S' := S.erase m
      have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem hmS, hn]; omega
      have hlt_m : ∀ j ∈ S', j < m := fun j hj => by
        rcases Finset.mem_erase.mp hj with ⟨hne, hjS⟩
        exact lt_of_le_of_ne (Finset.le_max' S j hjS) hne
      have heq : smallestK k S = smallestK k S' := by
        ext j
        simp only [smallestK, Finset.mem_filter]
        constructor
        · rintro ⟨hjS, hcard⟩
          have hne : j ≠ m := by
            intro hjm
            subst hjm
            have hfm : S.filter (· < m) = S' := by
              ext x; simp only [S', Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hxS, hxm⟩; exact ⟨ne_of_lt hxm, hxS⟩
              · rintro ⟨hne, hxS⟩; exact ⟨hxS, lt_of_le_of_ne (Finset.le_max' S x hxS) hne⟩
            rw [hfm, hS'card] at hcard
            omega
          have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hne, hjS⟩
          have hfeq : S'.filter (· < j) = S.filter (· < j) := by
            ext x; simp only [S', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hxS⟩, hxj⟩; exact ⟨hxS, hxj⟩
            · rintro ⟨hxS, hxj⟩
              have hxm : x ≠ m := ne_of_lt (lt_trans hxj (hlt_m j hjS'))
              exact ⟨⟨hxm, hxS⟩, hxj⟩
          rw [hfeq]; exact ⟨hjS', hcard⟩
        · rintro ⟨hjS', hcard⟩
          have hjS : j ∈ S := Finset.mem_of_mem_erase hjS'
          have hfeq : S.filter (· < j) = S'.filter (· < j) := by
            ext x; simp only [S', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hxS, hxj⟩
              have hxm : x ≠ m := ne_of_lt (lt_trans hxj (hlt_m j hjS'))
              exact ⟨⟨hxm, hxS⟩, hxj⟩
            · rintro ⟨⟨_, hxS⟩, hxj⟩; exact ⟨hxS, hxj⟩
          rw [hfeq]; exact ⟨hjS, hcard⟩
      rw [heq]
      exact ih S' (hS'card.symm ▸ hk_le) hS'card

private lemma u_slice_partition_Ioc {H Y_u K_U : ℕ} (hH : 4 ≤ H) (hYu : Y_u ≤ H - 1) (hKU : 1 ≤ K_U)
    (f : ℕ → ℝ) :
    let step_U := H / K_U + 1
    let U_pt := fun i : ℕ => min (H - 1) (Y_u + i * step_U)
    ∑ u ∈ Finset.Ioc Y_u (H - 1), f u =
      ∑ i ∈ Finset.range K_U, ∑ u ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)), f u := by
  intro step_U U_pt
  have hprefix : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ∑ u ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)), f u =
        ∑ u ∈ Finset.Ioc Y_u (U_pt n), f u := by
    intro n
    induction n with
    | zero =>
      have h0 : U_pt 0 = Y_u := by simp only [U_pt, zero_mul, add_zero]; omega
      rw [Finset.range_zero, Finset.sum_empty, h0, Finset.Ioc_self, Finset.sum_empty]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hm_ge : Y_u ≤ U_pt m := le_min hYu (Nat.le_add_right Y_u _)
      have hm_le : U_pt m ≤ U_pt (m + 1) :=
        min_le_min le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right step_U (Nat.le_succ m)) Y_u)
      have hunion : Finset.Ioc Y_u (U_pt (m + 1)) = Finset.Ioc Y_u (U_pt m) ∪ Finset.Ioc (U_pt m) (U_pt (m + 1)) := by
        ext u; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ioc Y_u (U_pt m)) (Finset.Ioc (U_pt m) (U_pt (m + 1))) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hunion, Finset.sum_union hdisj]
  rw [hprefix K_U]
  have htop : U_pt K_U = H - 1 := by
    simp only [U_pt, step_U]
    have hmul : H ≤ K_U * (H / K_U + 1) := by
      have hdm := Nat.div_add_mod H K_U
      have hmod : H % K_U < K_U := Nat.mod_lt H (by omega)
      nlinarith
    omega
  rw [htop]

open Classical in
private noncomputable def B_hit (ε : ℝ) (H : ℕ) (J' : Finset ℕ) (n : ℕ) : Finset ℕ :=
  J'.filter (fun j => hitBlock ε H j n)

open Classical in
private lemma B_hit_subset (ε : ℝ) (H : ℕ) (J' : Finset ℕ) (n : ℕ) :
    B_hit ε H J' n ⊆ J' :=
  Finset.filter_subset _ _

open Classical in
private lemma hitBlock_of_patBlock {ε : ℝ} {H : ℕ} {J : Finset ℕ} {u j : ℕ}
    (hpat : patBlock ε H J u) (hj : j ∈ J) : hitBlock ε H j u := by
  unfold patBlock at hpat
  dsimp only at hpat
  set B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  have hsub : ((Finset.range B).filter (fun j' => hitBlock ε H j' u)).filter
      (fun j' => (((Finset.range B).filter (fun j' => hitBlock ε H j' u)).filter (· < j')).card < J.card) ⊆
      (Finset.range B).filter (fun j' => hitBlock ε H j' u) := Finset.filter_subset _ _
  exact (Finset.mem_filter.mp (hsub (by rwa [hpat]))).2

open Classical in
private lemma B_hit_union_div {ε : ℝ} {H : ℕ} {J J' : Finset ℕ} {u d : ℕ}
    (hJ'sub : J' ⊆ J) (hpat : patBlock ε H J u) (hd : d ∈ u.divisors) :
    B_hit ε H J' d ∪ B_hit ε H J' (u / d) = J' := by
  have hdvd : d ∣ u := (Nat.mem_divisors.mp hd).1
  have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdvd
  ext j
  simp only [B_hit, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  · intro hj
    have hhit : hitBlock ε H j u := hitBlock_of_patBlock hpat (hJ'sub hj)
    rcases hhit with ⟨p, hpr, hpH, hlo, hhi, hpu⟩
    rw [← hmul] at hpu
    rcases hpr.dvd_mul.mp hpu with hpd | hpud
    · exact Or.inl ⟨hj, p, hpr, hpH, hlo, hhi, hpd⟩
    · exact Or.inr ⟨hj, p, hpr, hpH, hlo, hhi, hpud⟩

open Classical in
private lemma B_hit_mul_activeProd {H K₀ : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK₀ : 1 ≤ K₀) {J' J₀ : Finset ℕ}
    (hJ₀ : J₀ ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K₀)
    (hJ₀sub : J₀ ⊆ J') {a m : ℕ} :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isActiveProd := fun x : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ J₀, inInt j (f j)) ∧ x = ∏ j ∈ J₀, f j
    isActiveProd a →
      B_hit ε H J' (a * m) = J₀ ∪ B_hit ε H J' m := by
  classical
  intro L inInt isActiveProd ha
  obtain ⟨f, hf, ha_eq⟩ := ha
  obtain ⟨_, _, _, hpa, _, _⟩ := activeProd_props hH hε0 hε1 hK₀ hJ₀ ⟨f, hf, ha_eq⟩
  ext j
  simp only [B_hit, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hjJ', p, hpr, hpH, hlo, hhi, hpam⟩
    rcases hpr.dvd_mul.mp hpam with hpa' | hpm
    · left
      obtain ⟨j', hj', hpin'⟩ := hpa p hpr hpa'
      have hjj' : j = j' := by
        by_contra hne
        exact inInt_disjoint hH hne ⟨hlo, hhi⟩ ⟨hpin'.2.2.1, hpin'.2.2.2⟩
      exact hjj' ▸ hj'
    · exact Or.inr ⟨hjJ', p, hpr, hpH, hlo, hhi, hpm⟩
  · rintro (hj₀ | ⟨hjJ', p, hpr, hpH, hlo, hhi, hpm⟩)
    · have hfj := hf j hj₀
      refine ⟨hJ₀sub hj₀, f j, hfj.1, hfj.2.1, hfj.2.2.1, hfj.2.2.2, ?_⟩
      exact dvd_mul_of_dvd_left (ha_eq ▸ Finset.dvd_prod_of_mem f hj₀) m
    · exact ⟨hjJ', p, hpr, hpH, hlo, hhi, dvd_mul_of_dvd_right hpm a⟩

open Classical in
private noncomputable def fDiv_uni (ε : ℝ) (H K₀ : ℕ) (J' J₀ : Finset ℕ)
    (lo hi : ℝ) (Q_div : Finset ℕ → Finset ℕ → Prop) (u : ℕ) : ℝ :=
  (ArithmeticFunction.moebius u : ℝ) *
    ∑ d ∈ u.divisors,
      if (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧
         Q_div (B_hit ε H J' d) (B_hit ε H J' (u / d)) ∧
         smallestK K₀ (B_hit ε H J' (u / d)) = J₀
      then (1 : ℝ) else 0

open Classical in
private noncomputable def fQ_uni (ε : ℝ) (H K₀ : ℕ) (J J' J₀ : Finset ℕ)
    (lo hi : ℝ) (Q_div : Finset ℕ → Finset ℕ → Prop) (q : ℕ) : ℝ :=
  let L := Real.log (H : ℝ)
  let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
  let inInt := fun j p : ℕ =>
    p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
  let pat_q :=
    let S := (Finset.range B).filter (fun j => hitBlock ε H j q ∨ j ∈ J₀)
    S.filter (fun j => (S.filter (· < j)).card < J.card) = J
  let D_ram := fun m : ℕ =>
    ∏ j ∈ J₀, ((m.primeFactors.filter (fun p => inInt j p)).card + 1)
  if pat_q then
    (-1 : ℝ) ^ K₀ * (ArithmeticFunction.moebius q : ℝ) *
      ∑ d ∈ q.divisors,
        if (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧
           Q_div (B_hit ε H J' d) (J₀ ∪ B_hit ε H J' (q / d)) ∧
           smallestK K₀ (J₀ ∪ B_hit ε H J' (q / d)) = J₀
        then 1 / (D_ram (q / d) : ℝ) else 0
  else 0

open Classical in
private lemma abs_fDiv_uni_le_tauK2 (ε : ℝ) (H K₀ : ℕ) (J' J₀ : Finset ℕ)
    (lo hi : ℝ) (Q_div : Finset ℕ → Finset ℕ → Prop) (u : ℕ) :
    |fDiv_uni ε H K₀ J' J₀ lo hi Q_div u| ≤ (tauK 2 u : ℝ) := by
  unfold fDiv_uni
  rw [abs_mul]
  have h1 : |(ArithmeticFunction.moebius u : ℝ)| ≤ 1 := abs_moebius_real_le_one u
  have h2 : |∑ d ∈ u.divisors,
      if (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧
         Q_div (B_hit ε H J' d) (B_hit ε H J' (u / d)) ∧
         smallestK K₀ (B_hit ε H J' (u / d)) = J₀
      then (1 : ℝ) else 0| ≤ (tauK 2 u : ℝ) := by
    rw [tauK_two]
    calc |∑ d ∈ u.divisors, _|
        ≤ ∑ d ∈ u.divisors, |if (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧
             Q_div (B_hit ε H J' d) (B_hit ε H J' (u / d)) ∧
             smallestK K₀ (B_hit ε H J' (u / d)) = J₀
           then (1 : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ u.divisors, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (u.divisors.card : ℝ) := by simp
  calc |(ArithmeticFunction.moebius u : ℝ)| * |∑ d ∈ u.divisors, _|
      ≤ 1 * (tauK 2 u : ℝ) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = (tauK 2 u : ℝ) := one_mul _

open Classical in
private lemma abs_fQ_uni_le_tauK2 (ε : ℝ) (H K₀ : ℕ) (J J' J₀ : Finset ℕ)
    (lo hi : ℝ) (Q_div : Finset ℕ → Finset ℕ → Prop) (q : ℕ) :
    |fQ_uni ε H K₀ J J' J₀ lo hi Q_div q| ≤ (tauK 2 q : ℝ) := by
  unfold fQ_uni
  dsimp only
  let inInt : ℕ → ℕ → Prop := fun j p =>
    p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * Real.log (H : ℝ) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * Real.log (H : ℝ) ^ (ε / 8)))
  split_ifs
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := abs_moebius_real_le_one q
    have h2 : |∑ d ∈ q.divisors,
        if (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧
           Q_div (B_hit ε H J' d) (J₀ ∪ B_hit ε H J' (q / d)) ∧
           smallestK K₀ (J₀ ∪ B_hit ε H J' (q / d)) = J₀
        then 1 / ((∏ j ∈ J₀, (((q / d).primeFactors.filter (fun p => inInt j p)).card + 1) : ℕ) : ℝ)
        else 0| ≤ (tauK 2 q : ℝ) := by
      rw [tauK_two]
      calc |∑ d ∈ q.divisors, _|
          ≤ ∑ d ∈ q.divisors, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ q.divisors, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            split_ifs
            · have hpos : (1 : ℕ) ≤ ∏ j ∈ J₀, (((q / d).primeFactors.filter (fun p => inInt j p)).card + 1) :=
                Finset.one_le_prod fun _ _ => Nat.succ_pos _
              have hposR : (1 : ℝ) ≤ ((∏ j ∈ J₀, (((q / d).primeFactors.filter (fun p => inInt j p)).card + 1) : ℕ) : ℝ) := by
                exact_mod_cast hpos
              rw [abs_of_nonneg (by positivity)]
              exact div_le_one_of_le₀ hposR (by linarith)
            · simp
        _ = (q.divisors.card : ℝ) := by simp
    calc |(ArithmeticFunction.moebius q : ℝ)| * |∑ d ∈ q.divisors, _|
        ≤ 1 * (tauK 2 q : ℝ) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = (tauK 2 q : ℝ) := one_mul _
  · rw [abs_zero]; exact Nat.cast_nonneg _

open Classical in
private lemma sum_fDiv_uni_eq (ε : ℝ) (H K₀ : ℕ) (J' : Finset ℕ)
    (lo hi : ℝ) (Q_div : Finset ℕ → Finset ℕ → Prop)
    (hQ_card : ∀ S₁ S₂, Q_div S₁ S₂ → K₀ ≤ S₂.card) (u : ℕ) :
    ∑ J₀ ∈ J'.powersetCard K₀, fDiv_uni ε H K₀ J' J₀ lo hi Q_div u =
      (ArithmeticFunction.moebius u : ℝ) *
        ∑ d ∈ u.divisors,
          if (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧ Q_div (B_hit ε H J' d) (B_hit ε H J' (u / d))
          then (1 : ℝ) else 0 := by
  unfold fDiv_uni
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hc : (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧ Q_div (B_hit ε H J' d) (B_hit ε H J' (u / d))
  · simp only [hc, true_and, ↓reduceIte]
    set S := B_hit ε H J' (u / d)
    have hK_le : K₀ ≤ S.card := hQ_card _ _ hc.2
    have hmem : smallestK K₀ S ∈ J'.powersetCard K₀ :=
      Finset.mem_powersetCard.mpr ⟨(smallestK_subset K₀ S).trans (B_hit_subset ε H J' (u / d)),
        smallestK_card K₀ S hK_le⟩
    rw [Finset.sum_eq_single (smallestK K₀ S)]
    · simp
    · intro J₀ _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun J₀ _ => ?_
    split_ifs with h
    · exact absurd ⟨h.1, h.2.1⟩ hc
    · rfl

open Classical in
private lemma ramare_unified_ford {H K₀ : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK₀ : 1 ≤ K₀) {J J' J₀ : Finset ℕ}
    (hJ₀ : J₀ ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K₀)
    (hJ₀sub : J₀ ⊆ J') (lo hi : ℝ) (Q_div : Finset ℕ → Finset ℕ → Prop) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isActiveProd := fun a : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ J₀, inInt j (f j)) ∧ a = ∏ j ∈ J₀, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    (∀ u, 1 ≤ u → patBlock ε H J u → noActiveSq u →
      fDiv_uni ε H K₀ J' J₀ lo hi Q_div u =
        ∑ a ∈ u.divisors.filter isActiveProd, fQ_uni ε H K₀ J J' J₀ lo hi Q_div (u / a)) ∧
    (∀ u, 1 ≤ u → ¬ patBlock ε H J u → noActiveSq u →
      ∀ a ∈ u.divisors.filter isActiveProd, fQ_uni ε H K₀ J J' J₀ lo hi Q_div (u / a) = 0) := by
  classical
  intro L inInt isActiveProd noActiveSq
  set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
  let pat_q := fun q : ℕ =>
    let S := (Finset.range B).filter (fun j => hitBlock ε H j q ∨ j ∈ J₀)
    S.filter (fun j => (S.filter (· < j)).card < J.card) = J
  constructor
  · intro u hu1 hpat hnosq
    have hper_a : ∀ a ∈ u.divisors.filter isActiveProd,
        fQ_uni ε H K₀ J J' J₀ lo hi Q_div (u / a) =
          (ArithmeticFunction.moebius u : ℝ) *
            ∑ d ∈ (u / a).divisors,
              if (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧
                 Q_div (B_hit ε H J' d) (B_hit ε H J' (u / d)) ∧
                 smallestK K₀ (B_hit ε H J' (u / d)) = J₀
              then 1 / (((u / d).divisors.filter isActiveProd).card : ℝ) else 0 := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hau, hact⟩
      have hadvd : a ∣ u := (Nat.mem_divisors.mp hau).1
      have hapos : 0 < a := Nat.pos_of_mem_divisors hau
      have hq1 : 1 ≤ u / a := Nat.div_pos (Nat.le_of_dvd hu1 hadvd) hapos
      have haq : a * (u / a) = u := Nat.mul_div_cancel' hadvd
      have hcore := ramare_active_core (J := J) hH hε0 hε1 hK₀ hJ₀ hq1 hact (haq.symm ▸ hnosq)
      rw [haq] at hcore
      have hpatq : pat_q (u / a) := hcore.2.2.1.mp hpat
      have hmu_eq : (-1 : ℝ) ^ K₀ * (ArithmeticFunction.moebius (u / a) : ℝ) =
          (ArithmeticFunction.moebius u : ℝ) := hcore.2.2.2.symm
      unfold fQ_uni
      dsimp only
      simp only [pat_q, B, L] at hpatq
      simp only [hpatq, ↓reduceIte, hmu_eq]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd_q : d ∣ u / a := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have had_dvd : a * d ∣ u := (Nat.dvd_div_iff_mul_dvd hadvd).mp hd_dvd_q
      have hdu : d ∣ u := dvd_trans (dvd_mul_left d a) had_dvd
      have ha_dvd_ud : a ∣ u / d := (Nat.dvd_div_iff_mul_dvd hdu).mpr (by rwa [mul_comm])
      have hdiv_comm : (u / a) / d = (u / d) / a := by
        rw [Nat.div_div_eq_div_mul, mul_comm a d, ← Nat.div_div_eq_div_mul]
      have hm1 : 1 ≤ (u / d) / a := Nat.div_pos (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hu1 hdu) hdpos) ha_dvd_ud) hapos
      have ham_eq : a * ((u / d) / a) = u / d := Nat.mul_div_cancel' ha_dvd_ud
      have hB_eq : J₀ ∪ B_hit ε H J' ((u / a) / d) = B_hit ε H J' (u / d) := by
        rw [hdiv_comm, ← B_hit_mul_activeProd hH hε0 hε1 hK₀ hJ₀ hJ₀sub hact, ham_eq]
      have hnosq_ud : noActiveSq (u / d) := fun p hp hpgt hp2 => hnosq p hp hpgt (dvd_trans hp2 (Nat.div_dvd_of_dvd hdu))
      have hcore_ud := ramare_active_core (J := J) hH hε0 hε1 hK₀ hJ₀ hm1 hact (ham_eq.symm ▸ hnosq_ud)
      rw [ham_eq] at hcore_ud
      have hD_eq : ((u / d).divisors.filter isActiveProd).card =
          ∏ j ∈ J₀, ((((u / a) / d).primeFactors.filter (fun p => inInt j p)).card + 1) := by
        rw [hdiv_comm]; exact hcore_ud.2.1
      rw [hB_eq, ← hD_eq]
    rw [Finset.sum_congr rfl hper_a, ← Finset.mul_sum]
    unfold fDiv_uni
    congr 1
    let g_d : ℕ → ℝ := fun d =>
      if (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧
         Q_div (B_hit ε H J' d) (B_hit ε H J' (u / d)) ∧
         smallestK K₀ (B_hit ε H J' (u / d)) = J₀
      then 1 / (((u / d).divisors.filter isActiveProd).card : ℝ) else 0
    have hswap :
        ∑ a ∈ u.divisors.filter isActiveProd, ∑ d ∈ (u / a).divisors, g_d d =
        ∑ d ∈ u.divisors, ∑ _a ∈ (u / d).divisors.filter isActiveProd, g_d d := by
      let Pairs := (u.divisors.filter isActiveProd ×ˢ u.divisors).filter (fun p => p.1 * p.2 ∣ u)
      have hL : ∑ a ∈ u.divisors.filter isActiveProd, ∑ d ∈ (u / a).divisors, g_d d =
          ∑ p ∈ Pairs, g_d p.2 := by
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hadvd : a ∣ u := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
        have hsub : (u / a).divisors = u.divisors.filter (fun d => a * d ∣ u) := by
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter]
          constructor
          · rintro ⟨hdq, _⟩
            have had : a * d ∣ u := (Nat.dvd_div_iff_mul_dvd hadvd).mp hdq
            exact ⟨⟨dvd_trans (dvd_mul_left d a) had, by omega⟩, had⟩
          · rintro ⟨⟨_, _⟩, had⟩
            have hqne : u / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hu1 hadvd) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha).1)).ne'
            exact ⟨(Nat.dvd_div_iff_mul_dvd hadvd).mpr had, hqne⟩
        rw [hsub, Finset.sum_filter]
      have hR : ∑ d ∈ u.divisors, ∑ _a ∈ (u / d).divisors.filter isActiveProd, g_d d =
          ∑ p ∈ Pairs, g_d p.2 := by
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdu : d ∣ u := (Nat.mem_divisors.mp hd).1
        have hsub : (u / d).divisors.filter isActiveProd =
            (u.divisors.filter isActiveProd).filter (fun a => a * d ∣ u) := by
          ext a
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨haud, _⟩, hact⟩
            have had : a * d ∣ u := by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hdu).mp haud
            exact ⟨⟨⟨dvd_trans (dvd_mul_right a d) had, by omega⟩, hact⟩, had⟩
          · rintro ⟨⟨⟨_, _⟩, hact⟩, had⟩
            have hudne : u / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hu1 hdu) (Nat.pos_of_mem_divisors hd)).ne'
            exact ⟨⟨(Nat.dvd_div_iff_mul_dvd hdu).mpr (by rwa [mul_comm]), hudne⟩, hact⟩
        rw [hsub, Finset.sum_filter]
      rw [hL, hR]
    rw [hswap]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [g_d]
    by_cases hc : (lo ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi) ∧
        Q_div (B_hit ε H J' d) (B_hit ε H J' (u / d)) ∧
        smallestK K₀ (B_hit ε H J' (u / d)) = J₀
    · simp only [hc, and_self, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      have hud1 : 1 ≤ u / d := Nat.div_pos (Nat.le_of_dvd hu1 (Nat.mem_divisors.mp hd).1) (Nat.pos_of_mem_divisors hd)
      have hcard_pos : 0 < ((u / d).divisors.filter isActiveProd).card := by
        rw [activeProd_div_card_eq_prod (ε := ε) hH J₀ hud1]
        refine Finset.prod_pos fun j hj => ?_
        have hjB : j ∈ B_hit ε H J' (u / d) :=
          smallestK_subset K₀ (B_hit ε H J' (u / d)) (hc.2.2.symm ▸ hj)
        rcases (Finset.mem_filter.mp hjB).2 with ⟨p, hpr, hpH, hlo, hhi, hpud⟩
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpud, by omega⟩, ⟨hpr, hpH, hlo, hhi⟩⟩⟩
      have hne : (((u / d).divisors.filter isActiveProd).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      rw [mul_one_div_cancel hne]
    · simp only [hc, ↓reduceIte, Finset.sum_const_zero]
  · intro u hu1 hnotpat hnosq a ha
    rcases Finset.mem_filter.mp ha with ⟨hau, hact⟩
    have hadvd : a ∣ u := (Nat.mem_divisors.mp hau).1
    have hapos : 0 < a := Nat.pos_of_mem_divisors hau
    have hq1 : 1 ≤ u / a := Nat.div_pos (Nat.le_of_dvd hu1 hadvd) hapos
    have haq : a * (u / a) = u := Nat.mul_div_cancel' hadvd
    have hcore := ramare_active_core (J := J) hH hε0 hε1 hK₀ hJ₀ hq1 hact (haq.symm ▸ hnosq)
    rw [haq] at hcore
    have hnotq : ¬ pat_q (u / a) := fun hq => hnotpat (hcore.2.2.1.mpr hq)
    unfold fQ_uni
    dsimp only
    simp only [pat_q, B, L] at hnotq
    simp only [hnotq, ↓reduceIte]

open Classical in
private lemma typeII_small_u_tail_ford {H X W Y_u : ℕ} {C_β : ℝ}
    (hH : 4 ≤ H) (hXH : X ≤ H) (hYu_lt : Y_u < H)
    {P_m P_u : ℕ → Prop} {b f : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (hf : ∀ u, |f u| ≤ (tauK 2 u : ℝ)) :
    let L := Real.log (H : ℝ)
    |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ H - m * r ≤ Y_u ∧ P_u (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f (H - m * r)| ≤
      L ^ C_β * Real.sqrt (Y_u : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ 3 := by
  classical
  intro L
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : 0 < L := by linarith
  let Pairs := ((Finset.Ioo (W ^ 2) H) ×ˢ (Finset.Ioo (W ^ 2) H)).filter
    (fun p => p.1 * p.2 < H ∧ H - p.1 * p.2 ≤ Y_u)
  have hstep1 :
      |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ H - m * r ≤ Y_u ∧ P_u (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f (H - m * r)| ≤
      L ^ C_β * ∑ p ∈ Pairs, (tauK 2 (H - p.1 * p.2) : ℝ) := by
    calc |∑ m ∈ _, ∑ r ∈ _, _|
        ≤ ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ H - m * r ≤ Y_u ∧ P_u (H - m * r)),
              |(ArithmeticFunction.moebius m : ℝ) * b r * f (H - m * r)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ r ∈ Finset.Ioo (W ^ 2) H,
            if m * r < H ∧ H - m * r ≤ Y_u then L ^ C_β * (tauK 2 (H - m * r) : ℝ) else 0 := by
          refine le_trans (Finset.sum_le_sum fun m _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          refine le_trans (Finset.sum_le_sum fun r hr => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by split_ifs <;> positivity)
          rcases Finset.mem_filter.mp hr with ⟨_, hmrX, hYu, _⟩
          have hc : m * r < H ∧ H - m * r ≤ Y_u := ⟨lt_of_lt_of_le hmrX hXH, hYu⟩
          simp only [hc, and_self, ↓reduceIte, abs_mul]
          have h12 : |(ArithmeticFunction.moebius m : ℝ)| * |b r| ≤ 1 * L ^ C_β :=
            mul_le_mul (abs_moebius_real_le_one m) (hb r) (abs_nonneg _) zero_le_one
          calc |(ArithmeticFunction.moebius m : ℝ)| * |b r| * |f (H - m * r)|
              ≤ (1 * L ^ C_β) * (tauK 2 (H - m * r) : ℝ) :=
                mul_le_mul h12 (hf _) (abs_nonneg _) (by positivity)
            _ = L ^ C_β * (tauK 2 (H - m * r) : ℝ) := by ring
      _ = L ^ C_β * ∑ p ∈ Pairs, (tauK 2 (H - p.1 * p.2) : ℝ) := by
          rw [← Finset.sum_product', ← Finset.sum_filter, Finset.mul_sum]
  have hstep2 : ∑ p ∈ Pairs, (tauK 2 (H - p.1 * p.2) : ℝ) ≤
      ∑ u ∈ Finset.Icc 1 Y_u, (tauK 2 u : ℝ) * (tauK 2 (H - u) : ℝ) := by
    have hmaps : ∀ p ∈ Pairs, H - p.1 * p.2 ∈ Finset.Icc 1 Y_u := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hlt, hle⟩
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun u hu => ?_
    have huY : u ≤ Y_u := (Finset.mem_Icc.mp hu).2
    have hfib : ∑ p ∈ Pairs.filter (fun p => H - p.1 * p.2 = u), (tauK 2 (H - p.1 * p.2) : ℝ) =
        ((Pairs.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) * (tauK 2 u : ℝ) := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const, nsmul_eq_mul]
    rw [hfib, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hcard : (Pairs.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        have hsub := (Finset.mem_filter.mp hp).2
        exact Nat.mem_divisors.mpr ⟨⟨p.2, by omega⟩, by omega⟩
      · have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
        have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
        have hsub1 := (Finset.mem_filter.mp hp₁).2
        have hsub2 := (Finset.mem_filter.mp hp₂).2
        have hp1_pos : 0 < p₁.1 := by
          have := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
          omega
        have hmul_eq : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
          have h1 : p₁.1 * p₁.2 = H - u := by omega
          have h2 : p₂.1 * p₂.2 = H - u := by omega
          rw [h1, ← h2, heq]
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos hmul_eq)
    rw [tauK_two (H - u)]
    exact_mod_cast hcard
  have hCS_bd : ∑ u ∈ Finset.Icc 1 Y_u, (tauK 2 u : ℝ) * (tauK 2 (H - u) : ℝ) ≤
      Real.sqrt (Y_u : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ 3 := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Y_u) (fun u => (tauK 2 u : ℝ))
      (fun u => (tauK 2 (H - u) : ℝ))
    have hF1 : ∑ u ∈ Finset.Icc 1 Y_u, (tauK 2 u : ℝ) ^ 2 ≤ (Y_u : ℝ) * (L + 1) ^ 3 := by
      have htau := sum_tauK_sq_le 2 Y_u (by norm_num)
      have hlog_le : Real.log (max (Y_u : ℝ) 1) ≤ L := by
        refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) ?_
        exact max_le (by exact_mod_cast hYu_lt.le) (by exact_mod_cast (by omega : 1 ≤ H))
      have hnn : 0 ≤ Real.log (max (Y_u : ℝ) 1) + 1 := by
        have := Real.log_nonneg (le_max_right (Y_u : ℝ) 1); linarith
      refine htau.trans ?_
      rw [show 2 ^ 2 - 1 = 3 by decide]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (by linarith) 3) (Nat.cast_nonneg _)
    have hF2 : ∑ u ∈ Finset.Icc 1 Y_u, (tauK 2 (H - u) : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ 3 := by
      have himg : (Finset.Icc 1 Y_u).image (fun u => H - u) ⊆ Finset.Icc 1 H := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        rcases Finset.mem_Icc.mp hu with ⟨hu1, huY⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (fun u => H - u) ((Finset.Icc 1 Y_u) : Set ℕ) := by
        intro a ha b hb hab
        have haH : a ≤ H := le_trans (Finset.mem_Icc.mp ha).2 hYu_lt.le
        have hbH : b ≤ H := le_trans (Finset.mem_Icc.mp hb).2 hYu_lt.le
        dsimp only at hab; omega
      have htau := sum_tauK_sq_le 2 H (by norm_num)
      rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ)),
        show 2 ^ 2 - 1 = 3 by decide] at htau
      calc ∑ u ∈ Finset.Icc 1 Y_u, (tauK 2 (H - u) : ℝ) ^ 2
          = ∑ v ∈ (Finset.Icc 1 Y_u).image (fun u => H - u), (tauK 2 v : ℝ) ^ 2 :=
            (Finset.sum_image (f := fun v : ℕ => (tauK 2 v : ℝ) ^ 2) (g := fun u => H - u)
              (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ v ∈ Finset.Icc 1 H, (tauK 2 v : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
        _ ≤ (H : ℝ) * (L + 1) ^ 3 := htau
    have hsq : (∑ u ∈ Finset.Icc 1 Y_u, (tauK 2 u : ℝ) * (tauK 2 (H - u) : ℝ)) ^ 2 ≤
        (Real.sqrt (Y_u : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ 3) ^ 2 := by
      have hrhs : (Real.sqrt (Y_u : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ 3) ^ 2 =
          ((Y_u : ℝ) * (L + 1) ^ 3) * ((H : ℝ) * (L + 1) ^ 3) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [hrhs]
      exact hCS.trans (mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    exact le_of_sq_le_sq hsq (by positivity)
  calc |∑ m ∈ _, ∑ r ∈ _, _|
      ≤ L ^ C_β * ∑ p ∈ Pairs, (tauK 2 (H - p.1 * p.2) : ℝ) := hstep1
    _ ≤ L ^ C_β * (Real.sqrt (Y_u : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ 3) :=
        mul_le_mul_of_nonneg_left (hstep2.trans hCS_bd) (by positivity)
    _ = L ^ C_β * Real.sqrt (Y_u : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ 3 := by ring

open Classical in
private lemma ford_boundary_divisor_err_sum {H : ℕ} {δ : ℝ} (hH : 4 ≤ H) (hδ : 0 < δ) :
    let L := Real.log (H : ℝ)
    let D_bnd : Finset ℕ := (Finset.Icc 1 H).filter (fun d : ℕ =>
      (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 + δ) * Real.sqrt (H : ℝ)) ∨
      (2 * Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * (1 + δ) * Real.sqrt (H : ℝ)))
    ∑ u ∈ Finset.Icc 1 (H - 1), (tauK 2 (H - u) : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) ≤
      Real.sqrt ((3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ)) * (2 * (H : ℝ) * (L + 1) ^ 15)) := by
  classical
  intro L D_bnd
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hsqrt_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
  let S_bnd := (Finset.Icc 1 (H - 1) ×ˢ D_bnd).filter (fun p => p.2 ∣ p.1)
  have hsum_eq : ∑ u ∈ Finset.Icc 1 (H - 1),
        (tauK 2 (H - u) : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) =
      ∑ p ∈ S_bnd, (tauK 2 (H - p.1) : ℝ) := by
    have hmaps : ∀ p ∈ S_bnd, p.1 ∈ Finset.Icc 1 (H - 1) := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hfib : ∑ p ∈ S_bnd.filter (fun p => p.1 = u), (tauK 2 (H - p.1) : ℝ) =
        ((S_bnd.filter (fun p => p.1 = u)).card : ℝ) * (tauK 2 (H - u) : ℝ) := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const, nsmul_eq_mul]
    rw [hfib, mul_comm]
    congr 1
    have hcard_eq : (S_bnd.filter (fun p => p.1 = u)).card = (u.divisors.filter (fun d => d ∈ D_bnd)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hp1u⟩
        rcases Finset.mem_filter.mp hpS with ⟨hpP, hdvd⟩
        rw [hp1u] at hdvd
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, (Finset.mem_product.mp hpP).2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]) heq
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdu, hdD⟩
        exact ⟨(u, d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hu, hdD⟩, (Nat.mem_divisors.mp hdu).1⟩, rfl⟩, rfl⟩
    exact_mod_cast hcard_eq.symm
  have hIcc_card : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
    intro a b ha hab
    by_cases hle : ⌈a⌉₊ ≤ ⌊b⌋₊
    · have h1 : (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card = ⌊b⌋₊ + 1 - ⌈a⌉₊ := by rw [Nat.card_Icc]
      have h2 : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) = (⌊b⌋₊ : ℝ) + 1 - (⌈a⌉₊ : ℝ) := by
        rw [h1, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have ha' : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
      have hb' : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
      linarith
    · have hemp : Finset.Icc ⌈a⌉₊ ⌊b⌋₊ = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith
  have hDbnd_card : (D_bnd.card : ℝ) ≤ 3 * δ * Real.sqrt (H : ℝ) + 2 := by
    have hsub : D_bnd ⊆
        Finset.Icc ⌈Real.sqrt (H : ℝ)⌉₊ ⌊(1 + δ) * Real.sqrt (H : ℝ)⌋₊ ∪
        Finset.Icc ⌈2 * Real.sqrt (H : ℝ)⌉₊ ⌊2 * (1 + δ) * Real.sqrt (H : ℝ)⌋₊ := by
      intro d hd
      rw [Finset.mem_union]
      rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩)
      · exact Or.inr (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩)
    have hcu : (D_bnd.card : ℝ) ≤
        ((Finset.Icc ⌈Real.sqrt (H : ℝ)⌉₊ ⌊(1 + δ) * Real.sqrt (H : ℝ)⌋₊).card : ℝ) +
        ((Finset.Icc ⌈2 * Real.sqrt (H : ℝ)⌉₊ ⌊2 * (1 + δ) * Real.sqrt (H : ℝ)⌋₊).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc1 := hIcc_card (Real.sqrt (H : ℝ)) ((1 + δ) * Real.sqrt (H : ℝ)) hsqrt_pos.le (by nlinarith)
    have hc2 := hIcc_card (2 * Real.sqrt (H : ℝ)) (2 * (1 + δ) * Real.sqrt (H : ℝ)) (by positivity) (by nlinarith)
    linarith
  have hSbnd_card : (S_bnd.card : ℝ) ≤ 3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ) := by
    have hmaps : ∀ p ∈ S_bnd, p.2 ∈ D_bnd := fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hfib : (S_bnd.card : ℝ) = ∑ d ∈ D_bnd, ((S_bnd.filter (fun p => p.2 = d)).card : ℝ) := by
      have hnat : S_bnd.card = ∑ d ∈ D_bnd, (S_bnd.filter (fun p => p.2 = d)).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (f := fun _ => (1 : ℕ)) hmaps).symm
      exact_mod_cast hnat
    rw [hfib]
    calc ∑ d ∈ D_bnd, ((S_bnd.filter (fun p => p.2 = d)).card : ℝ)
        ≤ ∑ _d ∈ D_bnd, Real.sqrt (H : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_ge : Real.sqrt (H : ℝ) ≤ (d : ℝ) := by
            rcases (Finset.mem_filter.mp hd).2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · linarith
          have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hcard : (S_bnd.filter (fun p => p.2 = d)).card ≤ H / d := by
            have hsub : (S_bnd.filter (fun p => p.2 = d)).image (fun p => p.1 / d) ⊆ Finset.Icc 1 (H / d) := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
              rcases Finset.mem_filter.mp hp with ⟨hpS, hp2⟩
              rcases Finset.mem_filter.mp hpS with ⟨hpP, hdvd⟩
              rw [hp2] at hdvd
              rcases Finset.mem_Icc.mp (Finset.mem_product.mp hpP).1 with ⟨hp1, hpH⟩
              exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp1 hdvd) hdpos, Nat.div_le_div_right (by omega)⟩
            have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 / d) ((S_bnd.filter (fun p => p.2 = d)) : Set (ℕ × ℕ)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              have h21 : p₁.2 = d := (Finset.mem_filter.mp hp₁).2
              have h22 : p₂.2 = d := (Finset.mem_filter.mp hp₂).2
              have hd1 : d ∣ p₁.1 := h21 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
              have hd2 : d ∣ p₂.1 := h22 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
              dsimp only at heq
              have h1eq : p₁.1 = p₂.1 := by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
              exact Prod.ext h1eq (h21.trans h22.symm)
            calc (S_bnd.filter (fun p => p.2 = d)).card
                = ((S_bnd.filter (fun p => p.2 = d)).image (fun p => p.1 / d)).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.Icc 1 (H / d)).card := Finset.card_le_card hsub
              _ = H / d := by simp
          calc ((S_bnd.filter (fun p => p.2 = d)).card : ℝ)
              ≤ ((H / d : ℕ) : ℝ) := by exact_mod_cast hcard
            _ ≤ (H : ℝ) / (d : ℝ) := Nat.cast_div_le
            _ ≤ (H : ℝ) / Real.sqrt (H : ℝ) := div_le_div_of_nonneg_left hHpos.le hsqrt_pos hd_ge
            _ = Real.sqrt (H : ℝ) := by rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hHpos.le]
      _ = (D_bnd.card : ℝ) * Real.sqrt (H : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * δ * Real.sqrt (H : ℝ) + 2) * Real.sqrt (H : ℝ) := mul_le_mul_of_nonneg_right hDbnd_card hsqrt_pos.le
      _ = 3 * δ * (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) + 2 * Real.sqrt (H : ℝ) := by ring
      _ = 3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ) := by rw [Real.mul_self_sqrt hHpos.le]
  have hsq_sum : ∑ p ∈ S_bnd, (tauK 2 (H - p.1) : ℝ) ^ 2 ≤ 2 * (H : ℝ) * (L + 1) ^ 15 := by
    have hmaps : ∀ p ∈ S_bnd, p.1 ∈ Finset.Icc 1 (H - 1) := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hstep : ∑ u ∈ Finset.Icc 1 (H - 1), ∑ p ∈ S_bnd.filter (fun p => p.1 = u), (tauK 2 (H - p.1) : ℝ) ^ 2 ≤
        ∑ u ∈ Finset.Icc 1 (H - 1), ((tauK 2 u : ℝ) ^ 2 + (tauK 4 (H - u) : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hfib : ∑ p ∈ S_bnd.filter (fun p => p.1 = u), (tauK 2 (H - p.1) : ℝ) ^ 2 =
          ((S_bnd.filter (fun p => p.1 = u)).card : ℝ) * (tauK 2 (H - u) : ℝ) ^ 2 := by
        rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const, nsmul_eq_mul]
      rw [hfib]
      have hcard : (S_bnd.filter (fun p => p.1 = u)).card ≤ tauK 2 u := by
        rw [tauK_two]
        refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        · rcases Finset.mem_filter.mp hp with ⟨hpS, hp1u⟩
          have hdvd : p.2 ∣ u := hp1u ▸ (Finset.mem_filter.mp hpS).2
          exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
        · exact Prod.ext (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]) heq
      have htau4 : (tauK 2 (H - u) : ℝ) ^ 2 ≤ (tauK 4 (H - u) : ℝ) := by
        have hnat := tauK_mul_tauK_le 2 2 (H - u)
        rw [sq]; exact_mod_cast hnat
      have hcardR : ((S_bnd.filter (fun p => p.1 = u)).card : ℝ) ≤ (tauK 2 u : ℝ) := by exact_mod_cast hcard
      have ham : (tauK 2 u : ℝ) * (tauK 4 (H - u) : ℝ) ≤ (tauK 2 u : ℝ) ^ 2 + (tauK 4 (H - u) : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((tauK 2 u : ℝ) - (tauK 4 (H - u) : ℝ))]
      calc ((S_bnd.filter (fun p => p.1 = u)).card : ℝ) * (tauK 2 (H - u) : ℝ) ^ 2
          ≤ (tauK 2 u : ℝ) * (tauK 4 (H - u) : ℝ) := mul_le_mul hcardR htau4 (sq_nonneg _) (Nat.cast_nonneg _)
        _ ≤ (tauK 2 u : ℝ) ^ 2 + (tauK 4 (H - u) : ℝ) ^ 2 := ham
    have hA : ∑ u ∈ Finset.Icc 1 (H - 1), (tauK 2 u : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ 15 := by
      have hsub : Finset.Icc 1 (H - 1) ⊆ Finset.Icc 1 H := fun u hu =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, le_trans (Finset.mem_Icc.mp hu).2 (Nat.sub_le H 1)⟩
      have htau := sum_tauK_sq_le 2 H (by norm_num)
      rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ)),
        show 2 ^ 2 - 1 = 3 by decide] at htau
      calc ∑ u ∈ Finset.Icc 1 (H - 1), (tauK 2 u : ℝ) ^ 2
          ≤ ∑ u ∈ Finset.Icc 1 H, (tauK 2 u : ℝ) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ ≤ (H : ℝ) * (L + 1) ^ 3 := htau
        _ ≤ (H : ℝ) * (L + 1) ^ 15 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) hHpos.le
    have hB : ∑ u ∈ Finset.Icc 1 (H - 1), (tauK 4 (H - u) : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ 15 := by
      have himg : (Finset.Icc 1 (H - 1)).image (fun u => H - u) ⊆ Finset.Icc 1 H := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        rcases Finset.mem_Icc.mp hu with ⟨hu1, huH⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (fun u => H - u) ((Finset.Icc 1 (H - 1)) : Set ℕ) := by
        intro a ha b hb hab
        have haH : a ≤ H := le_trans (Finset.mem_Icc.mp ha).2 (Nat.sub_le H 1)
        have hbH : b ≤ H := le_trans (Finset.mem_Icc.mp hb).2 (Nat.sub_le H 1)
        dsimp only at hab; omega
      have htau := sum_tauK_sq_le 4 H (by norm_num)
      rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ)),
        show 4 ^ 2 - 1 = 15 by decide] at htau
      calc ∑ u ∈ Finset.Icc 1 (H - 1), (tauK 4 (H - u) : ℝ) ^ 2
          = ∑ v ∈ (Finset.Icc 1 (H - 1)).image (fun u => H - u), (tauK 4 v : ℝ) ^ 2 :=
            (Finset.sum_image (f := fun v : ℕ => (tauK 4 v : ℝ) ^ 2) (g := fun u => H - u)
              (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ v ∈ Finset.Icc 1 H, (tauK 4 v : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
        _ ≤ (H : ℝ) * (L + 1) ^ 15 := htau
    calc ∑ u ∈ Finset.Icc 1 (H - 1), ∑ p ∈ S_bnd.filter (fun p => p.1 = u), (tauK 2 (H - p.1) : ℝ) ^ 2
        ≤ ∑ u ∈ Finset.Icc 1 (H - 1), ((tauK 2 u : ℝ) ^ 2 + (tauK 4 (H - u) : ℝ) ^ 2) := hstep
      _ = (∑ u ∈ Finset.Icc 1 (H - 1), (tauK 2 u : ℝ) ^ 2) +
          (∑ u ∈ Finset.Icc 1 (H - 1), (tauK 4 (H - u) : ℝ) ^ 2) := Finset.sum_add_distrib
      _ ≤ (H : ℝ) * (L + 1) ^ 15 + (H : ℝ) * (L + 1) ^ 15 := by linarith [hA, hB]
      _ = 2 * (H : ℝ) * (L + 1) ^ 15 := by ring
  rw [hsum_eq]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S_bnd (fun _ => (1 : ℝ)) (fun p => (tauK 2 (H - p.1) : ℝ))
  have hCS' : (∑ p ∈ S_bnd, (tauK 2 (H - p.1) : ℝ)) ^ 2 ≤
      (S_bnd.card : ℝ) * ∑ p ∈ S_bnd, (tauK 2 (H - p.1) : ℝ) ^ 2 := by simpa using hCS
  have hsq : (∑ p ∈ S_bnd, (tauK 2 (H - p.1) : ℝ)) ^ 2 ≤
      (Real.sqrt ((3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ)) * (2 * (H : ℝ) * (L + 1) ^ 15))) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact hCS'.trans (mul_le_mul hSbnd_card hsq_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

open Classical in
private lemma fB_exact_sub_approx_le_bnd {H K₀ U_lo u : ℕ} {ε δ : ℝ}
    (hH : 4 ≤ H) (hUlo_pos : 1 ≤ U_lo) (hUlo_lt : U_lo < u)
    (hu_le : (u : ℝ) ≤ (1 + δ) * (U_lo : ℝ)) (huH : u ≤ H)
    {J J' : Finset ℕ} (hJ'sub : J' ⊆ J) (hJ'card : J'.card = 2 * K₀)
    (hpat : patBlock ε H J u) :
    let D_bnd : Finset ℕ := (Finset.Icc 1 H).filter (fun d : ℕ =>
      (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 + δ) * Real.sqrt (H : ℝ)) ∨
      (2 * Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * (1 + δ) * Real.sqrt (H : ℝ)))
    let fB_exact := (ArithmeticFunction.moebius u : ℝ) *
      ∑ d ∈ u.divisors,
        if (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ)) ∧
           (B_hit ε H J' (u / d)).card < K₀
        then (1 : ℝ) else 0
    let fB_approx := (ArithmeticFunction.moebius u : ℝ) *
      ∑ d' ∈ u.divisors,
        if ((U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ (d' : ℝ) ∧ (d' : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ)) ∧
           (B_hit ε H J' d').card < K₀ ∧ K₀ ≤ (B_hit ε H J' (u / d')).card
        then (1 : ℝ) else 0
    |fB_exact - fB_approx| ≤ ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) := by
  classical
  intro D_bnd fB_exact fB_approx
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hsqrt_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
  have hUloR : (0 : ℝ) < (U_lo : ℝ) := by exact_mod_cast hUlo_pos
  have hu1 : 1 ≤ u := by omega
  have hreindex :
      ∑ d' ∈ u.divisors,
        (if ((U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ (d' : ℝ) ∧ (d' : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ)) ∧
           (B_hit ε H J' d').card < K₀ ∧ K₀ ≤ (B_hit ε H J' (u / d')).card
         then (1 : ℝ) else 0) =
      ∑ d ∈ u.divisors,
        if ((U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ ((u / d : ℕ) : ℝ) ∧
            ((u / d : ℕ) : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ)) ∧
           (B_hit ε H J' (u / d)).card < K₀ ∧ K₀ ≤ (B_hit ε H J' d).card
        then (1 : ℝ) else 0 := by
    symm
    refine Finset.sum_bij (fun d _ => u / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁).1
      have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂).1
      have hpos : 0 < u / d₁ := Nat.div_pos (Nat.le_of_dvd hu1 (Nat.mem_divisors.mp hd₁).1) (Nat.pos_of_mem_divisors hd₁)
      have hmul : d₁ * (u / d₁) = d₂ * (u / d₁) := by
        calc d₁ * (u / d₁) = u := h1
          _ = d₂ * (u / d₂) := h2.symm
          _ = d₂ * (u / d₁) := by rw [heq]
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    · intro d' hd'
      refine ⟨u / d', Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd').1, by omega⟩,
        Nat.div_div_self (Nat.mem_divisors.mp hd').1 (by omega)⟩
    · intro d hd
      rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)]
  have hsub : fB_exact - fB_approx = (ArithmeticFunction.moebius u : ℝ) *
      ∑ d ∈ u.divisors,
        ((if (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ)) ∧
             (B_hit ε H J' (u / d)).card < K₀ then (1 : ℝ) else 0) -
         (if ((U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ ((u / d : ℕ) : ℝ) ∧
              ((u / d : ℕ) : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ)) ∧
             (B_hit ε H J' (u / d)).card < K₀ ∧ K₀ ≤ (B_hit ε H J' d).card then (1 : ℝ) else 0)) := by
    simp only [fB_exact, fB_approx]
    rw [hreindex, ← mul_sub, Finset.sum_sub_distrib]
  rw [hsub, abs_mul]
  refine (mul_le_mul_of_nonneg_right (abs_moebius_real_le_one u) (abs_nonneg _)).trans ?_
  rw [one_mul]
  calc |∑ d ∈ u.divisors, _|
      ≤ ∑ d ∈ u.divisors, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ u.divisors, (if d ∈ D_bnd then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdvd : d ∣ u := (Nat.mem_divisors.mp hd).1
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
        have hd_le_H : d ≤ H := le_trans (Nat.le_of_dvd hu1 hdvd) huH
        have hcast : ((u / d : ℕ) : ℝ) = (u : ℝ) / (d : ℝ) := Nat.cast_div hdvd hdR.ne'
        have hpig : (B_hit ε H J' (u / d)).card < K₀ → K₀ ≤ (B_hit ε H J' d).card := fun hlt => by
          have hun := B_hit_union_div hJ'sub hpat hd
          have hle := Finset.card_union_le (B_hit ε H J' d) (B_hit ε H J' (u / d))
          rw [hun, hJ'card] at hle
          omega
        by_cases hcard : (B_hit ε H J' (u / d)).card < K₀
        · have hK_d : K₀ ≤ (B_hit ε H J' d).card := hpig hcard
          have hr1_iff : (U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ (u : ℝ) / (d : ℝ) ↔
              (d : ℝ) ≤ ((u : ℝ) / (U_lo : ℝ)) * (2 * Real.sqrt (H : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) hdR, div_mul_eq_mul_div, le_div_iff₀ hUloR]
            constructor <;> intro h <;> linarith
          have hr2_iff : (u : ℝ) / (d : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ) ↔
              ((u : ℝ) / (U_lo : ℝ)) * Real.sqrt (H : ℝ) ≤ (d : ℝ) := by
            rw [div_le_div_iff₀ hdR hsqrt_pos, div_mul_eq_mul_div, div_le_iff₀ hUloR]
            constructor <;> intro h <;> linarith
          have hratio_ge1 : (1 : ℝ) ≤ (u : ℝ) / (U_lo : ℝ) := by
            rw [one_le_div hUloR]; exact_mod_cast hUlo_lt.le
          have hratio_le : (u : ℝ) / (U_lo : ℝ) ≤ 1 + δ := by
            rw [div_le_iff₀ hUloR]; linarith
          by_cases hA : Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ)
          · by_cases hB : (U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ ((u / d : ℕ) : ℝ) ∧
                ((u / d : ℕ) : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ)
            · simp only [hA, hB, hcard, hK_d, and_self, ↓reduceIte, sub_self, abs_zero]
              split_ifs <;> norm_num
            · simp only [hA, hB, hcard, hK_d, and_self, false_and, ↓reduceIte, sub_zero, abs_one]
              have hd_mem : d ∈ D_bnd := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hd_le_H⟩, Or.inl ⟨hA.1, ?_⟩⟩
                have hupper : (U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ (u : ℝ) / (d : ℝ) := by
                  rw [hr1_iff]
                  have : 2 * Real.sqrt (H : ℝ) ≤ ((u : ℝ) / (U_lo : ℝ)) * (2 * Real.sqrt (H : ℝ)) := by nlinarith
                  linarith [hA.2]
                have hnot2 : ¬ (u : ℝ) / (d : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ) := fun h2 =>
                  hB ⟨hcast.symm ▸ hupper, hcast.symm ▸ h2⟩
                rw [hr2_iff, not_le] at hnot2
                have : ((u : ℝ) / (U_lo : ℝ)) * Real.sqrt (H : ℝ) ≤ (1 + δ) * Real.sqrt (H : ℝ) :=
                  mul_le_mul_of_nonneg_right hratio_le hsqrt_pos.le
                linarith
              simp [hd_mem]
          · by_cases hB : (U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ ((u / d : ℕ) : ℝ) ∧
                ((u / d : ℕ) : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ)
            · simp only [hA, hB, hcard, hK_d, and_self, false_and, ↓reduceIte, zero_sub, abs_neg, abs_one]
              have hB1 : (d : ℝ) ≤ ((u : ℝ) / (U_lo : ℝ)) * (2 * Real.sqrt (H : ℝ)) := hr1_iff.mp (hcast ▸ hB.1)
              have hB2 : ((u : ℝ) / (U_lo : ℝ)) * Real.sqrt (H : ℝ) ≤ (d : ℝ) := hr2_iff.mp (hcast ▸ hB.2)
              have hd_ge_sq : Real.sqrt (H : ℝ) ≤ (d : ℝ) := by nlinarith
              have hd_gt_2sq : 2 * Real.sqrt (H : ℝ) < (d : ℝ) := by
                by_contra hle; exact hA ⟨hd_ge_sq, not_lt.mp hle⟩
              have hd_mem : d ∈ D_bnd := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hd_le_H⟩, Or.inr ⟨hd_gt_2sq.le, ?_⟩⟩
                have : ((u : ℝ) / (U_lo : ℝ)) * (2 * Real.sqrt (H : ℝ)) ≤ 2 * (1 + δ) * Real.sqrt (H : ℝ) := by
                  nlinarith
                linarith
              simp [hd_mem]
            · simp only [hA, hB, false_and, ↓reduceIte, sub_self, abs_zero]
              split_ifs <;> norm_num
        · simp only [hcard, and_false, false_and, ↓reduceIte, sub_self, abs_zero]
          split_ifs <;> norm_num
    _ = ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

open Classical in
private lemma typeII_slice_boundary_err_ford {H X W K₀ Y_u K_U : ℕ} {ε C_β δ : ℝ}
    (hH : 4 ≤ H) (hXH : X ≤ H) (hYu1 : 1 ≤ Y_u) (hYu_lt : Y_u < H) (hKU1 : 1 ≤ K_U)
    (hδ : 0 < δ) (hstep_le : ((H / K_U + 1 : ℕ) : ℝ) ≤ δ * (Y_u : ℝ))
    {J J' : Finset ℕ} (hJ'sub : J' ⊆ J) (hJ'card : J'.card = 2 * K₀)
    {P_m : ℕ → Prop} {b : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) :
    let L := Real.log (H : ℝ)
    let step_U := H / K_U + 1
    let U_pt := fun i : ℕ => min (H - 1) (Y_u + i * step_U)
    let fB_exact := fun u : ℕ => (ArithmeticFunction.moebius u : ℝ) *
      ∑ d ∈ u.divisors,
        if (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ)) ∧
           (B_hit ε H J' (u / d)).card < K₀
        then (1 : ℝ) else 0
    let fB_approx := fun U_lo u : ℕ => (ArithmeticFunction.moebius u : ℝ) *
      ∑ d' ∈ u.divisors,
        if ((U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ (d' : ℝ) ∧ (d' : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ)) ∧
           (B_hit ε H J' d').card < K₀ ∧ K₀ ≤ (B_hit ε H J' (u / d')).card
        then (1 : ℝ) else 0
    ∑ i ∈ Finset.range K_U,
      |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * (fB_exact (H - m * r) - fB_approx (U_pt i) (H - m * r))| ≤
      L ^ C_β * Real.sqrt ((3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ)) * (2 * (H : ℝ) * (L + 1) ^ 15)) := by
  classical
  intro L step_U U_pt fB_exact fB_approx
  have hLpos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_four_le hH)
  let D_bnd : Finset ℕ := (Finset.Icc 1 H).filter (fun d : ℕ =>
    (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 + δ) * Real.sqrt (H : ℝ)) ∨
    (2 * Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * (1 + δ) * Real.sqrt (H : ℝ)))
  have hper_i : ∀ i ∈ Finset.range K_U,
      |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * (fB_exact (H - m * r) - fB_approx (U_pt i) (H - m * r))| ≤
      L ^ C_β * ∑ u ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)),
        (tauK 2 (H - u) : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) := by
    intro i _
    have hUlo_ge : Y_u ≤ U_pt i := le_min (by omega) (Nat.le_add_right Y_u _)
    have hUlo1 : 1 ≤ U_pt i := le_trans hYu1 hUlo_ge
    have hUhi_le : U_pt (i + 1) ≤ U_pt i + step_U := by
      simp only [U_pt]
      have hsucc : Y_u + (i + 1) * step_U = Y_u + i * step_U + step_U := by ring
      rw [hsucc]
      by_cases h1 : H - 1 ≤ Y_u + i * step_U
      · rw [min_eq_left h1, min_eq_left (le_trans h1 (Nat.le_add_right _ _))]
        exact Nat.le_add_right _ _
      · rw [min_eq_right (le_of_not_ge h1)]
        exact min_le_right _ _
    let P_i := ((Finset.Ioo (W ^ 2) H) ×ˢ (Finset.Ioo (W ^ 2) H)).filter
      (fun p => p.1 * p.2 < H ∧ U_pt i < H - p.1 * p.2 ∧ H - p.1 * p.2 ≤ U_pt (i + 1))
    have h1 :
        |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
              m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * (fB_exact (H - m * r) - fB_approx (U_pt i) (H - m * r))| ≤
        L ^ C_β * ∑ p ∈ P_i, (((H - p.1 * p.2).divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) := by
      calc |∑ m ∈ _, ∑ r ∈ _, _|
          ≤ ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
              ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
                  m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
                |(ArithmeticFunction.moebius m : ℝ) * b r * (fB_exact (H - m * r) - fB_approx (U_pt i) (H - m * r))| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ r ∈ Finset.Ioo (W ^ 2) H,
              if m * r < H ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) then
                L ^ C_β * (((H - m * r).divisors.filter (fun d => d ∈ D_bnd)).card : ℝ)
              else 0 := by
            refine le_trans (Finset.sum_le_sum fun m _ => ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            refine le_trans (Finset.sum_le_sum fun r hr => ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by split_ifs <;> positivity)
            rcases Finset.mem_filter.mp hr with ⟨_, hmrX, hgt, hle, hpat⟩
            have hc : m * r < H ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) :=
              ⟨lt_of_lt_of_le hmrX hXH, hgt, hle⟩
            simp only [hc, and_self, ↓reduceIte, abs_mul]
            have hu_le : ((H - m * r : ℕ) : ℝ) ≤ (1 + δ) * (U_pt i : ℝ) := by
              have hle1 : H - m * r ≤ U_pt i + step_U := le_trans hle hUhi_le
              have hle1R : ((H - m * r : ℕ) : ℝ) ≤ (U_pt i : ℝ) + (step_U : ℝ) := by exact_mod_cast hle1
              have hYu_le : (Y_u : ℝ) ≤ (U_pt i : ℝ) := by exact_mod_cast hUlo_ge
              have hst : (step_U : ℝ) ≤ δ * (U_pt i : ℝ) := le_trans hstep_le (mul_le_mul_of_nonneg_left hYu_le hδ.le)
              linarith
            have hpt := fB_exact_sub_approx_le_bnd hH hUlo1 hgt hu_le (Nat.sub_le H _) hJ'sub hJ'card hpat
            have h12 : |(ArithmeticFunction.moebius m : ℝ)| * |b r| ≤ 1 * L ^ C_β :=
              mul_le_mul (abs_moebius_real_le_one m) (hb r) (abs_nonneg _) zero_le_one
            calc |(ArithmeticFunction.moebius m : ℝ)| * |b r| * |fB_exact (H - m * r) - fB_approx (U_pt i) (H - m * r)|
                ≤ (1 * L ^ C_β) * (((H - m * r).divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) :=
                  mul_le_mul h12 hpt (abs_nonneg _) (by positivity)
              _ = L ^ C_β * (((H - m * r).divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) := by ring
        _ = L ^ C_β * ∑ p ∈ P_i, (((H - p.1 * p.2).divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) := by
            rw [← Finset.sum_product', ← Finset.sum_filter, Finset.mul_sum]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hmaps : ∀ p ∈ P_i, H - p.1 * p.2 ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)) := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨_, _, hgt, hle⟩
      exact Finset.mem_Ioc.mpr ⟨hgt, hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun u hu => ?_
    have huH : u < H := lt_of_le_of_lt (Finset.mem_Ioc.mp hu).2 (lt_of_le_of_lt (min_le_left _ _) (by omega))
    have hfib : ∑ p ∈ P_i.filter (fun p => H - p.1 * p.2 = u),
          (((H - p.1 * p.2).divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) =
        ((P_i.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const, nsmul_eq_mul]
    rw [hfib, tauK_two]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hcard : (P_i.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        have hsub := (Finset.mem_filter.mp hp).2
        exact Nat.mem_divisors.mpr ⟨⟨p.2, by omega⟩, by omega⟩
      · have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
        have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
        have hsub1 := (Finset.mem_filter.mp hp₁).2
        have hsub2 := (Finset.mem_filter.mp hp₂).2
        have hp1_pos : 0 < p₁.1 := by
          have := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
          omega
        have hmul_eq : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
          have h1 : p₁.1 * p₁.2 = H - u := by omega
          have h2 : p₂.1 * p₂.2 = H - u := by omega
          rw [h1, ← h2, heq]
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos hmul_eq)
    exact_mod_cast hcard
  have hcollapse :
      ∑ i ∈ Finset.range K_U, ∑ u ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)),
        (tauK 2 (H - u) : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) =
      ∑ u ∈ Finset.Ioc Y_u (H - 1),
        (tauK 2 (H - u) : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) :=
    (u_slice_partition_Ioc hH (by omega) hKU1
      (fun u => (tauK 2 (H - u) : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ))).symm
  have hIoc_sub : Finset.Ioc Y_u (H - 1) ⊆ Finset.Icc 1 (H - 1) := fun u hu => by
    rcases Finset.mem_Ioc.mp hu with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  calc ∑ i ∈ Finset.range K_U, _
      ≤ ∑ i ∈ Finset.range K_U, L ^ C_β * ∑ u ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)),
          (tauK 2 (H - u) : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) :=
        Finset.sum_le_sum hper_i
    _ = L ^ C_β * ∑ u ∈ Finset.Ioc Y_u (H - 1),
          (tauK 2 (H - u) : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) := by
        rw [← Finset.mul_sum, hcollapse]
    _ ≤ L ^ C_β * ∑ u ∈ Finset.Icc 1 (H - 1),
          (tauK 2 (H - u) : ℝ) * ((u.divisors.filter (fun d => d ∈ D_bnd)).card : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hIoc_sub fun _ _ _ => by positivity) (by positivity)
    _ ≤ L ^ C_β * Real.sqrt ((3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ)) * (2 * (H : ℝ) * (L + 1) ^ 15)) :=
        mul_le_mul_of_nonneg_left (ford_boundary_divisor_err_sum hH hδ) (by positivity)

open Classical in
private lemma reflected_typeII_ford_caseB_hi {H X K₀ Y_u K_U : ℕ} {ε C_β A C_gen δ : ℝ}
    (hH4 : 4 ≤ H) (hXH : X ≤ H) (hCβ : 0 < C_β) (hA : 0 < A) (hCgen : 0 < C_gen)
    (hL10000 : (10000 : ℝ) ≤ Real.log (H : ℝ))
    (hLPKU4_le_H14 : (Real.log (H : ℝ)) ^ (4 * (A + C_β + 12) + 4) ≤ (H : ℝ) ^ ((1 : ℝ) / 4))
    (hYu1 : 1 ≤ Y_u) (hYu_lt : Y_u < H) (hKU1 : 1 ≤ K_U)
    (hKU_le : (K_U : ℝ) ≤ 2 * (Real.log (H : ℝ)) ^ (4 * (A + C_β + 12)))
    (hδ_eq : δ = 4 / (Real.log (H : ℝ)) ^ (4 * (A + C_β + 12) - 2 * (A + C_β + 12)))
    (hstep_le : ((H / K_U + 1 : ℕ) : ℝ) ≤ δ * (Y_u : ℝ))
    {J J' : Finset ℕ} (hJ'sub : J' ⊆ J) (hJ'card : J'.card = 2 * K₀)
    (hPowCard_le : ((J'.powersetCard K₀).card : ℝ) ≤ (4 : ℝ) ^ K₀)
    {b : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let A_in : ℝ := A + 4 * (A + C_β + 12) + 1
    let M_set := (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))
    let f_B_exact : ℕ → ℝ := fun u => (ArithmeticFunction.moebius u : ℝ) *
      ∑ d ∈ u.divisors,
        if (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ)) ∧
           (B_hit ε H J' (u / d)).card < K₀
        then (1 : ℝ) else 0
    (∀ J₀ ∈ J'.powersetCard K₀, ∀ X' : ℕ, X' ≤ H →
      ∀ (lo hi : ℝ) (Q_div : Finset ℕ → Finset ℕ → Prop),
        |∑ m ∈ M_set,
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X' ∧ patBlock ε H J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * fDiv_uni ε H K₀ J' J₀ lo hi Q_div (H - m * r)| ≤
          C_gen * (H : ℝ) / L ^ A_in) →
    |∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
        (fun r => m * r < X ∧ Y_u < H - m * r ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)| ≤
      (4 * (4 : ℝ) ^ K₀ * C_gen + 1) * (H : ℝ) / L ^ A := by
  classical
  intro L z W A_in M_set f_B_exact huni_bound
  let P_u : ℝ := 2 * (A + C_β + 12)
  let P_K_U : ℝ := 4 * (A + C_β + 12)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hLpos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hδ : 0 < δ := by rw [hδ_eq]; positivity
  have hH14_ge4 : (4 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (4 : ℝ) ≤ L ^ (P_K_U + 4) := by
      have : (1 : ℝ) ≤ P_K_U + 4 := by simp only [P_K_U]; linarith
      exact le_trans (by linarith : (4 : ℝ) ≤ L) (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 this)
    exact le_trans h1 hLPKU4_le_H14
  have hH12_eq : (H : ℝ) ^ ((1 : ℝ) / 2) = ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hHpos.le]; congr 1; norm_num
  let step_U := H / K_U + 1
  let U_pt : ℕ → ℕ := fun i => min (H - 1) (Y_u + i * step_U)
  let R_set : ℕ → ℕ → Finset ℕ := fun X' m =>
    (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X' ∧ patBlock ε H J (H - m * r))
  let f_B_approx : ℕ → ℕ → ℝ := fun U_lo u => (ArithmeticFunction.moebius u : ℝ) *
    ∑ d' ∈ u.divisors,
      if ((U_lo : ℝ) / (2 * Real.sqrt (H : ℝ)) ≤ (d' : ℝ) ∧ (d' : ℝ) ≤ (U_lo : ℝ) / Real.sqrt (H : ℝ)) ∧
         (B_hit ε H J' d').card < K₀ ∧ K₀ ≤ (B_hit ε H J' (u / d')).card
      then (1 : ℝ) else 0
  have hCaseB_bnd :
      ∑ i ∈ Finset.range K_U,
        |∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * (f_B_exact (H - m * r) - f_B_approx (U_pt i) (H - m * r))| ≤
        (H : ℝ) / L ^ A := by
    have hbnd := typeII_slice_boundary_err_ford (W := W) (K₀ := K₀) (Y_u := Y_u) (K_U := K_U)
      (ε := ε) (C_β := C_β) (δ := δ) hH4 hXH hYu1 hYu_lt hKU1 hδ hstep_le hJ'sub hJ'card
      (P_m := fun m => m = 1 ∨ z < (m.minFac : ℝ)) hb
    dsimp only at hbnd
    refine (le_of_eq ?_).trans (hbnd.trans ?_)
    · refine Finset.sum_congr rfl fun i _ => congrArg abs ?_
      refine Finset.sum_congr (by ext m; simp only [M_set, Finset.mem_filter]) fun m _ =>
        Finset.sum_congr (by ext r; simp only [Finset.mem_filter, U_pt, step_U]) fun r _ => ?_
      congr 1
    have hsqrtH_le : Real.sqrt (H : ℝ) ≤ (H : ℝ) / L ^ (P_K_U - P_u) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have h1 : L ^ (P_K_U - P_u) ≤ (H : ℝ) ^ ((1 : ℝ) / 2) := by
        have ha : L ^ (P_K_U - P_u) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
          le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by simp only [P_K_U, P_u]; linarith)) hLPKU4_le_H14
        rw [hH12_eq]; nlinarith
      calc Real.sqrt (H : ℝ) * L ^ (P_K_U - P_u)
          ≤ Real.sqrt (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = (H : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hHpos.le]
    have hF1 : 3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ) ≤ 14 * (H : ℝ) / L ^ (P_K_U - P_u) := by
      have h1 : 3 * δ * (H : ℝ) = 12 * (H : ℝ) / L ^ (P_K_U - P_u) := by rw [hδ_eq]; simp only [P_K_U, P_u, L]; ring
      have h2 : 12 * (H : ℝ) / L ^ (P_K_U - P_u) + 2 * ((H : ℝ) / L ^ (P_K_U - P_u)) =
          14 * (H : ℝ) / L ^ (P_K_U - P_u) := by ring
      linarith
    have hLp15 : (L + 1) ^ 15 ≤ (2 : ℝ) ^ 15 * L ^ (15 : ℝ) := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (L + 1) ^ 15 ≤ (2 * L) ^ 15 := pow_le_pow_left₀ (by linarith) (by linarith) 15
        _ = (2 : ℝ) ^ 15 * L ^ 15 := mul_pow 2 L 15
    have hrad : (3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ)) * (2 * (H : ℝ) * (L + 1) ^ 15) ≤
        ((H : ℝ) / (L ^ C_β * L ^ A)) ^ 2 := by
      have hPdiff : P_K_U - P_u = 2 * A + 2 * C_β + 24 := by simp only [P_K_U, P_u]; ring
      have h28 : 28 * (2 : ℝ) ^ 15 ≤ L ^ (9 : ℝ) := by
        have h9 : (10000 : ℝ) ^ (9 : ℕ) ≤ L ^ (9 : ℝ) := by
          rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (by norm_num) hL10000 9
        have hc : 28 * (2 : ℝ) ^ 15 ≤ (10000 : ℝ) ^ (9 : ℕ) := by norm_num
        linarith
      have hpow_eq : L ^ (P_K_U - P_u) = L ^ (2 * A + 2 * C_β) * (L ^ (9 : ℝ) * L ^ (15 : ℝ)) := by
        rw [hPdiff, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have hrhs : ((H : ℝ) / (L ^ C_β * L ^ A)) ^ 2 = (H : ℝ) ^ 2 / L ^ (2 * A + 2 * C_β) := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast (L ^ C_β), ← Real.rpow_mul hLpos.le,
          ← Real.rpow_natCast (L ^ A), ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
        congr 2; ring
      rw [hrhs]
      calc (3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ)) * (2 * (H : ℝ) * (L + 1) ^ 15)
          ≤ (14 * (H : ℝ) / L ^ (P_K_U - P_u)) * (2 * (H : ℝ) * ((2 : ℝ) ^ 15 * L ^ (15 : ℝ))) :=
            mul_le_mul hF1 (mul_le_mul_of_nonneg_left hLp15 (by positivity)) (by positivity) (by positivity)
        _ = (28 * (2 : ℝ) ^ 15 * L ^ (15 : ℝ)) * (H : ℝ) ^ 2 / L ^ (P_K_U - P_u) := by ring
        _ ≤ (L ^ (9 : ℝ) * L ^ (15 : ℝ)) * (H : ℝ) ^ 2 / L ^ (P_K_U - P_u) := by gcongr
        _ = (H : ℝ) ^ 2 / L ^ (2 * A + 2 * C_β) := by
            rw [hpow_eq]
            have h1 : L ^ (2 * A + 2 * C_β) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
            have h2 : L ^ (9 : ℝ) * L ^ (15 : ℝ) ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hLpos _).ne' (Real.rpow_pos_of_pos hLpos _).ne'
            field_simp [h1, h2]
    have hrt : Real.sqrt ((3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ)) * (2 * (H : ℝ) * (L + 1) ^ 15)) ≤
        (H : ℝ) / (L ^ C_β * L ^ A) := by
      have := Real.sqrt_le_sqrt hrad
      rwa [Real.sqrt_sq (by positivity)] at this
    calc L ^ C_β * Real.sqrt ((3 * δ * (H : ℝ) + 2 * Real.sqrt (H : ℝ)) * (2 * (H : ℝ) * (L + 1) ^ 15))
        ≤ L ^ C_β * ((H : ℝ) / (L ^ C_β * L ^ A)) := mul_le_mul_of_nonneg_left hrt (by positivity)
      _ = (H : ℝ) / L ^ A := by
          have h1 : L ^ C_β ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
          have h2 : L ^ A ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
          field_simp [h1, h2]
  have hCaseB_approx :
      ∑ i ∈ Finset.range K_U,
        |∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r)| ≤
        4 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A := by
    have hper_i : ∀ i ∈ Finset.range K_U,
        |∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r)| ≤
        2 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A_in := by
      intro i _
      let X_hi := min X (H - U_pt i)
      let X_lo := min X (H - U_pt (i + 1))
      have hXhi_le : X_hi ≤ H := le_trans (min_le_left _ _) hXH
      have hXlo_le : X_lo ≤ H := le_trans (min_le_left _ _) hXH
      have hU_le : U_pt i ≤ U_pt (i + 1) :=
        min_le_min le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right step_U (Nat.le_succ i)) Y_u)
      have hUhi_lt : U_pt (i + 1) < H := lt_of_le_of_lt (min_le_left _ _) (by omega)
      have hdiff_i :
          ∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
              m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r) =
          (∑ m ∈ M_set, ∑ r ∈ R_set X_hi m,
            (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r)) -
          (∑ m ∈ M_set, ∑ r ∈ R_set X_lo m,
            (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsub_R : R_set X_lo m ⊆ R_set X_hi m := fun r hr => by
          rcases Finset.mem_filter.mp hr with ⟨hrI, hlt, hpat⟩
          exact Finset.mem_filter.mpr ⟨hrI, by omega, hpat⟩
        have hsdiff : (Finset.Ioo (W ^ 2) H).filter (fun r =>
              m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)) =
            R_set X_hi m \ R_set X_lo m := by
          ext r; simp only [R_set, Finset.mem_filter, Finset.mem_sdiff, X_hi, X_lo]
          constructor
          · rintro ⟨hrI, hmrX, hgt, hle, hpat⟩
            exact ⟨⟨hrI, lt_min hmrX (by omega), hpat⟩, fun h => by have := h.2.1; omega⟩
          · rintro ⟨⟨hrI, hlt, hpat⟩, hnot⟩
            have h1 : m * r < X := lt_of_lt_of_le hlt (min_le_left _ _)
            have h2 : m * r < H - U_pt i := lt_of_lt_of_le hlt (min_le_right _ _)
            have h3 : ¬ (m * r < min X (H - U_pt (i + 1))) := fun h => hnot ⟨hrI, h, hpat⟩
            exact ⟨hrI, h1, by omega, by omega, hpat⟩
        rw [hsdiff, Finset.sum_sdiff_eq_sub hsub_R]
      have hbound_X' : ∀ X' : ℕ, X' ≤ H →
          |∑ m ∈ M_set, ∑ r ∈ R_set X' m,
            (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r)| ≤
          (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A_in := by
        intro X' hX'
        let lo_i := (U_pt i : ℝ) / (2 * Real.sqrt (H : ℝ))
        let hi_i := (U_pt i : ℝ) / Real.sqrt (H : ℝ)
        let Q_B : Finset ℕ → Finset ℕ → Prop := fun S₁ S₂ => S₁.card < K₀ ∧ K₀ ≤ S₂.card
        have hsum_B :
            ∑ m ∈ M_set, ∑ r ∈ R_set X' m,
              (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r) =
            ∑ J₀ ∈ J'.powersetCard K₀,
              ∑ m ∈ M_set, ∑ r ∈ R_set X' m,
                (ArithmeticFunction.moebius m : ℝ) * b r *
                  fDiv_uni ε H K₀ J' J₀ lo_i hi_i Q_B (H - m * r) := by
          have hpt : ∀ m ∈ M_set,
              ∑ r ∈ R_set X' m, (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r) =
              ∑ J₀ ∈ J'.powersetCard K₀, ∑ r ∈ R_set X' m,
                (ArithmeticFunction.moebius m : ℝ) * b r *
                  fDiv_uni ε H K₀ J' J₀ lo_i hi_i Q_B (H - m * r) := fun m _ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.mul_sum, sum_fDiv_uni_eq ε H K₀ J' lo_i hi_i Q_B (fun _ _ h => h.2)]
            congr 1; simp only [f_B_approx, lo_i, hi_i, Q_B]; congr 1
            refine Finset.sum_congr rfl fun d _ => by split_ifs <;> rfl
          rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
        rw [hsum_B]
        calc |∑ J₀ ∈ J'.powersetCard K₀, _|
            ≤ ∑ J₀ ∈ J'.powersetCard K₀, |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _J₀ ∈ J'.powersetCard K₀, (C_gen * (H : ℝ) / L ^ A_in) :=
              Finset.sum_le_sum fun J₀ hJ₀ => huni_bound J₀ hJ₀ X' hX' lo_i hi_i Q_B
          _ = ((J'.powersetCard K₀).card : ℝ) * (C_gen * (H : ℝ) / L ^ A_in) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 : ℝ) ^ K₀ * (C_gen * (H : ℝ) / L ^ A_in) := mul_le_mul_of_nonneg_right hPowCard_le (by positivity)
          _ = (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A_in := by ring
      rw [hdiff_i]
      have h1 := hbound_X' X_hi hXhi_le
      have h2 := hbound_X' X_lo hXlo_le
      have htri := abs_sub
        (∑ m ∈ M_set, ∑ r ∈ R_set X_hi m, (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r))
        (∑ m ∈ M_set, ∑ r ∈ R_set X_lo m, (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r))
      have hadd2 : (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A_in + (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A_in =
          2 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A_in := by ring
      linarith
    calc ∑ i ∈ Finset.range K_U, _
        ≤ ∑ _i ∈ Finset.range K_U, (2 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A_in) := Finset.sum_le_sum hper_i
      _ = (K_U : ℝ) * (2 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A_in) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * L ^ P_K_U) * (2 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A_in) :=
          mul_le_mul_of_nonneg_right hKU_le (by positivity)
      _ = 4 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ (A + 1) := by
          have hAin_eq : L ^ A_in = L ^ P_K_U * L ^ (A + 1) := by
            rw [← Real.rpow_add hLpos]; congr 1; simp only [A_in, P_K_U]; ring
          rw [hAin_eq]
          have h1 : L ^ P_K_U ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
          have h2 : L ^ (A + 1) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
          field_simp [h1, h2]; ring
      _ ≤ 4 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A := by
          have hle : (H : ℝ) / L ^ (A + 1) ≤ (H : ℝ) / L ^ A :=
            div_le_div_of_nonneg_left hHpos.le (Real.rpow_pos_of_pos hLpos A)
              (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
          have h1 : 4 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ (A + 1) =
              (4 * (4 : ℝ) ^ K₀ * C_gen) * ((H : ℝ) / L ^ (A + 1)) := by ring
          have h2 : 4 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A =
              (4 * (4 : ℝ) ^ K₀ * C_gen) * ((H : ℝ) / L ^ A) := by ring
          rw [h1, h2]; exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hpart_hi :
      ∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
          (fun r => m * r < X ∧ Y_u < H - m * r ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r) =
      ∑ i ∈ Finset.range K_U, ∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
          (fun r => m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).1; omega
    let F_mr : ℕ → ℝ := fun u =>
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r) ∧ H - m * r = u),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)
    have hL :
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
            (fun r => m * r < X ∧ Y_u < H - m * r ∧ patBlock ε H J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r) =
        ∑ u ∈ Finset.Ioc Y_u (H - 1), F_mr u := by
      have hmaps : ∀ r ∈ (Finset.Ioo (W ^ 2) H).filter
          (fun r => m * r < X ∧ Y_u < H - m * r ∧ patBlock ε H J (H - m * r)),
          H - m * r ∈ Finset.Ioc Y_u (H - 1) := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrI, _, hgt, _⟩
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioo.mp hrI).1; omega
        have hmr1 : 1 ≤ m * r := Nat.mul_pos hm1 hr1
        exact Finset.mem_Ioc.mpr ⟨hgt, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huY : Y_u < u := (Finset.mem_Ioc.mp hu).1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hrI, hmrX, _, hpat⟩, heq⟩; exact ⟨hrI, hmrX, hpat, heq⟩
      · rintro ⟨hrI, hmrX, hpat, heq⟩; exact ⟨⟨hrI, hmrX, heq ▸ huY, hpat⟩, heq⟩
    have hR : ∀ i ∈ Finset.range K_U,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
            (fun r => m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r) =
        ∑ u ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)), F_mr u := by
      intro i _
      have hmaps : ∀ r ∈ (Finset.Ioo (W ^ 2) H).filter
          (fun r => m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          H - m * r ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)) := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨_, _, hgt, hle, _⟩
        exact Finset.mem_Ioc.mpr ⟨hgt, hle⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun u hu => ?_
      rcases Finset.mem_Ioc.mp hu with ⟨hu1, hu2⟩
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hrI, hmrX, _, _, hpat⟩, heq⟩; exact ⟨hrI, hmrX, hpat, heq⟩
      · rintro ⟨hrI, hmrX, hpat, heq⟩; exact ⟨⟨hrI, hmrX, heq ▸ hu1, heq ▸ hu2, hpat⟩, heq⟩
    rw [hL, Finset.sum_congr rfl hR]
    exact u_slice_partition_Ioc hH4 (by omega) hKU1 F_mr
  rw [hpart_hi]
  have htri_sum :
      |∑ i ∈ Finset.range K_U, ∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
          (fun r => m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)| ≤
      (∑ i ∈ Finset.range K_U,
        |∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * (f_B_exact (H - m * r) - f_B_approx (U_pt i) (H - m * r))|) +
      (∑ i ∈ Finset.range K_U,
        |∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r)|) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hdecomp :
        (∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)) =
        (∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * (f_B_exact (H - m * r) - f_B_approx (U_pt i) (H - m * r))) +
        (∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r =>
            m * r < X ∧ U_pt i < H - m * r ∧ H - m * r ≤ U_pt (i + 1) ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_approx (U_pt i) (H - m * r)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hdecomp]
    exact abs_add_le _ _
  have hsum_eq : (H : ℝ) / L ^ A + 4 * (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A =
      (4 * (4 : ℝ) ^ K₀ * C_gen + 1) * (H : ℝ) / L ^ A := by ring
  linarith [htri_sum, hCaseB_bnd, hCaseB_approx, hsum_eq]

open Classical in
private lemma reflected_typeII_ford_combine {H X K₀ : ℕ} {ε C_β A C_gen : ℝ}
    (hH : 16 ≤ H) (hXH : X ≤ H) (hCβ : 0 < C_β) (hA : 0 < A) (hCgen : 0 < C_gen)
    (hL10000 : (10000 : ℝ) ≤ Real.log (H : ℝ))
    (hLPKU4_le_H14 : (Real.log (H : ℝ)) ^ (4 * (A + C_β + 12) + 4) ≤ (H : ℝ) ^ ((1 : ℝ) / 4))
    {J J' : Finset ℕ} (hJ'sub : J' ⊆ J) (hJ'card : J'.card = 2 * K₀)
    {b : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let A_in : ℝ := A + 4 * (A + C_β + 12) + 1
    (∀ J₀ ∈ J'.powersetCard K₀, ∀ X' : ℕ, X' ≤ H →
      ∀ (lo hi : ℝ) (Q_div : Finset ℕ → Finset ℕ → Prop),
        |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X' ∧ patBlock ε H J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * fDiv_uni ε H K₀ J' J₀ lo hi Q_div (H - m * r)| ≤
          C_gen * (H : ℝ) / L ^ A_in) →
    |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * gMid H (H - m * r)| ≤
      (5 * (4 : ℝ) ^ K₀ * C_gen + 2) * (H : ℝ) / L ^ A := by
  classical
  intro L z W A_in huni_bound
  let P_u : ℝ := 2 * (A + C_β + 12)
  let P_K_U : ℝ := 4 * (A + C_β + 12)
  have hH4 : 4 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hLpos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hPowCard_le : ((J'.powersetCard K₀).card : ℝ) ≤ (4 : ℝ) ^ K₀ := by
    have hsub : J'.powersetCard K₀ ⊆ J'.powerset := fun s hs =>
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
    have h1 : (J'.powersetCard K₀).card ≤ J'.powerset.card := Finset.card_le_card hsub
    rw [Finset.card_powerset, hJ'card] at h1
    have h2 : (2 ^ (2 * K₀) : ℕ) = 4 ^ K₀ := by rw [pow_mul]; norm_num
    rw [h2] at h1
    exact_mod_cast h1
  let f_A : ℕ → ℝ := fun u => (ArithmeticFunction.moebius u : ℝ) *
    ∑ d ∈ u.divisors,
      if (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ)) ∧
         K₀ ≤ (B_hit ε H J' (u / d)).card
      then (1 : ℝ) else 0
  let f_B_exact : ℕ → ℝ := fun u => (ArithmeticFunction.moebius u : ℝ) *
    ∑ d ∈ u.divisors,
      if (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ)) ∧
         (B_hit ε H J' (u / d)).card < K₀
      then (1 : ℝ) else 0
  have hgMid_split : ∀ u : ℕ, gMid H u = f_A u + f_B_exact u := fun u => by
    unfold gMid tauMid
    simp only [f_A, f_B_exact]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    have hcard_sum :
        ((u.divisors.filter (fun d : ℕ => Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ))).card : ℝ) =
        ∑ d ∈ u.divisors, if Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h1 : Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ)
    · by_cases h2 : K₀ ≤ (B_hit ε H J' (u / d)).card
      · have hnot : ¬ (B_hit ε H J' (u / d)).card < K₀ := by omega
        simp [h1, h2, hnot]
      · have hlt : (B_hit ε H J' (u / d)).card < K₀ := by omega
        simp [h1, h2, hlt]
    · simp [h1]
  let M_set := (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))
  let R_set : ℕ → ℕ → Finset ℕ := fun X' m =>
    (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X' ∧ patBlock ε H J (H - m * r))
  have hCaseA :
      |∑ m ∈ M_set, ∑ r ∈ R_set X m, (ArithmeticFunction.moebius m : ℝ) * b r * f_A (H - m * r)| ≤
        (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A := by
    have hsum_A :
        ∑ m ∈ M_set, ∑ r ∈ R_set X m, (ArithmeticFunction.moebius m : ℝ) * b r * f_A (H - m * r) =
        ∑ J₀ ∈ J'.powersetCard K₀,
          ∑ m ∈ M_set, ∑ r ∈ R_set X m,
            (ArithmeticFunction.moebius m : ℝ) * b r *
              fDiv_uni ε H K₀ J' J₀ (Real.sqrt (H : ℝ)) (2 * Real.sqrt (H : ℝ))
                (fun _ S₂ => K₀ ≤ S₂.card) (H - m * r) := by
      have hpt : ∀ m ∈ M_set,
          ∑ r ∈ R_set X m, (ArithmeticFunction.moebius m : ℝ) * b r * f_A (H - m * r) =
          ∑ J₀ ∈ J'.powersetCard K₀, ∑ r ∈ R_set X m,
            (ArithmeticFunction.moebius m : ℝ) * b r *
              fDiv_uni ε H K₀ J' J₀ (Real.sqrt (H : ℝ)) (2 * Real.sqrt (H : ℝ))
                (fun _ S₂ => K₀ ≤ S₂.card) (H - m * r) := fun m _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum, sum_fDiv_uni_eq ε H K₀ J' (Real.sqrt (H : ℝ)) (2 * Real.sqrt (H : ℝ))
          (fun _ S₂ => K₀ ≤ S₂.card) (fun _ _ h => h)]
        congr 1; simp only [f_A]; congr 1
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> rfl
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    rw [hsum_A]
    have hLA_le : (H : ℝ) / L ^ A_in ≤ (H : ℝ) / L ^ A :=
      div_le_div_of_nonneg_left hHpos.le (Real.rpow_pos_of_pos hLpos A)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by simp only [A_in]; linarith))
    calc |∑ J₀ ∈ J'.powersetCard K₀, _|
        ≤ ∑ J₀ ∈ J'.powersetCard K₀, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J₀ ∈ J'.powersetCard K₀, (C_gen * (H : ℝ) / L ^ A_in) :=
          Finset.sum_le_sum fun J₀ hJ₀ =>
            huni_bound J₀ hJ₀ X hXH (Real.sqrt (H : ℝ)) (2 * Real.sqrt (H : ℝ)) (fun _ S₂ => K₀ ≤ S₂.card)
      _ = ((J'.powersetCard K₀).card : ℝ) * (C_gen * (H : ℝ) / L ^ A_in) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ K₀ * (C_gen * (H : ℝ) / L ^ A_in) :=
          mul_le_mul_of_nonneg_right hPowCard_le (by positivity)
      _ = (4 : ℝ) ^ K₀ * C_gen * ((H : ℝ) / L ^ A_in) := by ring
      _ ≤ (4 : ℝ) ^ K₀ * C_gen * ((H : ℝ) / L ^ A) := mul_le_mul_of_nonneg_left hLA_le (by positivity)
      _ = (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A := by ring
  let Y_u : ℕ := ⌊(H : ℝ) / L ^ P_u⌋₊
  let K_U : ℕ := ⌈L ^ P_K_U⌉₊
  have hH14_ge4 : (4 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (4 : ℝ) ≤ L ^ (P_K_U + 4) := by
      have : (1 : ℝ) ≤ P_K_U + 4 := by simp only [P_K_U]; linarith
      exact le_trans (by linarith : (4 : ℝ) ≤ L) (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 this)
    exact le_trans h1 hLPKU4_le_H14
  have hH12_eq : (H : ℝ) ^ ((1 : ℝ) / 2) = ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hHpos.le]; congr 1; norm_num
  have hLPu_le_H14 : L ^ P_u ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by simp only [P_u]; linarith)) hLPKU4_le_H14
  have hLPKU_le_H14 : L ^ P_K_U ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hLPKU4_le_H14
  have hYu_ge_half : (H : ℝ) / (2 * L ^ P_u) ≤ (Y_u : ℝ) := by
    have hdiv_ge : (H : ℝ) ^ ((3 : ℝ) / 4) ≤ (H : ℝ) / L ^ P_u := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have h1 : (H : ℝ) ^ ((3 : ℝ) / 4) * L ^ P_u ≤ (H : ℝ) ^ ((3 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hLPu_le_H14 (Real.rpow_pos_of_pos hHpos _).le
      rwa [← Real.rpow_add hHpos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one] at h1
    have hH34_ge2 : (2 : ℝ) ≤ (H : ℝ) ^ ((3 : ℝ) / 4) := by
      have : (H : ℝ) ^ ((3 : ℝ) / 4) = (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hHpos]; congr 1; norm_num
      rw [this, hH12_eq]; nlinarith
    have hlt := Nat.lt_floor_add_one ((H : ℝ) / L ^ P_u)
    have hhalf : (H : ℝ) / (2 * L ^ P_u) = ((H : ℝ) / L ^ P_u) / 2 := by ring
    linarith
  have hYu_le_div : (Y_u : ℝ) ≤ (H : ℝ) / L ^ P_u := Nat.floor_le (by positivity)
  have hYu1 : 1 ≤ Y_u := by
    have h1 : (1 : ℝ) ≤ (Y_u : ℝ) := by
      have hH34 : (H : ℝ) ^ ((3 : ℝ) / 4) ≤ (H : ℝ) / L ^ P_u := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
        have h1 : (H : ℝ) ^ ((3 : ℝ) / 4) * L ^ P_u ≤ (H : ℝ) ^ ((3 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hLPu_le_H14 (Real.rpow_pos_of_pos hHpos _).le
        rwa [← Real.rpow_add hHpos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one] at h1
      have h2 : (4 : ℝ) ≤ (H : ℝ) ^ ((3 : ℝ) / 4) := by
        have : (H : ℝ) ^ ((3 : ℝ) / 4) = (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hHpos]; congr 1; norm_num
        rw [this, hH12_eq]; nlinarith
      have hhalf : (H : ℝ) / (2 * L ^ P_u) = ((H : ℝ) / L ^ P_u) / 2 := by ring
      linarith
    exact_mod_cast h1
  have hYu_lt : Y_u < H := by
    have hLbig : (2 : ℝ) ≤ L ^ P_u := by
      have : (1 : ℝ) ≤ P_u := by simp only [P_u]; linarith
      exact le_trans (by linarith : (2 : ℝ) ≤ L) (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 this)
    have : (Y_u : ℝ) < (H : ℝ) := by
      have h1 : (H : ℝ) / L ^ P_u ≤ (H : ℝ) / 2 := div_le_div_of_nonneg_left hHpos.le (by norm_num) hLbig
      linarith
    exact_mod_cast this
  have hKU1 : 1 ≤ K_U := by
    have : (1 : ℝ) ≤ L ^ P_K_U := Real.one_le_rpow hL1 (by simp only [P_K_U]; positivity)
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have hKU_ge : L ^ P_K_U ≤ (K_U : ℝ) := Nat.le_ceil _
  have hKU_le : (K_U : ℝ) ≤ 2 * L ^ P_K_U := by
    have h1 : (1 : ℝ) ≤ L ^ P_K_U := Real.one_le_rpow hL1 (by simp only [P_K_U]; positivity)
    have h2 := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hLpos P_K_U).le
    linarith
  have hKU_le_H : K_U ≤ H := by
    have h1 : (K_U : ℝ) ≤ 2 * (H : ℝ) ^ ((1 : ℝ) / 4) := by linarith
    have h2 : 2 * (H : ℝ) ^ ((1 : ℝ) / 4) ≤ (H : ℝ) := by
      have hprod : (H : ℝ) = ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
        rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hHpos.le]; norm_num
      have hsq_ge16 : (16 : ℝ) ≤ ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
      have h4_eq : ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      have h4_ge : 16 * ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
        rw [h4_eq]; nlinarith
      nlinarith
    exact_mod_cast le_trans h1 h2
  let step_U := H / K_U + 1
  let δ : ℝ := 4 / L ^ (P_K_U - P_u)
  have hδ : 0 < δ := by simp only [δ]; positivity
  have hstep_le : (step_U : ℝ) ≤ δ * (Y_u : ℝ) := by
    have hHKU_ge1 : (1 : ℝ) ≤ (H : ℝ) / (K_U : ℝ) := by
      rw [one_le_div (by exact_mod_cast hKU1)]; exact_mod_cast hKU_le_H
    have hst1 : (step_U : ℝ) ≤ 2 * ((H : ℝ) / (K_U : ℝ)) := by
      simp only [step_U, Nat.cast_add, Nat.cast_one]
      have hdiv : ((H / K_U : ℕ) : ℝ) ≤ (H : ℝ) / (K_U : ℝ) := Nat.cast_div_le
      linarith
    have hst2 : 2 * ((H : ℝ) / (K_U : ℝ)) ≤ 2 * (H : ℝ) / L ^ P_K_U := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hHpos.le (Real.rpow_pos_of_pos hLpos _) hKU_ge) (by norm_num)
    have hδYu : 2 * (H : ℝ) / L ^ P_K_U ≤ δ * (Y_u : ℝ) := by
      have hsplit : L ^ P_K_U = L ^ (P_K_U - P_u) * L ^ P_u := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      have hprod : δ * ((H : ℝ) / (2 * L ^ P_u)) = 2 * (H : ℝ) / L ^ P_K_U := by
        simp only [δ]; rw [hsplit]
        have h1 : L ^ (P_K_U - P_u) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
        have h2 : L ^ P_u ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
        field_simp [h1, h2]; ring
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hYu_ge_half hδ.le
    exact (hst1.trans hst2).trans hδYu
  have hfB_abs : ∀ u, |f_B_exact u| ≤ (tauK 2 u : ℝ) := fun u => by
    simp only [f_B_exact]
    rw [abs_mul, tauK_two]
    have h1 : |∑ d ∈ u.divisors,
        if (Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ)) ∧
           (B_hit ε H J' (u / d)).card < K₀
        then (1 : ℝ) else 0| ≤ (u.divisors.card : ℝ) := by
      calc |∑ d ∈ u.divisors, _|
          ≤ ∑ d ∈ u.divisors, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ u.divisors, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (u.divisors.card : ℝ) := by simp
    exact (mul_le_mul (abs_moebius_real_le_one u) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hCaseB_small :
      |∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
          (fun r => m * r < X ∧ H - m * r ≤ Y_u ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)| ≤ (H : ℝ) / L ^ A := by
    have hsm := typeII_small_u_tail_ford (W := W) (Y_u := Y_u) (C_β := C_β) hH4 hXH hYu_lt
      (P_m := fun m => m = 1 ∨ z < (m.minFac : ℝ)) (P_u := patBlock ε H J) hb hfB_abs
    dsimp only at hsm
    refine (le_of_eq ?_).trans (hsm.trans ?_)
    · congr 1
      refine Finset.sum_congr (by ext m; simp only [M_set, Finset.mem_filter]) fun m _ =>
        Finset.sum_congr (by ext r; simp only [Finset.mem_filter]) fun _ _ => rfl
    have hsqrtYu : Real.sqrt (Y_u : ℝ) * Real.sqrt (H : ℝ) ≤ (H : ℝ) / L ^ (A + C_β + 12) := by
      have h1 : Real.sqrt (Y_u : ℝ) ≤ Real.sqrt ((H : ℝ) / L ^ P_u) := Real.sqrt_le_sqrt hYu_le_div
      have h2 : L ^ P_u = (L ^ (A + C_β + 12)) ^ 2 := by
        rw [← Real.rpow_natCast (L ^ (A + C_β + 12)), ← Real.rpow_mul hLpos.le]; congr 1; simp only [P_u]; ring
      have h3 : Real.sqrt ((H : ℝ) / L ^ P_u) * Real.sqrt (H : ℝ) = (H : ℝ) / L ^ (A + C_β + 12) := by
        rw [h2, Real.sqrt_div hHpos.le, Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le, div_mul_eq_mul_div,
          Real.mul_self_sqrt hHpos.le]
      exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq h3
    have hLp3 : (L + 1) ^ 3 ≤ 8 * L ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : L + 1 ≤ 2 * L := by linarith
      calc (L + 1) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
        _ = 8 * L ^ 3 := by ring
    have hkill : L ^ C_β * (8 * L ^ (3 : ℝ)) ≤ L ^ (C_β + 12) := by
      have h8 : (8 : ℝ) ≤ L ^ (9 : ℝ) := by
        have : (1 : ℝ) ≤ (9 : ℝ) := by norm_num
        exact le_trans (by linarith : (8 : ℝ) ≤ L) (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 this)
      calc L ^ C_β * (8 * L ^ (3 : ℝ))
          = 8 * (L ^ C_β * L ^ (3 : ℝ)) := by ring
        _ ≤ L ^ (9 : ℝ) * (L ^ C_β * L ^ (3 : ℝ)) := mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = L ^ (C_β + 12) := by
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    have hsplit_pow : L ^ (A + C_β + 12) = L ^ (C_β + 12) * L ^ A := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    calc L ^ C_β * Real.sqrt (Y_u : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ 3
        = L ^ C_β * (Real.sqrt (Y_u : ℝ) * Real.sqrt (H : ℝ)) * (L + 1) ^ 3 := by ring
      _ ≤ L ^ C_β * ((H : ℝ) / L ^ (A + C_β + 12)) * (8 * L ^ (3 : ℝ)) := by gcongr
      _ = (L ^ C_β * (8 * L ^ (3 : ℝ))) * ((H : ℝ) / L ^ (A + C_β + 12)) := by ring
      _ ≤ L ^ (C_β + 12) * ((H : ℝ) / L ^ (A + C_β + 12)) := mul_le_mul_of_nonneg_right hkill (by positivity)
      _ = (H : ℝ) / L ^ A := by
          rw [hsplit_pow]
          have h1 : L ^ (C_β + 12) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
          have h2 : L ^ A ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
          field_simp [h1, h2]
  have hCaseB_hi :
      |∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
          (fun r => m * r < X ∧ Y_u < H - m * r ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)| ≤
        (4 * (4 : ℝ) ^ K₀ * C_gen + 1) * (H : ℝ) / L ^ A := by
    have hhi := reflected_typeII_ford_caseB_hi (K₀ := K₀) (Y_u := Y_u) (K_U := K_U) (ε := ε) (δ := δ)
      hH4 hXH hCβ hA hCgen hL10000 hLPKU4_le_H14 hYu1 hYu_lt hKU1 hKU_le rfl hstep_le
      hJ'sub hJ'card hPowCard_le hb (fun J₀ hJ₀ X' hX' lo hi Q_div => by
        refine (le_of_eq ?_).trans (huni_bound J₀ hJ₀ X' hX' lo hi Q_div)
        congr 1)
    dsimp only at hhi
    refine (le_of_eq ?_).trans hhi
    congr 1
  have hS_split :
      ∑ m ∈ M_set, ∑ r ∈ R_set X m, (ArithmeticFunction.moebius m : ℝ) * b r * gMid H (H - m * r) =
      (∑ m ∈ M_set, ∑ r ∈ R_set X m, (ArithmeticFunction.moebius m : ℝ) * b r * f_A (H - m * r)) +
      ((∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
          (fun r => m * r < X ∧ H - m * r ≤ Y_u ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)) +
       (∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
          (fun r => m * r < X ∧ Y_u < H - m * r ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r))) := by
    have hAB :
        ∑ m ∈ M_set, ∑ r ∈ R_set X m, (ArithmeticFunction.moebius m : ℝ) * b r * gMid H (H - m * r) =
        (∑ m ∈ M_set, ∑ r ∈ R_set X m, (ArithmeticFunction.moebius m : ℝ) * b r * f_A (H - m * r)) +
        (∑ m ∈ M_set, ∑ r ∈ R_set X m, (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [hgMid_split]; ring
    rw [hAB]; congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsp := Finset.sum_filter_add_sum_filter_not (R_set X m) (fun r => H - m * r ≤ Y_u)
      (fun r => (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r))
    rw [← hsp]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [R_set, Finset.mem_filter]; tauto
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [R_set, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hrI, hmrX, hpat⟩, hnot⟩; exact ⟨hrI, hmrX, by omega, hpat⟩
      · rintro ⟨hrI, hmrX, hgt, hpat⟩; exact ⟨⟨hrI, hmrX, hpat⟩, by omega⟩
  rw [hS_split]
  have htri1 := abs_add_le
    (∑ m ∈ M_set, ∑ r ∈ R_set X m, (ArithmeticFunction.moebius m : ℝ) * b r * f_A (H - m * r))
    ((∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
        (fun r => m * r < X ∧ H - m * r ≤ Y_u ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)) +
     (∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
        (fun r => m * r < X ∧ Y_u < H - m * r ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r)))
  have htri2 := abs_add_le
    (∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
        (fun r => m * r < X ∧ H - m * r ≤ Y_u ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r))
    (∑ m ∈ M_set, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter
        (fun r => m * r < X ∧ Y_u < H - m * r ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_B_exact (H - m * r))
  have htot : (4 : ℝ) ^ K₀ * C_gen * (H : ℝ) / L ^ A +
      ((H : ℝ) / L ^ A + (4 * (4 : ℝ) ^ K₀ * C_gen + 1) * (H : ℝ) / L ^ A) =
      (5 * (4 : ℝ) ^ K₀ * C_gen + 2) * (H : ℝ) / L ^ A := by ring
  linarith [htri1, htri2, hCaseA, hCaseB_small, hCaseB_hi, htot]

private lemma norm_sub_add_norm_le_real {S : ℝ} {M : ℂ} {B₁ B₂ : ℝ}
    (hS : 0 ≤ S) (h1 : ‖(S : ℂ) - M‖ ≤ B₁) (h2 : ‖M‖ ≤ B₂) : S ≤ B₁ + B₂ := by
  have htri : ‖(S : ℂ)‖ ≤ ‖(S : ℂ) - M‖ + ‖M‖ := by
    simpa [sub_add_cancel] using norm_add_le ((S : ℂ) - M) M
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] at htri
  linarith

open Classical in
private lemma reflected_typeII_ford_bound
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (C_β A : ℝ) (hCβ : 0 < C_β) (hA : 0 < A) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ (H X : ℕ), H₀ ≤ H → Even H → X ≤ H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        ∀ (J : Finset ℕ), J ∈ (Finset.range B).powersetCard (3 * (2 * K₀)) →
        ∀ (b : ℕ → ℝ), (∀ r, |b r| ≤ L ^ C_β) →
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * gMid H (H - m * r)| ≤
            C * (H : ℝ) / L ^ A := by
  classical
  obtain ⟨η, hη_smooth, hη_supp, hη_range, hη_part⟩ := exists_smooth_eta
  obtain ⟨ψ, hψ_smooth, hψ_one, hψ_zero, hψ_even, hψ_range⟩ := exists_smooth_psi
  let P_K_U : ℝ := 4 * (A + C_β + 12)
  let A_in : ℝ := A + P_K_U + 1
  have hAin : 0 < A_in := by simp only [A_in, P_K_U]; positivity
  let E_k : ℕ := 4 * 2 ^ 4 + 10
  let P_K : ℝ := 2 * (A_in + C_β + (E_k : ℝ) + 10)
  let A_Q : ℝ := 2 * (A_in + 2 * P_K + (E_k : ℝ) + 10)
  let P_sq : ℝ := A_in + 2 * P_K + C_β + (E_k : ℝ) + 15
  have hAQ : 0 < A_Q := by simp only [A_Q, P_K]; positivity
  obtain ⟨A₀, hA0, K₀, hK₀, C_min, hCmin, H_min, _, hmin_prop⟩ :=
    Conjectures.Goldbach.ChowlaMinorArcDeterminantForm ε hε0 hε1 C_β A_Q hCβ hAQ η hη_smooth hη_supp hη_range
      ψ hψ_smooth hψ_one hψ_zero hψ_even hψ_range
  obtain ⟨C_maj, hCmaj, H_maj, _, hmaj_prop⟩ :=
    Conjectures.Goldbach.ChowlaMajorArcBilinearForm ε hε0 hε1 A₀ hA0 K₀ hK₀ C_β A_Q hCβ hAQ η hη_smooth hη_supp hη_range
      ψ hψ_smooth hψ_one hψ_zero hψ_even hψ_range
  let C_Y : ℝ := C_maj + C_min
  have hCY : 0 < C_Y := by simp only [C_Y]; linarith
  let C_gen : ℝ := (2 : ℝ) ^ K₀ * (Real.sqrt C_Y + 1) + 4
  have hCgen : 0 < C_gen := by simp only [C_gen]; positivity
  let C_out : ℝ := 5 * (4 : ℝ) ^ K₀ * C_gen + 2
  have hCout : 0 < C_out := by simp only [C_out]; positivity
  obtain ⟨L_z, _, hLz⟩ := exists_rpow_le_exp_rpow (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)
    (by positivity : (0 : ℝ) ≤ 2 * A_in + 2 * C_β + 2 * (E_k : ℝ) + 3)
  obtain ⟨L_e1, _, hLe1⟩ := exists_rpow_le_exp_rpow (by positivity : (0 : ℝ) < ε / 8)
    (by simp only [P_sq, P_K]; positivity : (0 : ℝ) ≤ 2 * P_sq + 2)
  obtain ⟨L_100, _, hL100⟩ := exists_rpow_le_exp_rpow (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    (by simp only [P_K]; positivity : (0 : ℝ) ≤ P_K + 1)
  obtain ⟨L_u, _, hLu⟩ := exists_rpow_le_exp_rpow (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    (by simp only [P_K_U]; positivity : (0 : ℝ) ≤ P_K_U + 4)
  let L_base : ℝ := max 10000 (180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * 2 : ℕ) : ℝ) ^ 2)
  let L_thr : ℝ := max (max (max L_base L_z) (max L_e1 L_100)) (max L_u 10000)
  let H₀ : ℕ := max (max H_min H_maj) (max 16 (Nat.ceil (Real.exp L_thr)))
  refine ⟨K₀, hK₀, C_out, hCout, H₀, by omega, ?_⟩
  intro H X hH_ge hHeven hXH L B z W J hJ b hb
  have hH16 : 16 ≤ H := le_trans (le_trans (le_max_left 16 _) (le_max_right _ _)) hH_ge
  have hH : 4 ≤ H := by omega
  have hH_min : H_min ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH_ge
  have hH_maj : H_maj ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH_ge
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (H : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH_ge)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hLbase_H : L_base ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL_ge
  have hLz_H := hLz L (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hL_ge)
  have hLe1_H := hLe1 L (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hL_ge)
  have hL100_H := hL100 L (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hL_ge)
  have hLu_H : L ^ (P_K_U + 4) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) :=
    hLu L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge)
  have hL10000 : (10000 : ℝ) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  have hLpos : 0 < L := by linarith
  have hexp_half_le : Real.exp (L ^ ((1 : ℝ) / 2)) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hHpos]
    refine Real.exp_le_exp.mpr ?_
    have h4 : (4 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
      have : (4 : ℝ) ^ (2 : ℕ) ≤ (L ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hLpos.le]; norm_num; linarith
      exact le_of_pow_le_pow_left₀ (by decide) (Real.rpow_pos_of_pos hLpos _).le this
    have hmul : 4 * L ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hLpos _).le
    rw [← Real.rpow_add hLpos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  have hLPKU4_le_H14 : L ^ (P_K_U + 4) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := le_trans hLu_H hexp_half_le
  obtain ⟨J', hJ'mem, hJ'sub, hJ'spaced⟩ := extract_3spaced_subset hJ
  have hJ'card : J'.card = 2 * K₀ := (Finset.mem_powersetCard.mp hJ'mem).2
  have hJ'range : J' ⊆ Finset.range B := (Finset.mem_powersetCard.mp hJ'mem).1
  refine reflected_typeII_ford_combine hH16 hXH hCβ hA hCgen hL10000 hLPKU4_le_H14 hJ'sub hJ'card hb ?_
  intro J₀ hJ₀ X' hX' lo hi Q_div
  rcases Finset.mem_powersetCard.mp hJ₀ with ⟨hJ₀sub, hJ₀card⟩
  have hJ₀B : J₀ ∈ (Finset.range B).powersetCard K₀ :=
    Finset.mem_powersetCard.mpr ⟨hJ₀sub.trans hJ'range, hJ₀card⟩
  have hJ₀spaced : ∀ j₁ ∈ J₀, ∀ j₂ ∈ J₀, j₁ < j₂ → j₁ + 3 ≤ j₂ :=
    fun j₁ hj₁ j₂ hj₂ hlt => hJ'spaced j₁ (hJ₀sub hj₁) j₂ (hJ₀sub hj₂) hlt
  have hram := ramare_unified_ford (J := J) hH hε0 hε1 hK₀ hJ₀B hJ₀sub lo hi Q_div
  have hfq_bd : ∀ q, |fQ_uni ε H K₀ J J' J₀ lo hi Q_div q| ≤ (2 : ℝ) ^ K₀ * (tauK 2 q : ℝ) := fun q => by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K₀ := one_le_pow₀ (by norm_num)
    exact (abs_fQ_uni_le_tauK2 ε H K₀ J J' J₀ lo hi Q_div q).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) h1)
  refine typeII_dyadic_combine_gen (k_div := 2) (by norm_num) hH hX' hε0 hε1 hK₀ hCβ hAin hCY.le
    hLbase_H hLz_H hLe1_H hL100_H hη_supp hη_range hη_part hJ₀B hb
    (abs_fDiv_uni_le_tauK2 ε H K₀ J' J₀ lo hi Q_div) hfq_bd hram.1 hram.2 ?_
  intro M N₀ M₁ M₂ N₁ N₂ Y hM_H100 hN_H100 hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2
    hY1 hY_lo hY_hi hH_le_YMN
  have hβ_norm : ∀ n, ‖(b n : ℂ)‖ ≤ L ^ C_β := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hb n
  have hmin_b := hmin_prop H hH_min hHeven J₀ hJ₀B hJ₀spaced M N₀ M₁ M₂ N₁ N₂ Y
    hM_H100 hN_H100 hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2 hY1 hY_lo hY_hi hH_le_YMN (fun n => (b n : ℂ)) hβ_norm
  have hmaj_b := hmaj_prop H hH_maj hHeven J₀ hJ₀B hJ₀spaced M N₀ M₁ M₂ N₁ N₂ Y
    hM_H100 hN_H100 hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2 hY1 hY_lo hY_hi hH_le_YMN (fun n => (b n : ℂ)) hβ_norm
  exact (norm_sub_add_norm_le_real (Finset.sum_nonneg fun _ _ => sq_nonneg _) hmin_b hmaj_b).trans_eq
    (by simp only [C_Y]; ring)


/-! ## Section 5: Vaughan Identity, Abel Summation & Final Frozen Theorem -/

private lemma abel_sum_Ioo_identity (a b : ℕ) (hab : a + 2 ≤ b) (w F : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioo a b, w n * F n =
      w (b - 1) * (∑ n ∈ Finset.Ioo a b, F n) +
        ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * (∑ n ∈ Finset.Ioo a m, F n) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hbase : b = a + 1
    · subst hbase
      have h1 : Finset.Ioo a (a + 2) = {a + 1} := by ext x; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega
      have h2 : Finset.Ioo (a + 1) (a + 2) = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
      rw [h1, h2]; simp
    · have hab' : a + 2 ≤ b := by omega
      have hI1 : Finset.Ioo a (b + 1) = insert b (Finset.Ioo a b) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hI2 : Finset.Ioo (a + 1) (b + 1) = insert b (Finset.Ioo (a + 1) b) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hnb1 : b ∉ Finset.Ioo a b := by simp
      have hnb2 : b ∉ Finset.Ioo (a + 1) b := by simp
      rw [hI1, Finset.sum_insert hnb1, Finset.sum_insert hnb1, hI2, Finset.sum_insert hnb2,
        Nat.add_sub_cancel, ih hab']
      ring

private lemma sum_sub_pred_Ioo (a b : ℕ) (hab : a + 2 ≤ b) (w : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) = w (a + 1) - w (b - 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hbase : b = a + 1
    · subst hbase
      have h2 : Finset.Ioo (a + 1) (a + 2) = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
      rw [h2]; simp
    · have hab' : a + 2 ≤ b := by omega
      have hI2 : Finset.Ioo (a + 1) (b + 1) = insert b (Finset.Ioo (a + 1) b) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [hI2, Finset.sum_insert (by simp), Nat.add_sub_cancel, ih hab']
      ring

private lemma abel_summation_inv_log_real (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (F : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hpartial : ∀ X ∈ Finset.Icc a b, |∑ n ∈ Finset.Ioo a X, F n| ≤ M) :
    |∑ n ∈ Finset.Ioo a b, (1 / Real.log (n : ℝ)) * F n| ≤
      (1 / Real.log (a : ℝ)) * M := by
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  by_cases hsmall : b < a + 2
  · have hemp : Finset.Ioo a b = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity
  · have hab2 : a + 2 ≤ b := by omega
    let w : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
    have hw_pos : ∀ n, a ≤ n → 0 < w n := fun n hn => by
      simp only [w]
      exact div_pos one_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    have hw_anti : ∀ m n, a ≤ m → m ≤ n → w n ≤ w m := fun m n hm hmn => by
      simp only [w]
      exact div_le_div_of_nonneg_left zero_le_one
        (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmn))
    rw [abel_sum_Ioo_identity a b hab2 w F]
    have h1 : |w (b - 1) * ∑ n ∈ Finset.Ioo a b, F n| ≤ w (b - 1) * M := by
      rw [abs_mul, abs_of_pos (hw_pos (b - 1) (by omega))]
      exact mul_le_mul_of_nonneg_left (hpartial b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)) (hw_pos _ (by omega)).le
    have h2 : |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n| ≤
        (w (a + 1) - w (b - 1)) * M := by
      calc |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n|
          ≤ ∑ m ∈ Finset.Ioo (a + 1) b, |(w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * M := by
            refine Finset.sum_le_sum fun m hm => ?_
            rcases Finset.mem_Ioo.mp hm with ⟨hma, hmb⟩
            have hnn : 0 ≤ w (m - 1) - w m := sub_nonneg.mpr (hw_anti (m - 1) m (by omega) (by omega))
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hpartial m (Finset.mem_Icc.mpr ⟨by omega, hmb.le⟩)) hnn
        _ = (∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m)) * M := (Finset.sum_mul _ _ _).symm
        _ = (w (a + 1) - w (b - 1)) * M := by rw [sum_sub_pred_Ioo a b hab2 w]
    have hwa : w (a + 1) ≤ w a := hw_anti a (a + 1) le_rfl (by omega)
    calc |w (b - 1) * ∑ n ∈ Finset.Ioo a b, F n +
            ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n|
        ≤ |w (b - 1) * ∑ n ∈ Finset.Ioo a b, F n| +
            |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n| := abs_add_le _ _
      _ ≤ w (b - 1) * M + (w (a + 1) - w (b - 1)) * M := add_le_add h1 h2
      _ = w (a + 1) * M := by ring
      _ ≤ w a * M := mul_le_mul_of_nonneg_right hwa hM

private lemma abel_summation_log_real (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (G : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hpartial : ∀ X ∈ Finset.Icc a b, |∑ n ∈ Finset.Ioo a X, G n| ≤ M) :
    |∑ n ∈ Finset.Ioo a b, Real.log (n : ℝ) * G n| ≤
      2 * Real.log (b : ℝ) * M := by
  have hlogb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  by_cases hsmall : b < a + 2
  · have hemp : Finset.Ioo a b = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity
  · have hab2 : a + 2 ≤ b := by omega
    let w : ℕ → ℝ := fun n => Real.log (n : ℝ)
    have hw_nn : ∀ n, a ≤ n → 0 ≤ w n := fun n hn =>
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hw_mono : ∀ m n, a ≤ m → m ≤ n → w m ≤ w n := fun m n hm hmn =>
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmn)
    rw [abel_sum_Ioo_identity a b hab2 w G]
    have h1 : |w (b - 1) * ∑ n ∈ Finset.Ioo a b, G n| ≤ w (b - 1) * M := by
      rw [abs_mul, abs_of_nonneg (hw_nn (b - 1) (by omega))]
      exact mul_le_mul_of_nonneg_left (hpartial b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)) (hw_nn _ (by omega))
    have h2 : |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n| ≤
        (w (b - 1) - w (a + 1)) * M := by
      calc |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n|
          ≤ ∑ m ∈ Finset.Ioo (a + 1) b, |(w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioo (a + 1) b, (w m - w (m - 1)) * M := by
            refine Finset.sum_le_sum fun m hm => ?_
            rcases Finset.mem_Ioo.mp hm with ⟨hma, hmb⟩
            have hle : w (m - 1) ≤ w m := hw_mono (m - 1) m (by omega) (by omega)
            rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
            exact mul_le_mul_of_nonneg_left (hpartial m (Finset.mem_Icc.mpr ⟨by omega, hmb.le⟩))
              (sub_nonneg.mpr hle)
        _ = (∑ m ∈ Finset.Ioo (a + 1) b, (w m - w (m - 1))) * M := (Finset.sum_mul _ _ _).symm
        _ = (-(∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m))) * M := by
            congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
        _ = (w (b - 1) - w (a + 1)) * M := by rw [sum_sub_pred_Ioo a b hab2 w]; ring
    have hwb : w (b - 1) ≤ Real.log (b : ℝ) := hw_mono (b - 1) b (by omega) (by omega)
    have hwa0 : 0 ≤ w (a + 1) := hw_nn (a + 1) (by omega)
    calc |w (b - 1) * ∑ n ∈ Finset.Ioo a b, G n +
            ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n|
        ≤ |w (b - 1) * ∑ n ∈ Finset.Ioo a b, G n| +
            |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n| := abs_add_le _ _
      _ ≤ w (b - 1) * M + (w (b - 1) - w (a + 1)) * M := add_le_add h1 h2
      _ ≤ (2 * w (b - 1)) * M := by nlinarith
      _ ≤ (2 * Real.log (b : ℝ)) * M := mul_le_mul_of_nonneg_right (by linarith) hM

open Classical in
private lemma vaughan_vonMangoldt_identity (U n : ℕ) (hU : 1 ≤ U) (hn : U < n) :
    (ArithmeticFunction.vonMangoldt n : ℝ) =
      (∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ) * Real.log (n : ℝ)) -
      (∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) -
      (∑ q ∈ n.divisors.filter (· ≤ U ^ 2),
        ∑ d ∈ q.divisors.filter (fun d => d ≤ U ∧ q / d ≤ U),
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) +
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ U < n / m),
        (ArithmeticFunction.moebius m : ℝ) *
          ∑ b ∈ (n / m).divisors.filter (U < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  let T := (n.divisors ×ˢ n.divisors).filter (fun p => p.1 * p.2 ∣ n)
  let f : ℕ × ℕ → ℝ := fun p => (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.vonMangoldt p.2 : ℝ)
  have hsum_T : ∑ p ∈ T, f p = (ArithmeticFunction.vonMangoldt n : ℝ) := by
    have hmaps : ∀ p ∈ T, p.2 ∈ n.divisors := fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ b ∈ n.divisors,
        ∑ p ∈ T.filter (fun p => p.2 = b), f p =
          (ArithmeticFunction.vonMangoldt b : ℝ) * ∑ d ∈ (n / b).divisors, (ArithmeticFunction.moebius d : ℝ) := by
      intro b hb
      have hbn : b ∣ n := (Nat.mem_divisors.mp hb).1
      have hb0 : b ≠ 0 := (Nat.pos_of_mem_divisors hb).ne'
      have hnb0 : n / b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hbn) (by omega)).ne'
      have hbij : ∑ p ∈ T.filter (fun p => p.2 = b), f p =
          ∑ d ∈ (n / b).divisors, (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt b : ℝ) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          have hpT := (Finset.mem_filter.mp hp).1
          have hp2 : p.2 = b := (Finset.mem_filter.mp hp).2
          have hdvd : p.1 * b ∣ n := hp2 ▸ (Finset.mem_filter.mp hpT).2
          have hdvd' : p.1 ∣ n / b := by
            rw [Nat.dvd_div_iff_mul_dvd hbn]; rwa [mul_comm]
          exact Nat.mem_divisors.mpr ⟨hdvd', hnb0⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext heq (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2])
        · intro d hd
          have hdnb : d ∣ n / b := (Nat.mem_divisors.mp hd).1
          have hdbn : d * b ∣ n := by
            have h1 := (Nat.dvd_div_iff_mul_dvd hbn).mp hdnb; rwa [mul_comm] at h1
          have hdn : d ∣ n := dvd_trans (dvd_mul_right d b) hdbn
          refine ⟨(d, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn0⟩, hb⟩, hdbn⟩, rfl⟩, rfl⟩
        · intro p hp; simp only [f, (Finset.mem_filter.mp hp).2]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [Finset.sum_congr rfl hfib]
    have hsingle : ∑ b ∈ n.divisors, (ArithmeticFunction.vonMangoldt b : ℝ) *
          ∑ d ∈ (n / b).divisors, (ArithmeticFunction.moebius d : ℝ) =
        (ArithmeticFunction.vonMangoldt n : ℝ) * ∑ d ∈ (n / n).divisors, (ArithmeticFunction.moebius d : ℝ) := by
      refine Finset.sum_eq_single n ?_ (fun h => absurd (Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩) h)
      intro b hb hne
      rw [sum_moebius_divisors_real]
      have hnb_ne1 : n / b ≠ 1 := by
        intro h1
        have hbn : b ∣ n := (Nat.mem_divisors.mp hb).1
        have : n = b := by
          calc n = b * (n / b) := (Nat.mul_div_cancel' hbn).symm
            _ = b * 1 := by rw [h1]
            _ = b := mul_one b
        exact hne this.symm
      simp [hnb_ne1]
    rw [hsingle, Nat.div_self (by omega), sum_moebius_divisors_real]; simp
  let A := T.filter (fun p => p.1 ≤ U)
  let B := T.filter (fun p => p.2 ≤ U)
  let AB := T.filter (fun p => p.1 ≤ U ∧ p.2 ≤ U)
  let C := T.filter (fun p => U < p.1 ∧ U < p.2)
  have hpart : ∑ p ∈ T, f p = (∑ p ∈ A, f p) + (∑ p ∈ B, f p) - (∑ p ∈ AB, f p) + (∑ p ∈ C, f p) := by
    have hA : ∑ p ∈ A, f p = ∑ p ∈ T, if p.1 ≤ U then f p else 0 := Finset.sum_filter _ _
    have hB : ∑ p ∈ B, f p = ∑ p ∈ T, if p.2 ≤ U then f p else 0 := Finset.sum_filter _ _
    have hAB : ∑ p ∈ AB, f p = ∑ p ∈ T, if p.1 ≤ U ∧ p.2 ≤ U then f p else 0 := Finset.sum_filter _ _
    have hC : ∑ p ∈ C, f p = ∑ p ∈ T, if U < p.1 ∧ U < p.2 then f p else 0 := Finset.sum_filter _ _
    rw [hA, hB, hAB, hC, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1 ≤ U <;> by_cases h2 : p.2 ≤ U
    · have hn1 : ¬ U < p.1 := by omega
      simp [h1, h2, hn1]
    · have hgt2 : U < p.2 := by omega
      have hn1 : ¬ U < p.1 := by omega
      simp [h1, h2, hn1]
    · have hgt1 : U < p.1 := by omega
      have hn2 : ¬ U < p.2 := by omega
      simp [h1, h2, hn2]
    · have hgt1 : U < p.1 := by omega
      have hgt2 : U < p.2 := by omega
      simp [h1, h2, hgt1, hgt2]
  have hsum_A : ∑ p ∈ A, f p =
      (∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ) * Real.log (n : ℝ)) -
      (∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) := by
    have hmaps : ∀ p ∈ A, p.1 ∈ n.divisors.filter (· ≤ U) := fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
        (Finset.mem_filter.mp hp).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rcases Finset.mem_filter.mp hd with ⟨hdn, hdU⟩
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hdn).1
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hdn
    have hnd0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd0).ne'
    have hbij : ∑ p ∈ A.filter (fun p => p.1 = d), f p =
        (ArithmeticFunction.moebius d : ℝ) * ∑ b ∈ (n / d).divisors, (ArithmeticFunction.vonMangoldt b : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hpA := (Finset.mem_filter.mp hp).1
        have hp1 : p.1 = d := (Finset.mem_filter.mp hp).2
        have hdvd : d * p.2 ∣ n := hp1 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).2
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd_dvd).mpr hdvd, hnd0⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]) heq
      · intro b hb
        have hbd : b ∣ n / d := (Nat.mem_divisors.mp hb).1
        have hdbn : d * b ∣ n := (Nat.dvd_div_iff_mul_dvd hd_dvd).mp hbd
        have hbn : b ∣ n := dvd_trans (dvd_mul_left b d) hdbn
        refine ⟨(d, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hdn, Nat.mem_divisors.mpr ⟨hbn, hn0⟩⟩, hdbn⟩, hdU⟩,
          rfl⟩, rfl⟩
      · intro p hp; simp only [f, (Finset.mem_filter.mp hp).2]
    rw [hbij, ArithmeticFunction.vonMangoldt_sum]
    have hcast : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := Nat.cast_div hd_dvd (by exact_mod_cast hd0.ne')
    rw [hcast, Real.log_div (by exact_mod_cast hn0) (by exact_mod_cast hd0.ne')]; ring
  have hsum_B : ∑ p ∈ B, f p = 0 := by
    have hmaps : ∀ p ∈ B, p.2 ∈ n.divisors.filter (· ≤ U) := fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2,
        (Finset.mem_filter.mp hp).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_eq_zero fun b hb => ?_
    rcases Finset.mem_filter.mp hb with ⟨hbn, hbU⟩
    have hb_dvd : b ∣ n := (Nat.mem_divisors.mp hbn).1
    have hb0 : 0 < b := Nat.pos_of_mem_divisors hbn
    have hnb0 : n / b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hb_dvd) hb0).ne'
    have hbij : ∑ p ∈ B.filter (fun p => p.2 = b), f p =
        (ArithmeticFunction.vonMangoldt b : ℝ) * ∑ d ∈ (n / b).divisors, (ArithmeticFunction.moebius d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hpB := (Finset.mem_filter.mp hp).1
        have hp2 : p.2 = b := (Finset.mem_filter.mp hp).2
        have hdvd : p.1 * b ∣ n := hp2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hpB).1).2
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hb_dvd).mpr (by rwa [mul_comm]), hnb0⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2])
      · intro d hd
        have hdnb : d ∣ n / b := (Nat.mem_divisors.mp hd).1
        have hdbn : d * b ∣ n := by have h1 := (Nat.dvd_div_iff_mul_dvd hb_dvd).mp hdnb; rwa [mul_comm] at h1
        have hdn : d ∣ n := dvd_trans (dvd_mul_right d b) hdbn
        refine ⟨(d, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn0⟩, hbn⟩, hdbn⟩, hbU⟩,
          rfl⟩, rfl⟩
      · intro p hp; simp only [f, (Finset.mem_filter.mp hp).2]; ring
    rw [hbij, sum_moebius_divisors_real]
    have hnb_ne1 : n / b ≠ 1 := by
      intro h1
      have : n = b := by
        calc n = b * (n / b) := (Nat.mul_div_cancel' hb_dvd).symm
          _ = b * 1 := by rw [h1]
          _ = b := mul_one b
      omega
    simp [hnb_ne1]
  have hsum_AB : ∑ p ∈ AB, f p =
      ∑ q ∈ n.divisors.filter (· ≤ U ^ 2),
        ∑ d ∈ q.divisors.filter (fun d => d ≤ U ∧ q / d ≤ U),
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ) := by
    have hmaps : ∀ p ∈ AB, p.1 * p.2 ∈ n.divisors.filter (· ≤ U ^ 2) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpT, hp1U, hp2U⟩
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hpT).2, hn0⟩, ?_⟩
      calc p.1 * p.2 ≤ U * U := Nat.mul_le_mul hp1U hp2U
        _ = U ^ 2 := (sq U).symm
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun q hq => ?_
    rcases Finset.mem_filter.mp hq with ⟨hqn, _⟩
    have hq_dvd : q ∣ n := (Nat.mem_divisors.mp hqn).1
    have hq0 : q ≠ 0 := (Nat.pos_of_mem_divisors hqn).ne'
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpAB, hmul⟩
      rcases Finset.mem_filter.mp hpAB with ⟨hpT, hp1U, hp2U⟩
      have hp1pos : 0 < p.1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp hpT).1).1
      have hqd : q / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ hp1pos]
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, hq0⟩, hp1U, hqd ▸ hp2U⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hmul1 : p₁.1 * p₁.2 = q := (Finset.mem_filter.mp hp₁).2
      have hmul2 : p₂.1 * p₂.2 = q := (Finset.mem_filter.mp hp₂).2
      have hp1pos : 0 < p₁.1 := Nat.pos_of_mem_divisors
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
      exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1pos (by rw [hmul1, ← hmul2, heq]))
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdq, hdU, hqdU⟩
      have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hdq).1
      have hmul : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd
      have hdn : d ∣ n := dvd_trans hd_dvd hq_dvd
      have hqdn : q / d ∣ n := dvd_trans (Nat.div_dvd_of_dvd hd_dvd) hq_dvd
      refine ⟨(d, q / d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn0⟩, Nat.mem_divisors.mpr ⟨hqdn, hn0⟩⟩,
          hmul.symm ▸ hq_dvd⟩, hdU, hqdU⟩, hmul⟩, rfl⟩
    · intro p hp
      have hmul : p.1 * p.2 = q := (Finset.mem_filter.mp hp).2
      have hp1pos : 0 < p.1 := Nat.pos_of_mem_divisors
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1
      have hqd : q / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ hp1pos]
      simp only [f, hqd]
  have hsum_C : ∑ p ∈ C, f p =
      ∑ m ∈ n.divisors.filter (fun m => U < m ∧ U < n / m),
        (ArithmeticFunction.moebius m : ℝ) *
          ∑ b ∈ (n / m).divisors.filter (U < ·), (ArithmeticFunction.vonMangoldt b : ℝ) := by
    have hmaps : ∀ p ∈ C, p.1 ∈ n.divisors.filter (fun m => U < m ∧ U < n / m) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpT, hp1gt, hp2gt⟩
      have hp1m : p.1 ∈ n.divisors := (Finset.mem_product.mp (Finset.mem_filter.mp hpT).1).1
      have hp1dvd : p.1 ∣ n := (Nat.mem_divisors.mp hp1m).1
      have hp2dvd : p.2 ∣ n / p.1 := (Nat.dvd_div_iff_mul_dvd hp1dvd).mpr (Finset.mem_filter.mp hpT).2
      have hnmpos : 0 < n / p.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hp1dvd) (by omega)
      have hp2le : p.2 ≤ n / p.1 := Nat.le_of_dvd hnmpos hp2dvd
      exact Finset.mem_filter.mpr ⟨hp1m, hp1gt, lt_of_lt_of_le hp2gt hp2le⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases Finset.mem_filter.mp hm with ⟨hmn, hmU, hnmU⟩
    have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hmn).1
    have hnm0 : n / m ≠ 0 := by omega
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpC, hp1m⟩
      rcases Finset.mem_filter.mp hpC with ⟨hpT, _, hp2U⟩
      have hdvd : m * p.2 ∣ n := hp1m ▸ (Finset.mem_filter.mp hpT).2
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hm_dvd).mpr hdvd, hnm0⟩, hp2U⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]) heq
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbnm, hbU⟩
      have hmbn : m * b ∣ n := (Nat.dvd_div_iff_mul_dvd hm_dvd).mp (Nat.mem_divisors.mp hbnm).1
      have hbn : b ∣ n := dvd_trans (dvd_mul_left b m) hmbn
      refine ⟨(m, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hmn, Nat.mem_divisors.mpr ⟨hbn, hn0⟩⟩, hmbn⟩, hmU, hbU⟩, rfl⟩, rfl⟩
    · intro p hp; simp only [f, (Finset.mem_filter.mp hp).2]
  rw [← hsum_T, hpart, hsum_A, hsum_B, hsum_AB, hsum_C]
  ring

private lemma short_interval_tauK_bound (k H Y₀ : ℕ) (hk : 1 ≤ k) (hH : 4 ≤ H) (hY₀ : Y₀ < H) :
    ∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime, (tauK k (H - p) : ℝ) ≤
      Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k ^ 2) := by
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hsub : (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime ⊆ Finset.Ioo 0 (Y₀ + 1) := by
    intro p hp
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1 with ⟨h1, h2⟩
    exact Finset.mem_Ioo.mpr ⟨by omega, h2⟩
  have hle1 : ∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime, (tauK k (H - p) : ℝ) ≤
      ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioo 0 (Y₀ + 1)) (fun _ => (1 : ℝ))
    (fun n => (tauK k (H - n) : ℝ))
  have hF1 : ∑ _n ∈ Finset.Ioo 0 (Y₀ + 1), (1 : ℝ) ^ 2 = (Y₀ : ℝ) := by
    simp [Nat.card_Ioo]
  have hF2 : ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ (k ^ 2) := by
    have himg : (Finset.Ioo 0 (Y₀ + 1)).image (fun n => H - n) ⊆ Finset.Icc 1 H := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨n, hn, rfl⟩
      rcases Finset.mem_Ioo.mp hn with ⟨hn0, hnY⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun n => H - n) ((Finset.Ioo 0 (Y₀ + 1)) : Set ℕ) := by
      intro a ha b hb hab
      have haH : a ≤ H := by have := (Finset.mem_Ioo.mp ha).2; omega
      have hbH : b ≤ H := by have := (Finset.mem_Ioo.mp hb).2; omega
      dsimp only at hab; omega
    have htau := sum_tauK_sq_le k H hk
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at htau
    calc ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) ^ 2
        = ∑ u ∈ (Finset.Ioo 0 (Y₀ + 1)).image (fun n => H - n), (tauK k u : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun u : ℕ => (tauK k u : ℝ) ^ 2) (g := fun n => H - n)
            (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ u ∈ Finset.Icc 1 H, (tauK k u : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
      _ ≤ (H : ℝ) * (L + 1) ^ (k ^ 2 - 1) := htau
      _ ≤ (H : ℝ) * (L + 1) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)) (Nat.cast_nonneg _)
  have hsq : (∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ)) ^ 2 ≤
      (Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k ^ 2)) ^ 2 := by
    have hpow_le : (L + 1) ^ (k ^ 2) ≤ ((L + 1) ^ (k ^ 2)) ^ 2 := by
      have : (1 : ℝ) ≤ (L + 1) ^ (k ^ 2) := one_le_pow₀ (by linarith)
      nlinarith
    have hCS' : (∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ)) ^ 2 ≤
        (Y₀ : ℝ) * ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) ^ 2 := by simpa [hF1] using hCS
    have hrhs : (Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k ^ 2)) ^ 2 =
        (Y₀ : ℝ) * ((H : ℝ) * ((L + 1) ^ (k ^ 2)) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [hrhs]
    calc (∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ)) ^ 2
        ≤ (Y₀ : ℝ) * ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) ^ 2 := hCS'
      _ ≤ (Y₀ : ℝ) * ((H : ℝ) * (L + 1) ^ (k ^ 2)) := mul_le_mul_of_nonneg_left hF2 (Nat.cast_nonneg _)
      _ ≤ (Y₀ : ℝ) * ((H : ℝ) * ((L + 1) ^ (k ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact le_trans hle1 (le_of_sq_le_sq hsq (by positivity))

open Classical in
private lemma prime_power_tail_bound (k H Y₀ : ℕ) (hH : 4 ≤ H) (hY₀ : 1 ≤ Y₀)
    {M_div : ℝ} (hM : 0 ≤ M_div)
    (htau_rpow : ∀ u : ℕ, 1 ≤ u → (tauK k u : ℝ) ≤ M_div * (u : ℝ) ^ ((1 : ℝ) / 4)) :
    ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime),
      (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) ≤
      2 * M_div * (Real.log (H : ℝ)) ^ 2 * (H : ℝ) ^ ((3 : ℝ) / 4) := by
  classical
  set L := Real.log (H : ℝ)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  let PP := (Finset.Ioo Y₀ H).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have hrestrict : ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) =
      ∑ n ∈ PP, (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hnot => ?_
    · rcases Finset.mem_filter.mp hn with ⟨hnI, _, hnp⟩
      exact Finset.mem_filter.mpr ⟨hnI, hnp⟩
    · rcases Finset.mem_filter.mp hn with ⟨hnI, hnp⟩
      have hnotpp : ¬ IsPrimePow n := fun hpp => hnot (Finset.mem_filter.mpr ⟨hnI, hpp, hnp⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp, zero_mul]
  have hPP_sub : PP ⊆ (Finset.Icc 2 (Nat.sqrt H) ×ˢ Finset.Icc 2 (Nat.log 2 H)).image (fun pa => pa.1 ^ pa.2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hpp, hnp⟩
    rcases Finset.mem_Ioo.mp hnI with ⟨hnY, hnH⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, a, hp, ha0, rfl⟩
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      subst ha1; simp at hnp; exact hnp hp
    have hp_le : p ≤ Nat.sqrt H := by
      rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
        _ ≤ H := hnH.le
    have ha_le : a ≤ Nat.log 2 H := by
      have h2a : 2 ^ a < 2 ^ (Nat.log 2 H + 1) := by
        calc 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp.two_le a
          _ < H := hnH
          _ < 2 ^ (Nat.log 2 H + 1) := Nat.lt_pow_succ_log_self (by decide) H
      have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2a
      omega
    exact Finset.mem_image.mpr ⟨(p, a), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨ha2, ha_le⟩⟩, rfl⟩
  have hPP_card : (PP.card : ℝ) ≤ Real.sqrt (H : ℝ) * (2 * L) := by
    have hcard_nat : PP.card ≤ Nat.sqrt H * Nat.log 2 H := by
      calc PP.card ≤ ((Finset.Icc 2 (Nat.sqrt H) ×ˢ Finset.Icc 2 (Nat.log 2 H)).image (fun pa => pa.1 ^ pa.2)).card :=
            Finset.card_le_card hPP_sub
        _ ≤ (Finset.Icc 2 (Nat.sqrt H) ×ˢ Finset.Icc 2 (Nat.log 2 H)).card := Finset.card_image_le
        _ = (Finset.Icc 2 (Nat.sqrt H)).card * (Finset.Icc 2 (Nat.log 2 H)).card := Finset.card_product _ _
        _ ≤ Nat.sqrt H * Nat.log 2 H := Nat.mul_le_mul (by rw [Nat.card_Icc]; omega) (by rw [Nat.card_Icc]; omega)
    have hsqrt_le : (Nat.sqrt H : ℝ) ≤ Real.sqrt (H : ℝ) := by
      have h1 : ((Nat.sqrt H : ℕ) : ℝ) ^ 2 ≤ (H : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le H
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h2
    have hlog_le : (Nat.log 2 H : ℝ) ≤ 2 * L := by
      have hp : ((2 ^ Nat.log 2 H : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hp
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hmul : (Nat.log 2 H : ℝ) * (0.69 : ℝ) ≤ (Nat.log 2 H : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
      linarith
    calc (PP.card : ℝ) ≤ ((Nat.sqrt H * Nat.log 2 H : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (Nat.sqrt H : ℝ) * (Nat.log 2 H : ℝ) := by push_cast; rfl
      _ ≤ Real.sqrt (H : ℝ) * (2 * L) := mul_le_mul hsqrt_le hlog_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  rw [hrestrict]
  have hterm : ∀ n ∈ PP, (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) ≤
      L * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4)) := by
    intro n hn
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1 with ⟨hnY, hnH⟩
    have hn0 : 0 < n := by omega
    have hlam : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ L := by
      have h1 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℝ) :=
        Finset.single_le_sum (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)
      rw [ArithmeticFunction.vonMangoldt_sum] at h1
      exact le_trans h1 (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnH.le))
    have htau : (tauK k (H - n) : ℝ) ≤ M_div * (H : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 := htau_rpow (H - n) (by omega)
      have h2 : ((H - n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le H n) (by norm_num)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hM)
    exact mul_le_mul hlam htau (Nat.cast_nonneg _) (by linarith)
  have hH34 : Real.sqrt (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 4) = (H : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]; norm_num
  calc ∑ n ∈ PP, (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ)
      ≤ ∑ _n ∈ PP, (L * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4))) := Finset.sum_le_sum hterm
    _ = (PP.card : ℝ) * (L * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt (H : ℝ) * (2 * L)) * (L * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_right hPP_card (by positivity)
    _ = 2 * M_div * L ^ 2 * (Real.sqrt (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    _ = 2 * M_div * L ^ 2 * (H : ℝ) ^ ((3 : ℝ) / 4) := by rw [hH34]


open Classical in
private lemma vaughan_typeI_strip_bound {H X W Q : ℕ} {ε z C_I A : ℝ}
    (hH : 4 ≤ H) (hXH : X ≤ H) (hW2H : W ^ 2 + 1 ≤ H) (hQW4 : Q ≤ W ^ 4) (hCI : 0 ≤ C_I)
    (J : Finset ℕ)
    (a : ℕ → ℝ) (ha_bd : ∀ q ∈ Finset.Icc 1 Q, |a q| ≤ Real.log (H : ℝ))
    (hTypeI : ∀ X' : ℕ, X' ≤ H → ∀ a' : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 (W ^ 4), |a' q| ≤ Real.log (H : ℝ)) →
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X' ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          gMid H (H - q * h)| ≤ C_I * (H : ℝ) / (Real.log (H : ℝ)) ^ A) :
    |∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
      (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * gMid H (H - n)| ≤
      2 * C_I * (H : ℝ) / (Real.log (H : ℝ)) ^ A := by
  classical
  set L := Real.log (H : ℝ)
  have hLpos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_four_le hH)
  by_cases hle : X ≤ W ^ 2
  · have hemp : Finset.Ioo (W ^ 2) X = ∅ := Finset.Ioo_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty, abs_zero]
    positivity
  · have hW2X : W ^ 2 + 1 ≤ X := by omega
    let a' : ℕ → ℝ := fun q => if q ≤ Q ∧ (q = 1 ∨ z < (q.minFac : ℝ)) then a q else 0
    have ha'_bd : ∀ q ∈ Finset.Icc 1 (W ^ 4), |a' q| ≤ L := by
      intro q hq
      simp only [a']
      split_ifs with hc
      · exact ha_bd q (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, hc.1⟩)
      · rw [abs_zero]; exact hLpos.le
    have hprefix : ∀ Y : ℕ, Y ≤ H →
        ∑ n ∈ (Finset.Ioo 0 Y).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
          (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * gMid H (H - n) =
        ∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < Y ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
            gMid H (H - q * h) := by
      intro Y hYH
      let Pairs := (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter (fun p =>
        (p.1 ≤ Q ∧ (p.1 = 1 ∨ z < (p.1.minFac : ℝ))) ∧
        (p.1 * p.2 < Y ∧ (p.2 = 1 ∨ z < (p.2.minFac : ℝ)) ∧ patBlock ε H J (H - p.1 * p.2)))
      have hRHS : ∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < Y ∧
              (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
              gMid H (H - q * h) =
          ∑ p ∈ Pairs, a p.1 * gMid H (H - p.1 * p.2) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [a']
        split_ifs with hc
        · rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => by simp only [hc, true_and]
        · rw [zero_mul]; symm
          exact Finset.sum_eq_zero fun h _ => by simp only [hc, false_and, ↓reduceIte]
      rw [hRHS]
      have hmaps : ∀ p ∈ Pairs, p.1 * p.2 ∈
          (Finset.Ioo 0 Y).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, ⟨_, hp1R⟩, hmulY, hp2R, hpat⟩
        rcases Finset.mem_product.mp hpP with ⟨hq, hh⟩
        have hq1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hq).1
        have hh1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hh).1; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨Nat.mul_pos (by omega) (by omega), hmulY⟩,
          isRough_mul (by omega) (by omega) hp1R hp2R, hpat⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnR, hpat⟩
      rcases Finset.mem_Ioo.mp hnI with ⟨hn0, hnY⟩
      rw [Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpPairs, hmul⟩
        rcases Finset.mem_filter.mp hpPairs with ⟨_, ⟨hp1Q, _⟩, _⟩
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩, hp1Q⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hmul1 : p₁.1 * p₁.2 = n := (Finset.mem_filter.mp hp₁).2
        have hmul2 : p₂.1 * p₂.2 = n := (Finset.mem_filter.mp hp₂).2
        have hp1pos : 0 < p₁.1 := (Finset.mem_Icc.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1pos (by rw [hmul1, ← hmul2, heq]))
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdn, hdQ⟩
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hdn).1
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hdn
        have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hd_dvd) hdpos
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hndH : n / d < H := lt_of_le_of_lt (Nat.div_le_self n d) (lt_of_lt_of_le hnY hYH)
        have hdR : d = 1 ∨ z < (d.minFac : ℝ) := isRough_of_dvd hd_dvd hnR
        have hndR : n / d = 1 ∨ z < ((n / d).minFac : ℝ) := isRough_of_dvd (Nat.div_dvd_of_dvd hd_dvd) hnR
        refine ⟨(d, n / d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hdpos, le_trans hdQ hQW4⟩, Finset.mem_Ioo.mpr ⟨hndpos, hndH⟩⟩,
          ⟨hdQ, hdR⟩, hmul.symm ▸ hnY, hndR, hmul.symm ▸ hpat⟩, hmul⟩, rfl⟩
      · intro p hp; rw [(Finset.mem_filter.mp hp).2]
    have hsplit :
        ∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
          (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * gMid H (H - n) =
        (∑ n ∈ (Finset.Ioo 0 X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
          (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * gMid H (H - n)) -
        (∑ n ∈ (Finset.Ioo 0 (W ^ 2 + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
          (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * gMid H (H - n)) := by
      have hunion :
          (Finset.Ioo 0 X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)) =
          (Finset.Ioo 0 (W ^ 2 + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)) ∪
          (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
        constructor
        · rintro ⟨⟨h0, hX⟩, hP⟩
          by_cases hleW : n ≤ W ^ 2
          · exact Or.inl ⟨⟨h0, by omega⟩, hP⟩
          · exact Or.inr ⟨⟨by omega, hX⟩, hP⟩
        · rintro (⟨⟨h0, hW⟩, hP⟩ | ⟨⟨hW, hX⟩, hP⟩)
          · exact ⟨⟨h0, by omega⟩, hP⟩
          · exact ⟨⟨by omega, hX⟩, hP⟩
      have hdisj : Disjoint
          ((Finset.Ioo 0 (W ^ 2 + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)))
          ((Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n))) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have ha1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp h1).1).2
        have ha2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp h2).1).1
        omega
      rw [hunion, Finset.sum_union hdisj]; ring
    rw [hsplit, hprefix X hXH, hprefix (W ^ 2 + 1) hW2H]
    have h1 := hTypeI X hXH a' ha'_bd
    have h2 := hTypeI (W ^ 2 + 1) hW2H a' ha'_bd
    have htri := abs_sub
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          gMid H (H - q * h))
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < W ^ 2 + 1 ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          gMid H (H - q * h))
    have hadd : C_I * (H : ℝ) / L ^ A + C_I * (H : ℝ) / L ^ A = 2 * C_I * (H : ℝ) / L ^ A := by ring
    linarith

open Classical in
private lemma vaughan_rough_pat_bound {H X W : ℕ} {ε z C_I C_II : ℝ}
    (hH : 4 ≤ H) (hXH : X ≤ H) (hW1 : 1 ≤ W) (hW4H : W ^ 4 < H)
    (hCI : 0 ≤ C_I) (hCII : 0 ≤ C_II)
    (J : Finset ℕ)
    (hTypeI : ∀ X' : ℕ, X' ≤ H → ∀ a' : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 (W ^ 4), |a' q| ≤ Real.log (H : ℝ)) →
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X' ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          gMid H (H - q * h)| ≤ C_I * (H : ℝ) / (Real.log (H : ℝ)) ^ (14 : ℝ))
    (hTypeII : ∀ b : ℕ → ℝ, (∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ (1 : ℝ)) →
      |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * gMid H (H - m * r)| ≤
        C_II * (H : ℝ) / (Real.log (H : ℝ)) ^ (13 : ℝ)) :
    |∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
      (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n)| ≤
      (8 * C_I + C_II) * (H : ℝ) / (Real.log (H : ℝ)) ^ (13 : ℝ) := by
  classical
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : 0 < L := by linarith
  have hW2_pos : 1 ≤ W ^ 2 := by nlinarith
  have hW2_le_W4 : W ^ 2 ≤ W ^ 4 := by
    have : W ^ 4 = W ^ 2 * W ^ 2 := by ring
    nlinarith
  have hW2H : W ^ 2 + 1 ≤ H := by omega
  by_cases hle : X ≤ W ^ 2
  · have hemp : Finset.Ioo (W ^ 2) X = ∅ := Finset.Ioo_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty, abs_zero]; positivity
  · have hW2ltX : W ^ 2 < X := by omega
    let S_n := (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n))
    have hsplit :
        ∑ n ∈ S_n, (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n) =
        (∑ n ∈ S_n, Real.log (n : ℝ) * ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) *
          gMid H (H - n))) -
        (∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
          gMid H (H - n)) -
        (∑ n ∈ S_n, (∑ q ∈ n.divisors.filter (· ≤ W ^ 4),
          ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) *
          gMid H (H - n)) +
        (∑ n ∈ S_n, (∑ m ∈ n.divisors.filter (fun m => W ^ 2 < m ∧ W ^ 2 < n / m),
          (ArithmeticFunction.moebius m : ℝ) *
            ∑ b ∈ (n / m).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) *
          gMid H (H - n)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_gt : W ^ 2 < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1
      rw [vaughan_vonMangoldt_identity (W ^ 2) n hW2_pos hn_gt,
        show (W ^ 2) ^ 2 = W ^ 4 by ring]
      have hpull : (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (n : ℝ)) =
          Real.log (n : ℝ) * ∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [hpull]; ring
    have hL14_13 : (H : ℝ) / L ^ (14 : ℝ) ≤ (H : ℝ) / L ^ (13 : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hLpos _)
        (Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num))
    -- Term 1: log n * Type I
    have hT1 : |∑ n ∈ S_n, Real.log (n : ℝ) *
          ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) * gMid H (H - n))| ≤
        4 * C_I * (H : ℝ) / L ^ (13 : ℝ) := by
      let G : ℕ → ℝ := fun n =>
        if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n) then
          (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) * gMid H (H - n)
        else 0
      have hrewrite : ∑ n ∈ S_n, Real.log (n : ℝ) *
            ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) * gMid H (H - n)) =
          ∑ n ∈ Finset.Ioo (W ^ 2) X, Real.log (n : ℝ) * G n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by simp only [G]; split_ifs <;> ring
      rw [hrewrite]
      have hab := abel_summation_log_real (W ^ 2) X hW2_pos hW2ltX.le G (2 * C_I * (H : ℝ) / L ^ (14 : ℝ))
        (by positivity) (fun X' hX' => by
          have hX'H : X' ≤ H := le_trans (Finset.mem_Icc.mp hX').2 hXH
          have heq : ∑ n ∈ Finset.Ioo (W ^ 2) X', G n =
              ∑ n ∈ (Finset.Ioo (W ^ 2) X').filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
                (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) * gMid H (H - n) := by
            rw [Finset.sum_filter]
          rw [heq]
          exact vaughan_typeI_strip_bound hH hX'H hW2H hW2_le_W4 hCI J
            (fun d => (ArithmeticFunction.moebius d : ℝ))
            (fun d _ => le_trans (abs_moebius_real_le_one d) hL1.le) hTypeI)
      have hlogX : Real.log (X : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hXH)
      have h1 : 2 * Real.log (X : ℝ) * (2 * C_I * (H : ℝ) / L ^ (14 : ℝ)) ≤
          2 * L * (2 * C_I * (H : ℝ) / L ^ (14 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 2 * L * (2 * C_I * (H : ℝ) / L ^ (14 : ℝ)) = 4 * C_I * (H : ℝ) / L ^ (13 : ℝ) := by
        have h14 : L ^ (14 : ℝ) = L * L ^ (13 : ℝ) := by
          have : (14 : ℝ) = 1 + 13 := by norm_num
          rw [this, Real.rpow_add hLpos, Real.rpow_one]
        rw [h14]
        have hLne : L ≠ 0 := hLpos.ne'
        have h13ne : L ^ (13 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
        field_simp [hLne, h13ne]; ring
      exact le_trans hab (h1.trans_eq h2)
    -- Term 2: μ(d) log d
    have hT2 : |∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
          gMid H (H - n)| ≤ 2 * C_I * (H : ℝ) / L ^ (13 : ℝ) := by
      have hbd := vaughan_typeI_strip_bound (Q := W ^ 2) (A := 14) hH hXH hW2H hW2_le_W4 hCI J
        (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) (fun d hd => by
          rcases Finset.mem_Icc.mp hd with ⟨hd1, hdW2⟩
          rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hd1))]
          have hlogd : Real.log (d : ℝ) ≤ L :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast (by omega : d ≤ H))
          exact (mul_le_mul (abs_moebius_real_le_one d) hlogd (Real.log_nonneg (by exact_mod_cast hd1)) zero_le_one).trans_eq (one_mul _))
        hTypeI
      exact le_trans hbd (by
        have h1 : 2 * C_I * (H : ℝ) / L ^ (14 : ℝ) = (2 * C_I) * ((H : ℝ) / L ^ (14 : ℝ)) := by ring
        have h2 : 2 * C_I * (H : ℝ) / L ^ (13 : ℝ) = (2 * C_I) * ((H : ℝ) / L ^ (13 : ℝ)) := by ring
        rw [h1, h2]; exact mul_le_mul_of_nonneg_left hL14_13 (by positivity))
    -- Term 3: q ≤ W^4
    have hT3 : |∑ n ∈ S_n, (∑ q ∈ n.divisors.filter (· ≤ W ^ 4),
          ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) *
          gMid H (H - n)| ≤ 2 * C_I * (H : ℝ) / L ^ (13 : ℝ) := by
      have hbd := vaughan_typeI_strip_bound (Q := W ^ 4) (A := 14) hH hXH hW2H le_rfl hCI J
        (fun q => ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ))
        (fun q hq => by
          rcases Finset.mem_Icc.mp hq with ⟨hq1, hqW4⟩
          have hlogq : Real.log (q : ℝ) ≤ L :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ H))
          calc |∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
                (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)|
              ≤ ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
                  |(ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ d ∈ q.divisors, (ArithmeticFunction.vonMangoldt (q / d) : ℝ) := by
                refine le_trans (Finset.sum_le_sum fun d _ => ?_)
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
                rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (abs_moebius_real_le_one d)
            _ = ∑ b ∈ q.divisors, (ArithmeticFunction.vonMangoldt b : ℝ) := by
                refine Finset.sum_bij (fun d _ => q / d) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
                · intro d₁ hd₁ d₂ hd₂ heq
                  have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁).1
                  have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂).1
                  have hqdp : 0 < q / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd₁).1)
                    (Nat.pos_of_mem_divisors hd₁)
                  have hmul : d₁ * (q / d₁) = d₂ * (q / d₁) := by
                    calc d₁ * (q / d₁) = q := h1
                      _ = d₂ * (q / d₂) := h2.symm
                      _ = d₂ * (q / d₁) := by rw [heq]
                  exact Nat.eq_of_mul_eq_mul_right hqdp hmul
                · intro b hb
                  refine ⟨q / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1, by omega⟩, ?_⟩
                  exact Nat.div_div_self (Nat.mem_divisors.mp hb).1 (by omega)
            _ = Real.log (q : ℝ) := ArithmeticFunction.vonMangoldt_sum
            _ ≤ L := hlogq)
        hTypeI
      exact le_trans hbd (by
        have h1 : 2 * C_I * (H : ℝ) / L ^ (14 : ℝ) = (2 * C_I) * ((H : ℝ) / L ^ (14 : ℝ)) := by ring
        have h2 : 2 * C_I * (H : ℝ) / L ^ (13 : ℝ) = (2 * C_I) * ((H : ℝ) / L ^ (13 : ℝ)) := by ring
        rw [h1, h2]; exact mul_le_mul_of_nonneg_left hL14_13 (by positivity))
    -- Term 4: Type II
    have hT4 : |∑ n ∈ S_n, (∑ m ∈ n.divisors.filter (fun m => W ^ 2 < m ∧ W ^ 2 < n / m),
          (ArithmeticFunction.moebius m : ℝ) *
            ∑ b ∈ (n / m).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) *
          gMid H (H - n)| ≤ C_II * (H : ℝ) / L ^ (13 : ℝ) := by
      let b_fun : ℕ → ℝ := fun r =>
        if r < H ∧ (r = 1 ∨ z < (r.minFac : ℝ)) then
          ∑ d ∈ r.divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt d : ℝ)
        else 0
      have hb_bd : ∀ r, |b_fun r| ≤ L ^ (1 : ℝ) := by
        intro r
        rw [Real.rpow_one]
        simp only [b_fun]
        split_ifs with hc
        · by_cases hr0 : r = 0
          · subst hr0; simp [hLpos.le]
          · rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
            calc ∑ d ∈ r.divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt d : ℝ)
                ≤ ∑ d ∈ r.divisors, (ArithmeticFunction.vonMangoldt d : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
              _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum
              _ ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < r)) (by exact_mod_cast hc.1.le)
        · rw [abs_zero]; exact hLpos.le
      have heq_II :
          ∑ n ∈ S_n, (∑ m ∈ n.divisors.filter (fun m => W ^ 2 < m ∧ W ^ 2 < n / m),
            (ArithmeticFunction.moebius m : ℝ) *
              ∑ b ∈ (n / m).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) *
            gMid H (H - n) =
          ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b_fun r * gMid H (H - m * r) := by
        let Pairs := ((Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)) ×ˢ
            (Finset.Ioo (W ^ 2) H).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ))).filter
            (fun p => p.1 * p.2 < X ∧ patBlock ε H J (H - p.1 * p.2))
        have hRHS :
            ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
              ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b_fun r * gMid H (H - m * r) =
            ∑ p ∈ Pairs, (ArithmeticFunction.moebius p.1 : ℝ) *
              (∑ d ∈ p.2.divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt d : ℝ)) *
              gMid H (H - p.1 * p.2) := by
          conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_filter]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrH : r < H := (Finset.mem_Ioo.mp hr).2
          simp only [b_fun, hrH, true_and]
          by_cases h1 : r = 1 ∨ z < (r.minFac : ℝ) <;> by_cases h2 : m * r < X ∧ patBlock ε H J (H - m * r) <;>
            simp [h1, h2]
        rw [hRHS]
        have hmaps : ∀ p ∈ Pairs, p.1 * p.2 ∈ S_n := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hmulX, hpat⟩
          rcases Finset.mem_product.mp hpP with ⟨hm, hr⟩
          rcases Finset.mem_filter.mp hm with ⟨hmI, hmR⟩
          rcases Finset.mem_filter.mp hr with ⟨hrI, hrR⟩
          have hmgt := (Finset.mem_Ioo.mp hmI).1
          have hrgt := (Finset.mem_Ioo.mp hrI).1
          have hmul_gt : W ^ 2 < p.1 * p.2 := by nlinarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hmul_gt, hmulX⟩,
            isRough_mul (by omega) (by omega) hmR hrR, hpat⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun n hn => ?_
        rcases Finset.mem_filter.mp hn with ⟨hnI, hnR, hpat⟩
        rcases Finset.mem_Ioo.mp hnI with ⟨hnW2, hnX⟩
        rw [Finset.sum_mul]
        symm
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpPairs, hmul⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hpPairs).1 with ⟨hm, hr⟩
          have hmgt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).1
          have hrgt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hr).1).1
          have hnm : n / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩, hmgt, hnm ▸ hrgt⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hmul1 : p₁.1 * p₁.2 = n := (Finset.mem_filter.mp hp₁).2
          have hmul2 : p₂.1 * p₂.2 = n := (Finset.mem_filter.mp hp₂).2
          have hm1 : 0 < p₁.1 := by
            have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1).1; omega
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hm1 (by rw [hmul1, ← hmul2, heq]))
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmn, hmgt, hnmgt⟩
          have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hmn).1
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
          have hmH : m < H := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hm_dvd) (lt_of_lt_of_le hnX hXH)
          have hnmH : n / m < H := lt_of_le_of_lt (Nat.div_le_self n m) (lt_of_lt_of_le hnX hXH)
          have hmR : m = 1 ∨ z < (m.minFac : ℝ) := isRough_of_dvd hm_dvd hnR
          have hnmR : n / m = 1 ∨ z < ((n / m).minFac : ℝ) := isRough_of_dvd (Nat.div_dvd_of_dvd hm_dvd) hnR
          refine ⟨(m, n / m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hmgt, hmH⟩, hmR⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hnmgt, hnmH⟩, hnmR⟩⟩,
            hmul.symm ▸ hnX, hmul.symm ▸ hpat⟩, hmul⟩, rfl⟩
        · intro p hp
          have hmul : p.1 * p.2 = n := (Finset.mem_filter.mp hp).2
          have hm1 : 0 < p.1 := by
            have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1).1; omega
          have hnm : n / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ hm1]
          rw [hnm, hmul]
      rw [heq_II]
      exact hTypeII b_fun hb_bd
    rw [hsplit]
    have htri1 := abs_add_le
      ((∑ n ∈ S_n, Real.log (n : ℝ) * ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) *
          gMid H (H - n))) -
       (∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
          gMid H (H - n)) -
       (∑ n ∈ S_n, (∑ q ∈ n.divisors.filter (· ≤ W ^ 4),
          ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) *
          gMid H (H - n)))
      (∑ n ∈ S_n, (∑ m ∈ n.divisors.filter (fun m => W ^ 2 < m ∧ W ^ 2 < n / m),
        (ArithmeticFunction.moebius m : ℝ) *
          ∑ b ∈ (n / m).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) *
        gMid H (H - n))
    have htri2 := abs_sub
      ((∑ n ∈ S_n, Real.log (n : ℝ) * ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) *
          gMid H (H - n))) -
       (∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
          gMid H (H - n)))
      (∑ n ∈ S_n, (∑ q ∈ n.divisors.filter (· ≤ W ^ 4),
        ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) *
        gMid H (H - n))
    have htri3 := abs_sub
      (∑ n ∈ S_n, Real.log (n : ℝ) * ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) *
        gMid H (H - n)))
      (∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
        gMid H (H - n))
    have hsum_eq : 4 * C_I * (H : ℝ) / L ^ (13 : ℝ) + 2 * C_I * (H : ℝ) / L ^ (13 : ℝ) +
        2 * C_I * (H : ℝ) / L ^ (13 : ℝ) + C_II * (H : ℝ) / L ^ (13 : ℝ) =
        (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ) := by ring
    linarith

open Classical in
private lemma typical_ford_hi_bound {K H Y₀ W : ℕ} {ε' M_div C_I C_II : ℝ}
    (hH4 : 4 ≤ H) (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (hM_div1 : 1 ≤ M_div) (hCI : 0 < C_I) (hCII : 0 < C_II)
    (hY0_ge16 : 16 ≤ Y₀) (hY0_lt_H : Y₀ + 1 < H)
    (hW_ge1 : 1 ≤ W) (hW4_lt_Y0 : W ^ 4 < Y₀) (hW2_lt_Y0 : W ^ 2 < Y₀)
    (hL1 : (1 : ℝ) ≤ Real.log (H : ℝ))
    (hL12 : (Real.log (H : ℝ)) ^ (12 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 4))
    (hlogY0 : Real.log (H : ℝ) / 2 ≤ Real.log (Y₀ : ℝ))
    (hz_lt_Y0 : Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) < (Y₀ : ℝ))
    (htau_rpow : ∀ u : ℕ, 1 ≤ u → (tauK 2 u : ℝ) ≤ M_div * (u : ℝ) ^ ((1 : ℝ) / 4))
    (hI_H : ∀ X : ℕ, X ≤ H → ∀ J ∈ (Finset.range ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard (3 * K),
      ∀ a : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 (W ^ 4), |a q| ≤ Real.log (H : ℝ)) →
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) < (h.minFac : ℝ)) ∧ patBlock ε' H J (H - q * h)),
          gMid H (H - q * h)| ≤ C_I * (H : ℝ) / (Real.log (H : ℝ)) ^ (14 : ℝ))
    (hII_H : ∀ X : ℕ, X ≤ H → ∀ J ∈ (Finset.range ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard (3 * K),
      ∀ b : ℕ → ℝ, (∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ (1 : ℝ)) →
      |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε' H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * gMid H (H - m * r)| ≤
        C_II * (H : ℝ) / (Real.log (H : ℝ)) ^ (13 : ℝ)) :
    |∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)),
      gMid H (H - p)| ≤
      (2 * M_div + 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II)) *
        ((H : ℝ) / (Real.log (H : ℝ)) ^ (9 : ℝ)) := by
  classical
  set L := Real.log (H : ℝ)
  set B := ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
  set z := Real.exp (L ^ ((3 : ℝ) / 4))
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hLpos : 0 < L := by linarith
  let S_lam : ℝ :=
    ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)),
      (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n)
  have hPartB_diff :
      |(∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p)) -
       S_lam| ≤ 2 * M_div * (H : ℝ) / L ^ (10 : ℝ) := by
    have hprime_eq :
        ∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p) =
        ∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ (p = 1 ∨ z < (p.minFac : ℝ)) ∧ typBlock ε' K H (H - p)),
          (1 / Real.log (p : ℝ)) * (ArithmeticFunction.vonMangoldt p : ℝ) * gMid H (H - p) := by
      refine Finset.sum_congr ?_ fun p hp => ?_
      · ext p; simp only [Finset.mem_filter, Finset.mem_Ioo]
        refine ⟨fun ⟨⟨hpY, hpH⟩, hpr, htyp⟩ => ⟨⟨hpY, hpH⟩, hpr, Or.inr (by
            rw [Nat.Prime.minFac_eq hpr]
            exact lt_of_lt_of_le hz_lt_Y0 (by exact_mod_cast hpY.le)), htyp⟩,
          fun ⟨hI, hpr, _, htyp⟩ => ⟨hI, hpr, htyp⟩⟩
      · rcases Finset.mem_filter.mp hp with ⟨_, hpr, _⟩
        have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, one_div_mul_cancel hlogp, one_mul]
    have hdiff :
        (∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p)) - S_lam =
        -(∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)),
          (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n)) := by
      rw [hprime_eq]
      have hsp := Finset.sum_filter_add_sum_filter_not
        ((Finset.Ioo Y₀ H).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)))
        Nat.Prime
        (fun n => (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n))
      have h1 : ((Finset.Ioo Y₀ H).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n))).filter Nat.Prime =
          (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ (p = 1 ∨ z < (p.minFac : ℝ)) ∧ typBlock ε' K H (H - p)) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hI, hR, hT⟩, hP⟩ => ⟨hI, hP, hR, hT⟩, fun ⟨hI, hP, hR, hT⟩ => ⟨⟨hI, hR, hT⟩, hP⟩⟩
      have h2 : ((Finset.Ioo Y₀ H).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n))).filter (fun n => ¬ n.Prime) =
          (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hI, hR, hT⟩, hP⟩ => ⟨hI, hP, hR, hT⟩, fun ⟨hI, hP, hR, hT⟩ => ⟨⟨hI, hR, hT⟩, hP⟩⟩
      rw [h1, h2] at hsp
      dsimp only [S_lam]; linarith
    rw [hdiff, abs_neg]
    have hle_pp :
        |∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)),
          (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n)| ≤
        ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime),
          (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK 2 (H - n) : ℝ) := by
      let E_np : Finset ℕ := (Finset.Ioo Y₀ H).filter
        (fun n => ¬ n.Prime ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n))
      have hsub : E_np ⊆ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime) := fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hI, hnp, _⟩; exact Finset.mem_filter.mpr ⟨hI, hnp⟩
      calc |∑ n ∈ E_np,
              (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n)|
          ≤ ∑ n ∈ E_np,
              |(1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ E_np, (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK 2 (H - n) : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnY : Y₀ < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1
            have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
              linarith [one_lt_log_of_four_le (by omega : 4 ≤ n)]
            have hinv : 1 / Real.log (n : ℝ) ≤ 1 := div_le_one_of_le₀ hlog1 (by linarith)
            rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos (by linarith)),
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have h12 : (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) ≤
                (ArithmeticFunction.vonMangoldt n : ℝ) :=
              mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hinv
            exact mul_le_mul h12 (abs_gMid_le_tauK2 H _) (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime),
              (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK 2 (H - n) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have hpp := prime_power_tail_bound 2 H Y₀ hH4 (by omega) (by linarith) htau_rpow
    have hkill : 2 * M_div * L ^ 2 * (H : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * M_div * (H : ℝ) / L ^ (10 : ℝ) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have h1 : L ^ 2 * L ^ (10 : ℝ) = L ^ (12 : ℝ) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; norm_num
      have h2 : (H : ℝ) ^ ((3 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) = (H : ℝ) := by
        rw [← Real.rpow_add hHpos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
      calc 2 * M_div * L ^ 2 * (H : ℝ) ^ ((3 : ℝ) / 4) * L ^ (10 : ℝ)
          = 2 * M_div * ((H : ℝ) ^ ((3 : ℝ) / 4) * (L ^ 2 * L ^ (10 : ℝ))) := by ring
        _ = 2 * M_div * ((H : ℝ) ^ ((3 : ℝ) / 4) * L ^ (12 : ℝ)) := by rw [h1]
        _ ≤ 2 * M_div * ((H : ℝ) ^ ((3 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
        _ = 2 * M_div * (H : ℝ) := by rw [h2]
    exact le_trans (le_trans hle_pp hpp) hkill
  have hPartC : |S_lam| ≤ 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ) := by
    have hS_decomp : S_lam = ∑ J ∈ (Finset.range B).powersetCard (3 * K),
        ∑ n ∈ Finset.Ioo Y₀ H, (1 / Real.log (n : ℝ)) *
          (if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
            (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n) else 0) := by
      rw [Finset.sum_comm]
      simp only [S_lam, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hR : n = 1 ∨ z < (n.minFac : ℝ)
      · by_cases htyp : typBlock ε' K H (H - n)
        · simp only [hR, htyp, and_self, ↓reduceIte]
          obtain ⟨J₀, ⟨hJ₀mem, hJ₀pat⟩, hJ₀uniq⟩ := (typBlock_iff_exists_unique_patBlock ε' K H (H - n)).mp htyp
          symm
          rw [Finset.sum_eq_single J₀]
          · simp only [hJ₀pat, and_self, ↓reduceIte]; ring
          · intro J hJ hne
            have hnot : ¬ patBlock ε' H J (H - n) := fun hp => hne (hJ₀uniq J ⟨hJ, hp⟩)
            simp only [hnot, and_false, ↓reduceIte, mul_zero]
          · intro hnot; exact absurd hJ₀mem hnot
        · simp only [htyp, and_false, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun J hJ => ?_
          have hnot : ¬ patBlock ε' H J (H - n) := fun hp =>
            htyp ((typBlock_iff_exists_unique_patBlock ε' K H (H - n)).mpr ⟨J, ⟨hJ, hp⟩, fun J' hJ' => by
              have h1 := hp; have h2 := hJ'.2
              unfold patBlock at h1 h2; dsimp only at h1 h2
              rw [(Finset.mem_powersetCard.mp hJ).2] at h1
              rw [(Finset.mem_powersetCard.mp hJ'.1).2] at h2
              rw [← h2, h1]⟩)
          simp only [hnot, and_false, ↓reduceIte, mul_zero]
      · simp only [hR, false_and, ↓reduceIte]
        symm; exact Finset.sum_eq_zero fun J _ => by simp only [mul_zero]
    have hper_J : ∀ J ∈ (Finset.range B).powersetCard (3 * K),
        |∑ n ∈ Finset.Ioo Y₀ H, (1 / Real.log (n : ℝ)) *
          (if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
            (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n) else 0)| ≤
        4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 : ℝ) := by
      intro J hJ
      let F_J : ℕ → ℝ := fun n =>
        if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
          (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n) else 0
      have hv_bound : ∀ X' : ℕ, X' ≤ H →
          |∑ n ∈ (Finset.Ioo (W ^ 2) X').filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
            (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n)| ≤
          (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ) := fun X' hX'H =>
        vaughan_rough_pat_bound hH4 hX'H hW_ge1 (by omega) hCI.le hCII.le J
          (fun X'' hX'' a' ha' => hI_H X'' hX'' J hJ a' ha')
          (fun b hb => hII_H X' hX'H J hJ b hb)
      have hab := abel_summation_inv_log_real Y₀ H (by omega) (by omega) F_J
        (2 * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ)) (by positivity) (fun X hX => by
          rcases Finset.mem_Icc.mp hX with ⟨hY0X, hXH⟩
          by_cases hXeq : X = Y₀
          · subst hXeq; simp only [Finset.Ioo_self, Finset.sum_empty, abs_zero]; positivity
          · have hY0ltX : Y₀ + 1 ≤ X := by omega
            have hsub : ∑ n ∈ Finset.Ioo Y₀ X, F_J n =
                (∑ n ∈ Finset.Ioo (W ^ 2) X, F_J n) - (∑ n ∈ Finset.Ioo (W ^ 2) (Y₀ + 1), F_J n) := by
              have hu : Finset.Ioo (W ^ 2) X = Finset.Ioo (W ^ 2) (Y₀ + 1) ∪ Finset.Ioo Y₀ X := by
                ext n; simp only [Finset.mem_union, Finset.mem_Ioo]; omega
              have hd : Disjoint (Finset.Ioo (W ^ 2) (Y₀ + 1)) (Finset.Ioo Y₀ X) := by
                rw [Finset.disjoint_left]; intro n h1 h2
                have a1 := (Finset.mem_Ioo.mp h1).2; have a2 := (Finset.mem_Ioo.mp h2).1; omega
              rw [hu, Finset.sum_union hd]; ring
            rw [hsub]
            have heq1 : ∑ n ∈ Finset.Ioo (W ^ 2) X, F_J n =
                ∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
                  (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n) := by rw [Finset.sum_filter]
            have heq2 : ∑ n ∈ Finset.Ioo (W ^ 2) (Y₀ + 1), F_J n =
                ∑ n ∈ (Finset.Ioo (W ^ 2) (Y₀ + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
                  (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n) := by rw [Finset.sum_filter]
            rw [heq1, heq2]
            have b1 := hv_bound X hXH
            have b2 := hv_bound (Y₀ + 1) (by omega)
            have htri := abs_sub
              (∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
                (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n))
              (∑ n ∈ (Finset.Ioo (W ^ 2) (Y₀ + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
                (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n))
            have hadd : (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ) + (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ) =
                2 * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ) := by ring
            linarith)
      have hinv : 1 / Real.log (Y₀ : ℝ) ≤ 2 / L := by
        rw [div_le_div_iff₀ (by linarith) hLpos]; linarith
      have hmul : (2 / L) * (2 * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ)) =
          4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 : ℝ) := by
        have h14 : L ^ (14 : ℝ) = L * L ^ (13 : ℝ) := by
          have : (14 : ℝ) = 1 + 13 := by norm_num
          rw [this, Real.rpow_add hLpos, Real.rpow_one]
        rw [h14]; ring
      exact le_trans hab ((mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq hmul)
    have hcardJ := card_powersetCard_B_le (ε := ε') hH4 hε'0 hε'1 (3 * K)
    rw [hS_decomp]
    calc |∑ J ∈ (Finset.range B).powersetCard (3 * K),
            ∑ n ∈ Finset.Ioo Y₀ H, (1 / Real.log (n : ℝ)) *
              (if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
                (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n) else 0)|
        ≤ ∑ J ∈ (Finset.range B).powersetCard (3 * K),
            |∑ n ∈ Finset.Ioo Y₀ H, (1 / Real.log (n : ℝ)) *
              (if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
                (ArithmeticFunction.vonMangoldt n : ℝ) * gMid H (H - n) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ (Finset.range B).powersetCard (3 * K), (4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 : ℝ)) :=
          Finset.sum_le_sum hper_J
      _ = ((((Finset.range B).powersetCard (3 * K)).card : ℕ) : ℝ) * (4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((((3 * K).factorial : ℝ) + 1) * L) * (4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardJ (by positivity)
      _ = 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ) := by
          have h14 : L ^ (14 : ℝ) = L * L ^ (13 : ℝ) := by
            have : (14 : ℝ) = 1 + 13 := by norm_num
            rw [this, Real.rpow_add hLpos, Real.rpow_one]
          rw [h14]
          have hLne : L ≠ 0 := hLpos.ne'
          have h13ne : L ^ (13 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
          field_simp [hLne, h13ne]
  have h10_9 : (H : ℝ) / L ^ (10 : ℝ) ≤ (H : ℝ) / L ^ (9 : ℝ) :=
    div_le_div_of_nonneg_left hHpos.le (Real.rpow_pos_of_pos hLpos _)
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have h13_9 : (H : ℝ) / L ^ (13 : ℝ) ≤ (H : ℝ) / L ^ (9 : ℝ) :=
    div_le_div_of_nonneg_left hHpos.le (Real.rpow_pos_of_pos hLpos _)
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have htri := abs_add_le
    ((∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p)) - S_lam)
    S_lam
  rw [sub_add_cancel] at htri
  have hb1 : 2 * M_div * (H : ℝ) / L ^ (10 : ℝ) ≤ (2 * M_div) * ((H : ℝ) / L ^ (9 : ℝ)) := by
    rw [show 2 * M_div * (H : ℝ) / L ^ (10 : ℝ) = (2 * M_div) * ((H : ℝ) / L ^ (10 : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left h10_9 (by positivity)
  have hb2 : 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ) ≤
      (4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II)) * ((H : ℝ) / L ^ (9 : ℝ)) := by
    rw [show 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 : ℝ) =
      (4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II)) * ((H : ℝ) / L ^ (13 : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left h13_9 (by positivity)
  linarith [htri, hPartB_diff, hPartC, hb1, hb2]



open Classical in
private lemma typical_ford_bound (hGRH : GRHProp)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ε' := ε / 8
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      |∑ p ∈ (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ typBlock ε' (2 * K₀) H (H - p)),
        gMid H (H - p)| ≤ C * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) := by
  classical
  intro ε'
  have hε'0 : 0 < ε' := by dsimp only [ε']; positivity
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  obtain ⟨K₀, hK₀, C_II, hCII, H_II, _, hII_prop⟩ :=
    reflected_typeII_ford_bound ε' hε'0 hε'1 1 13 (by norm_num) (by norm_num)
  let K : ℕ := 2 * K₀
  have hK : 1 ≤ K := by omega
  obtain ⟨C_I, hCI, H_I, _, hI_prop⟩ :=
    reflected_typeI_ford_bound hGRH K hK ε' 14 hε'0 hε'1 (by norm_num)
  obtain ⟨M_div, hM_div1, htau_rpow⟩ := tauK_div_rpow_le 2 ((1 : ℝ) / 4) (by norm_num)
  obtain ⟨L_cut, _, hLcut⟩ := exists_rpow_le_exp_rpow (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)
    (by norm_num : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ 2 + 20)
  let L_thr : ℝ := max L_cut (max 256 ((2 : ℝ) ^ (2 ^ 2)))
  let H₀ : ℕ := max (max H_II H_I) (max 256 (Nat.ceil (Real.exp L_thr)))
  let C_typ : ℝ := 1 + 2 * M_div + 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II)
  refine ⟨K₀, hK₀, C_typ, by simp only [C_typ]; positivity, H₀, by omega, ?_⟩
  intro H hH_ge hHeven
  have hH256 : 256 ≤ H := le_trans (le_trans (le_max_left 256 _) (le_max_right _ _)) hH_ge
  have hH4 : 4 ≤ H := by omega
  have hH_II : H_II ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH_ge
  have hH_I : H_I ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH_ge
  set L := Real.log (H : ℝ)
  set z := Real.exp (L ^ ((3 : ℝ) / 4))
  set W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
  set Y₀ := ⌊(H : ℝ) / L ^ (2 * (2 : ℝ) ^ 2 + 20)⌋₊
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (H : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH_ge)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL256 : (256 : ℝ) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hL2k2 : (2 : ℝ) ^ (2 ^ 2) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  have hLcut_H : L ^ (2 * (2 : ℝ) ^ 2 + 20) ≤ z := hLcut L (le_trans (le_max_left _ _) hL_ge)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL34_le : L ^ ((3 : ℝ) / 4) ≤ L / 4 := by
    have h4 : (4 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
      have h4pow : (4 : ℝ) ^ (4 : ℕ) ≤ (L ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hLpos.le]; norm_num; linarith
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.rpow_pos_of_pos hLpos _).le h4pow
    have hmul : 4 * L ^ ((3 : ℝ) / 4) ≤ L ^ ((1 : ℝ) / 4) * L ^ ((3 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hLpos _).le
    rw [← Real.rpow_add hLpos, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  have hz_le_H14 : z ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hHpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hH14_ge4 : (4 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hHpos]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact le_trans hexp2 (Real.exp_le_exp.mpr (by linarith))
  have hH12_ge16 : (16 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (H : ℝ) ^ ((1 : ℝ) / 2) = ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hHpos.le]; congr 1; norm_num
    rw [hsq]; nlinarith
  have hY0_ge_H12 : (H : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y₀ : ℝ) := by
    have hH34 : (H : ℝ) ^ ((3 : ℝ) / 4) ≤ (H : ℝ) / L ^ (2 * (2 : ℝ) ^ 2 + 20) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have hmul : (H : ℝ) ^ ((3 : ℝ) / 4) * L ^ (2 * (2 : ℝ) ^ 2 + 20) ≤
          (H : ℝ) ^ ((3 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (le_trans hLcut_H hz_le_H14) (Real.rpow_pos_of_pos hHpos _).le
      rwa [← Real.rpow_add hHpos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one] at hmul
    have h34_ge : (H : ℝ) ^ ((1 : ℝ) / 2) + 1 ≤ (H : ℝ) ^ ((3 : ℝ) / 4) := by
      have hprod : (H : ℝ) ^ ((3 : ℝ) / 4) = (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hHpos]; congr 1; norm_num
      rw [hprod]; nlinarith
    have hlt : (H : ℝ) / L ^ (2 * (2 : ℝ) ^ 2 + 20) < (Y₀ : ℝ) + 1 :=
      Nat.lt_floor_add_one ((H : ℝ) / L ^ (2 * (2 : ℝ) ^ 2 + 20))
    linarith
  have hY0_ge16 : 16 ≤ Y₀ := by exact_mod_cast le_trans hH12_ge16 hY0_ge_H12
  have hY0_le_div : (Y₀ : ℝ) ≤ (H : ℝ) / L ^ (2 * (2 : ℝ) ^ 2 + 20) := Nat.floor_le (by positivity)
  have hY0_lt_H : Y₀ + 1 < H := by
    have hLbig : (256 : ℝ) ≤ L ^ (2 * (2 : ℝ) ^ 2 + 20) :=
      le_trans hL256 (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ 2 + 20))
    have hdiv : (H : ℝ) / L ^ (2 * (2 : ℝ) ^ 2 + 20) ≤ (H : ℝ) / 256 :=
      div_le_div_of_nonneg_left hHpos.le (by norm_num) hLbig
    have hY0R : (Y₀ : ℝ) + 1 < (H : ℝ) := by
      have hH256R : (256 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH256
      linarith
    exact_mod_cast hY0R
  have hlogY0 : L / 2 ≤ Real.log (Y₀ : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hHpos _) hY0_ge_H12
    rwa [Real.log_rpow hHpos, show (1 : ℝ) / 2 * L = L / 2 by ring] at h1
  have hz_lt_Y0 : z < (Y₀ : ℝ) := by
    have h1 : (H : ℝ) ^ ((1 : ℝ) / 4) < (H : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (H : ℝ) ^ ((1 : ℝ) / 2) = ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
        rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hHpos.le]; congr 1; norm_num
      rw [hsq]; nlinarith
    linarith
  have hW_ge1 : 1 ≤ W := by
    have hH100 : (2 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [Real.rpow_def_of_pos hHpos]
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 2
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      exact le_trans hexp1 (Real.exp_le_exp.mpr (by linarith))
    have hlt := Nat.lt_floor_add_one ((H : ℝ) ^ ((1 : ℝ) / 100))
    have : (1 : ℝ) ≤ (W : ℝ) := by linarith
    exact_mod_cast this
  have hW4_lt_Y0 : W ^ 4 < Y₀ := by
    have hWle : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
    have h1 : ((W ^ 4 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 25) := by
      push_cast
      calc (W : ℝ) ^ 4 ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWle 4
        _ = (H : ℝ) ^ ((1 : ℝ) / 25) := by
          rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 100)), ← Real.rpow_mul hHpos.le]; congr 1; norm_num
    have h2 : (H : ℝ) ^ ((1 : ℝ) / 25) < (H : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < H)) (by norm_num)
    exact_mod_cast lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hY0_ge_H12)
  have hW2_lt_Y0 : W ^ 2 < Y₀ := lt_of_le_of_lt (by
    have : W ^ 4 = W ^ 2 * W ^ 2 := by ring
    nlinarith) hW4_lt_Y0
  have hsplit_Y0 :
      ∑ p ∈ (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p) =
      (∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p)) +
      (∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p)) := by
    have hunion : (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)) =
        (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)) ∪
        (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨h1, hH⟩, hP⟩
        by_cases hle : p ≤ Y₀
        · exact Or.inl ⟨⟨h1, by omega⟩, hP⟩
        · exact Or.inr ⟨⟨by omega, hH⟩, hP⟩
      · rintro (⟨⟨h1, hY⟩, hP⟩ | ⟨⟨hY, hH⟩, hP⟩)
        · exact ⟨⟨h1, by omega⟩, hP⟩
        · exact ⟨⟨by omega, hH⟩, hP⟩
    have hdisj : Disjoint
        ((Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)))
        ((Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have ha1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp h1).1).2
      have ha2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hPartA : |∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)),
        gMid H (H - p)| ≤ (H : ℝ) / L ^ (9 : ℝ) := by
    have h1 : |∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)),
          gMid H (H - p)| ≤
        ∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime, (tauK 2 (H - p) : ℝ) := by
      have hsub : (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)) ⊆
          (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩; exact Finset.mem_filter.mpr ⟨hI, hpr⟩
      calc |∑ p ∈ _, _|
          ≤ ∑ p ∈ _, |gMid H (H - p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ _, (tauK 2 (H - p) : ℝ) := Finset.sum_le_sum fun p _ => abs_gMid_le_tauK2 H _
        _ ≤ ∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime, (tauK 2 (H - p) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have hsh := short_interval_tauK_bound 2 H Y₀ (by norm_num) hH4 (by omega)
    have hsqrtY : Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) ≤ (H : ℝ) / L ^ ((2 : ℝ) ^ 2 + 10) := by
      have hsq : Real.sqrt (Y₀ : ℝ) ≤ Real.sqrt ((H : ℝ) / L ^ (2 * (2 : ℝ) ^ 2 + 20)) :=
        Real.sqrt_le_sqrt hY0_le_div
      have hpow2 : L ^ (2 * (2 : ℝ) ^ 2 + 20) = (L ^ ((2 : ℝ) ^ 2 + 10)) ^ 2 := by
        rw [← Real.rpow_natCast (L ^ ((2 : ℝ) ^ 2 + 10)), ← Real.rpow_mul hLpos.le]; congr 1; ring
      have heq : Real.sqrt ((H : ℝ) / L ^ (2 * (2 : ℝ) ^ 2 + 20)) * Real.sqrt (H : ℝ) =
          (H : ℝ) / L ^ ((2 : ℝ) ^ 2 + 10) := by
        rw [hpow2, Real.sqrt_div hHpos.le, Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le, div_mul_eq_mul_div,
          Real.mul_self_sqrt hHpos.le]
      exact (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)).trans_eq heq
    have hLp : (L + 1) ^ (2 ^ 2) ≤ L ^ ((2 : ℝ) ^ 2 + 1) := by
      have h1 : (L + 1) ^ (2 ^ 2) ≤ (2 : ℝ) ^ (2 ^ 2) * L ^ (2 ^ 2) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
      calc (L + 1) ^ (2 ^ 2) ≤ (2 : ℝ) ^ (2 ^ 2) * L ^ (2 ^ 2) := h1
        _ ≤ L * L ^ (2 ^ 2) := mul_le_mul_of_nonneg_right hL2k2 (by positivity)
        _ = L ^ ((2 : ℝ) ^ 2 + 1) := by
            rw [← Real.rpow_natCast L (2 ^ 2), show L * L ^ ((2 ^ 2 : ℕ) : ℝ) =
              L ^ (1 : ℝ) * L ^ ((2 ^ 2 : ℕ) : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hLpos]
            congr 1; norm_num
    have hratio : ((H : ℝ) / L ^ ((2 : ℝ) ^ 2 + 10)) * L ^ ((2 : ℝ) ^ 2 + 1) = (H : ℝ) / L ^ (9 : ℝ) := by
      have hsplit10 : L ^ ((2 : ℝ) ^ 2 + 10) = L ^ ((2 : ℝ) ^ 2 + 1) * L ^ (9 : ℝ) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [hsplit10]
      have hne1 : L ^ ((2 : ℝ) ^ 2 + 1) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      have hne2 : L ^ (9 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      field_simp [hne1, hne2]
    calc |∑ p ∈ _, _|
        ≤ Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (2 ^ 2) := le_trans h1 hsh
      _ ≤ ((H : ℝ) / L ^ ((2 : ℝ) ^ 2 + 10)) * L ^ ((2 : ℝ) ^ 2 + 1) :=
          mul_le_mul hsqrtY hLp (by positivity) (by positivity)
      _ = (H : ℝ) / L ^ (9 : ℝ) := hratio
  have hL12 : L ^ (12 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (12 : ℝ) ≤ 2 * (2 : ℝ) ^ 2 + 20))
      (le_trans hLcut_H hz_le_H14)
  have hPartB_tot := typical_ford_hi_bound (K := K) hH4 hε'0 hε'1 hM_div1 hCI hCII
    hY0_ge16 hY0_lt_H hW_ge1 hW4_lt_Y0 hW2_lt_Y0 hL1 hL12 hlogY0 hz_lt_Y0 htau_rpow
    (fun X hX J hJ a ha => hI_prop H X hH_I hX J hJ a ha)
    (fun X hX J hJ b hb => hII_prop H X hH_II hHeven hX J hJ b hb)
  have hinv_le : (H : ℝ) / L ^ (9 : ℝ) ≤ (H : ℝ) / L ^ (2 - ε) :=
    div_le_div_of_nonneg_left hHpos.le (Real.rpow_pos_of_pos hLpos _)
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  rw [hsplit_Y0]
  have htri_tot := abs_add_le
    (∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p))
    (∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p))
  have hsum_le : |∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p)| +
      |∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p)| ≤
      C_typ * ((H : ℝ) / L ^ (9 : ℝ)) := by
    simp only [C_typ]; linarith [hPartA, hPartB_tot]
  calc |∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p) +
        ∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), gMid H (H - p)|
      ≤ C_typ * ((H : ℝ) / L ^ (9 : ℝ)) := le_trans htri_tot hsum_le
    _ ≤ C_typ * ((H : ℝ) / L ^ (2 - ε)) :=
        mul_le_mul_of_nonneg_left hinv_le (by simp only [C_typ]; positivity)
    _ = C_typ * (H : ℝ) / L ^ (2 - ε) := by ring

end FordDivisorParityProof

theorem Conjectures.SieveParity.FordDivisorParityGrhClosure : (letI := Classical.propDecidable; (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ C H0 : ℝ, 0 < C ∧ Real.exp 2 ≤ H0 ∧ ∀ H : ℕ, Even H → H0 ≤ (H : ℝ) → let tauMid (n : ℕ) : ℕ := (n.divisors.filter (fun d => Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ))).card; |∑ p ∈ (Finset.Ioo 1 H).filter Nat.Prime, (ArithmeticFunction.moebius (H - p) : ℝ) * (tauMid (H - p) : ℝ)| ≤ C * (((Finset.Ioo 1 H).filter Nat.Prime).card : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε)) := by
  classical
  intro hGRH ε hε0 hε1
  obtain ⟨K₀, hK₀, C_typ, hCtyp, H_typ, _, htyp_prop⟩ :=
    FordDivisorParityProof.typical_ford_bound hGRH ε hε0 hε1
  obtain ⟨C_exc, hCexc, H_exc, _, hexc_prop⟩ :=
    FordDivisorParityProof.exceptional_ford_bound K₀ hK₀ ε hε0 hε1
  obtain ⟨H_pi, _, hpi_prop⟩ :=
    FordDivisorParityProof.prime_count_lower_bound_of_GRH hGRH
  refine ⟨4 * (C_exc + C_typ), max (Real.exp 2) (max (H_exc : ℝ) (max (H_typ : ℝ) (H_pi : ℝ))),
    by linarith, le_max_left _ _, ?_⟩
  intro H hHeven hH0
  have hH_exp2 : Real.exp 2 ≤ (H : ℝ) := le_trans (le_max_left _ _) hH0
  have hH_exc : H_exc ≤ H := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH0
  have hH_typ : H_typ ≤ H := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hH0
  have hH_pi : H_pi ≤ H := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hH0
  have hH4 : 4 ≤ H := by
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact_mod_cast le_trans hexp2 hH_exp2
  have hLpos : 0 < Real.log (H : ℝ) := lt_trans zero_lt_one (FordDivisorParityProof.one_lt_log_of_four_le hH4)
  let ε' := ε / 8
  have htotal :
      |∑ p ∈ (Finset.Ioo 1 H).filter Nat.Prime, FordDivisorParityProof.gMid H (H - p)| ≤
        (C_exc + C_typ) * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) := by
    have hsp := Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioo 1 H).filter Nat.Prime)
      (fun p => FordDivisorParityProof.typBlock ε' (2 * K₀) H (H - p))
      (fun p => FordDivisorParityProof.gMid H (H - p))
    have h1 : ((Finset.Ioo 1 H).filter Nat.Prime).filter
          (fun p => FordDivisorParityProof.typBlock ε' (2 * K₀) H (H - p)) =
        (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ FordDivisorParityProof.typBlock ε' (2 * K₀) H (H - p)) := by
      ext p; simp only [Finset.mem_filter]; tauto
    have h2 : ((Finset.Ioo 1 H).filter Nat.Prime).filter
          (fun p => ¬ FordDivisorParityProof.typBlock ε' (2 * K₀) H (H - p)) =
        (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ ¬ FordDivisorParityProof.typBlock ε' (2 * K₀) H (H - p)) := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [h1, h2] at hsp
    rw [← hsp]
    have htyp_bd := htyp_prop H hH_typ hHeven
    have hexc_bd : |∑ p ∈ (Finset.Ioo 1 H).filter
          (fun p => p.Prime ∧ ¬ FordDivisorParityProof.typBlock ε' (2 * K₀) H (H - p)),
          FordDivisorParityProof.gMid H (H - p)| ≤
        C_exc * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) := by
      calc |∑ p ∈ _, _|
          ≤ ∑ p ∈ _, |FordDivisorParityProof.gMid H (H - p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ _, (FordDivisorParityProof.tauMid H (H - p) : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            unfold FordDivisorParityProof.gMid
            have htau0 : |(FordDivisorParityProof.tauMid H (H - p) : ℝ)| =
                (FordDivisorParityProof.tauMid H (H - p) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
            rw [abs_mul, htau0]
            exact mul_le_of_le_one_left (Nat.cast_nonneg _) (FordDivisorParityProof.abs_moebius_real_le_one _)
        _ ≤ C_exc * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) := hexc_prop H hH_exc hHeven
    have htri := abs_add_le
      (∑ p ∈ (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ FordDivisorParityProof.typBlock ε' (2 * K₀) H (H - p)),
        FordDivisorParityProof.gMid H (H - p))
      (∑ p ∈ (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ ¬ FordDivisorParityProof.typBlock ε' (2 * K₀) H (H - p)),
        FordDivisorParityProof.gMid H (H - p))
    have hsum_eq : C_typ * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) +
        C_exc * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) =
        (C_exc + C_typ) * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) := by ring
    linarith
  have hpi : (H : ℝ) / (4 * Real.log (H : ℝ)) ≤ (((Finset.Ioo 1 H).filter Nat.Prime).card : ℝ) := by
    refine (hpi_prop H hH_pi).trans_eq ?_
    exact_mod_cast congrArg Finset.card (by ext p; simp only [Finset.mem_filter])
  have hstep_pi : (C_exc + C_typ) * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) ≤
      4 * (C_exc + C_typ) * (((Finset.Ioo 1 H).filter Nat.Prime).card : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε) := by
    have hpow : (Real.log (H : ℝ)) ^ (2 - ε) = Real.log (H : ℝ) * (Real.log (H : ℝ)) ^ (1 - ε) := by
      have : (2 : ℝ) - ε = 1 + (1 - ε) := by ring
      rw [this, Real.rpow_add hLpos, Real.rpow_one]
    have hrew : (C_exc + C_typ) * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) =
        4 * (C_exc + C_typ) * ((H : ℝ) / (4 * Real.log (H : ℝ))) / (Real.log (H : ℝ)) ^ (1 - ε) := by
      rw [hpow]
      have h1 : Real.log (H : ℝ) ≠ 0 := hLpos.ne'
      have h2 : (Real.log (H : ℝ)) ^ (1 - ε) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      field_simp [h1, h2]
    rw [hrew]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by linarith)) (Real.rpow_pos_of_pos hLpos _).le
  have hpi_dec :
      4 * (C_exc + C_typ) * (((Finset.Ioo 1 H).filter Nat.Prime).card : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε) =
      4 * (C_exc + C_typ) *
        ((@Finset.filter ℕ Nat.Prime (fun a => Classical.propDecidable (Nat.Prime a)) (Finset.Ioo 1 H)).card : ℝ) /
        (Real.log (H : ℝ)) ^ (1 - ε) := by
    congr 2
    exact_mod_cast congrArg Finset.card (by ext p; simp only [Finset.mem_filter])
  refine le_trans (le_of_eq ?_) ((htotal.trans hstep_pi).trans_eq hpi_dec)
  congr 1
  refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter]) fun p _ => ?_
  unfold FordDivisorParityProof.gMid FordDivisorParityProof.tauMid
  congr 1
  exact_mod_cast (by
    symm
    refine Finset.card_bij (fun d _ => (d : ℝ)) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      exact ⟨Finset.mem_sup.mpr ⟨d, hd.1, Finset.mem_singleton_self (d : ℝ)⟩, hd.2⟩
    · intro a _ b _ hab; exact Nat.cast_injective hab
    · intro x hx
      simp only [Finset.mem_filter] at hx
      rcases Finset.mem_sup.mp hx.1 with ⟨d, hd, hdx⟩
      rw [Finset.mem_singleton.mp hdx] at hx
      exact ⟨d, by simp only [Finset.mem_filter]; exact ⟨hd, hx.2⟩, (Finset.mem_singleton.mp hdx).symm⟩)
