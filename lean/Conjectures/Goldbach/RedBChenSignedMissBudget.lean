import Mathlib

namespace ChenSignedBudget

private abbrev rough (z n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p

private abbrev band (z₀ z₁ n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)

private abbrev triple (z₀ z₁ n : ℕ) : Prop :=
  rough z₀ n ∧ ArithmeticFunction.cardFactors n = 3 ∧ (band z₀ z₁ n).card = 1 ∧
    ∀ q ∈ band z₀ z₁ n, ¬ q^2 ∣ n

private abbrev square (z₀ z₁ n : ℕ) : Prop :=
  rough z₀ n ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q^2 ∣ n

private theorem factorPowerLE {z n : ℕ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) :
    z ^ ArithmeticFunction.cardFactors n ≤ n := by
  calc
    z ^ ArithmeticFunction.cardFactors n ≤ n.primeFactorsList.prod := by
      rw [ArithmeticFunction.cardFactors_apply]
      exact List.pow_length_le_prod _ _ (fun p hp =>
        h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
    _ = n := Nat.prod_primeFactorsList hn

private theorem quotientDvd {n q : ℕ} (hq : q ∣ n) : n/q ∣ n :=
  ⟨q, (Nat.div_mul_cancel hq).symm⟩

private theorem quotientRough {z n q : ℕ} (h : rough z n) (hq : q ∣ n) : rough z (n/q) := by
  have hn : n/q ≠ 0 := by
    intro hzero
    have he := Nat.div_mul_cancel hq
    rw [hzero, zero_mul] at he
    exact h.1 he.symm
  exact ⟨hn, fun p hp hd => h.2 p hp (hd.trans (quotientDvd hq))⟩

private theorem pointwise {n z₀ z₁ : ℕ} (hn : 0 < n) (hz₀ : 2 ≤ z₀) (hzz : z₀ ≤ z₁)
    (hSize : n < z₁^3) (wm : ℝ) (wp : ℕ → ℝ) : (by
      classical
      exact
        wm ≤ (if rough z₀ n then (1 : ℝ) else 0) →
        (∀ q, (if rough z₀ (n/q) then (1 : ℝ) else 0) ≤ wp q ∧ 0 ≤ wp q) →
        let W := wm - (1/2:ℝ) * ∑ q ∈ band z₀ z₁ n, wp q
        W - W * (-1:ℝ)^ArithmeticFunction.cardFactors n ≤
          (if n.Prime ∧ z₀ ≤ n then (2 : ℝ) else 0) +
          (if triple z₀ z₁ n then (1 : ℝ) else 0) +
          (if square z₀ z₁ n then (1 : ℝ) else 0)) := by
  classical
  intro hwm hwp W
  let B := band z₀ z₁ n
  let I : ℝ := if n.Prime ∧ z₀ ≤ n then 2 else 0
  let J : ℝ := if triple z₀ z₁ n then 1 else 0
  let K : ℝ := if square z₀ z₁ n then 1 else 0
  change W - W * (-1:ℝ)^ArithmeticFunction.cardFactors n ≤ I + J + K
  have hi0 : 0 ≤ I := by dsimp only [I]; split_ifs <;> norm_num
  have hj0 : 0 ≤ J := by dsimp only [J]; split_ifs <;> norm_num
  have hk0 : 0 ≤ K := by dsimp only [K]; split_ifs <;> norm_num
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with he | ho
  · rw [he.neg_one_pow]
    linarith only [hi0, hj0, hk0]
  · rw [ho.neg_one_pow]
    by_cases hR : rough z₀ n
    · have absentCard (m : ℕ) (hmd : m ∣ n) (hm : m ≠ 0)
          (hAbsent : ∀ q ∈ B, ¬ q ∣ m) : ArithmeticFunction.cardFactors m < 3 := by
        by_contra hToo
        have hge : 3 ≤ ArithmeticFunction.cardFactors m := Nat.le_of_not_gt hToo
        have hPrimeBound (q : ℕ) (hq : q.Prime) (hd : q ∣ m) : z₁ ≤ q := by
          by_contra hlt
          have hqd := hd.trans hmd
          have hmem : q ∈ B :=
            Finset.mem_filter.mpr ⟨hq.mem_primeFactors hqd hn.ne', hR.2 q hq hqd, Nat.lt_of_not_ge hlt⟩
          exact hAbsent q hmem hd
        have hpow := factorPowerLE hm hPrimeBound
        have hpow3 : z₁^3 ≤ z₁^ArithmeticFunction.cardFactors m :=
          Nat.pow_le_pow_right (by omega) hge
        exact (not_lt_of_ge (hpow3.trans (hpow.trans (Nat.le_of_dvd hn hmd)))) hSize
      have hSum : (B.card : ℝ) ≤ ∑ q ∈ B, wp q := by
        calc
          (B.card : ℝ) = ∑ _q ∈ B, (1 : ℝ) := by simp
          _ ≤ ∑ q ∈ B, wp q := Finset.sum_le_sum (by
            intro q hq
            have hqD := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
            simpa only [ite_eq_left (quotientRough hR hqD)] using (hwp q).1)
      have hwm1 : wm ≤ 1 := by simpa only [ite_eq_left hR] using hwm
      have hW : 2*W ≤ 2 - (B.card : ℝ) := by
        change 2*(wm - (1/2:ℝ) * ∑ q ∈ B, wp q) ≤ _
        linarith only [hwm1, hSum]
      by_cases hp : n.Prime
      · have hi : I = 2 := ite_eq_left (show n.Prime ∧ z₀ ≤ n from ⟨hp, hR.2 n hp dvd_rfl⟩)
        linarith only [hW, hi, hj0, hk0, Nat.cast_nonneg (α := ℝ) B.card]
      · have hcard3 : 3 ≤ ArithmeticFunction.cardFactors n := by
          have hne : ArithmeticFunction.cardFactors n ≠ 1 :=
            fun h => hp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
          obtain ⟨k,hk⟩ := ho
          omega
        by_cases hMany : 2 ≤ B.card
        · have hManyR : (2 : ℝ) ≤ B.card := by exact_mod_cast hMany
          linarith only [hW, hManyR, hi0, hj0, hk0]
        · have hOne : B.card = 1 := by
            by_contra hNo
            have hEmpty : B = ∅ := Finset.card_eq_zero.mp (by omega)
            have hSmall := absentCard n dvd_rfl hn.ne' (by
              intro q hq
              simp only [hEmpty, Finset.notMem_empty] at hq)
            omega
          have hOneR : (B.card : ℝ) = 1 := by exact_mod_cast hOne
          obtain ⟨q,hSingleton⟩ := Finset.card_eq_one.mp hOne
          have hq : q ∈ B := hSingleton.symm ▸ Finset.mem_singleton_self q
          have hqData := Finset.mem_filter.mp hq
          have hqPrime := Nat.prime_of_mem_primeFactors hqData.1
          have hqD := Nat.dvd_of_mem_primeFactors hqData.1
          by_cases hSq : q^2 ∣ n
          · have hk : K = 1 := ite_eq_left
                (show square z₀ z₁ n from ⟨hR, q, hqPrime, hqData.2.1, hqData.2.2, hSq⟩)
            linarith only [hW, hOneR, hi0, hj0, hk]
          · have hQ := quotientRough hR hqD
            have hSmall := absentCard (n/q) (quotientDvd hqD) hQ.1 (by
              intro p hpB hpD
              have hpq := Finset.mem_singleton.mp (hSingleton ▸ hpB)
              subst p
              apply hSq
              simpa only [pow_two, Nat.mul_div_cancel' hqD] using Nat.mul_dvd_mul_left q hpD)
            have hFact : ArithmeticFunction.cardFactors n = ArithmeticFunction.cardFactors (n/q)+1 := calc
              _ = ArithmeticFunction.cardFactors ((n/q)*q) :=
                congrArg _ (Nat.div_mul_cancel hqD).symm
              _ = _ := by rw [ArithmeticFunction.cardFactors_mul hQ.1 hqPrime.ne_zero,
                ArithmeticFunction.cardFactors_apply_prime hqPrime]
            have hT : triple z₀ z₁ n := ⟨hR, by omega, hOne, by
              intro p hp
              change p ∈ B at hp
              have hpq := Finset.mem_singleton.mp (hSingleton ▸ hp)
              subst p
              exact hSq⟩
            have hj : J = 1 := ite_eq_left hT
            linarith only [hW, hOneR, hi0, hj, hk0]
    · have hwm0 : wm ≤ 0 := by simpa only [ite_eq_right hR] using hwm
      have hs : 0 ≤ ∑ q ∈ B, wp q := Finset.sum_nonneg (fun q _ => (hwp q).2)
      change (wm - (1/2:ℝ) * ∑ q ∈ B, wp q) -
        (wm - (1/2:ℝ) * ∑ q ∈ B, wp q)*(-1) ≤ I+J+K
      linarith only [hwm0, hs, hi0, hj0, hk0]

private theorem sumBound {N z₀ z₁ : ℕ} (hz₀ : 2 ≤ z₀) (hzz : z₀ ≤ z₁) (hSize : N < z₁^3)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p < N) (wm : ℕ → ℝ) (wp : ℕ → ℕ → ℝ) : (by
      classical
      exact
        (∀ p ∈ P, wm p ≤ if rough z₀ (N-p) then (1:ℝ) else 0) →
        (∀ p ∈ P, ∀ q, (if rough z₀ ((N-p)/q) then (1:ℝ) else 0) ≤ wp p q ∧ 0 ≤ wp p q) →
        let W := fun p => wm p-(1/2:ℝ)*∑ q ∈ band z₀ z₁ (N-p), wp p q
        (∑ p ∈ P, W p) - (∑ p ∈ P, W p*(-1:ℝ)^ArithmeticFunction.cardFactors (N-p)) ≤
          2*((P.filter (fun p => (N-p).Prime ∧ z₀ ≤ N-p)).card:ℝ) +
          ((P.filter (fun p => triple z₀ z₁ (N-p))).card:ℝ) +
          ((P.filter (fun p => square z₀ z₁ (N-p))).card:ℝ)) := by
  classical
  intro hwm hwp W
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ P, ((if (N-p).Prime ∧ z₀ ≤ N-p then (2:ℝ) else 0) +
        (if triple z₀ z₁ (N-p) then (1:ℝ) else 0) +
        (if square z₀ z₁ (N-p) then (1:ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact pointwise (Nat.sub_pos_of_lt (hP p hp)) hz₀ hzz
        ((Nat.sub_le N p).trans_lt hSize) (wm p) (wp p) (hwm p hp) (hwp p hp)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, one_mul, mul_comm]

end ChenSignedBudget

theorem Conjectures.Goldbach.RedBChenSignedMissBudget : (by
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
    (∀ p ∈ P, ¬ (N-p).Prime) → M-T-E ≤ L) := by
  classical
  intro rough band p3 sq N z₀ z₁ hz₀ hzz hSize P wm wp hwm hwp W M L T E hMiss
  have hB := ChenSignedBudget.sumBound hz₀ hzz hSize P
    (fun p hp => Finset.mem_range.mp (Finset.mem_filter.mp hp).1) wm wp hwm hwp
  change M - L ≤ 2*((P.filter (fun p => (N-p).Prime ∧ z₀ ≤ N-p)).card:ℝ) + T + E at hB
  have hEmpty : P.filter (fun p => (N-p).Prime ∧ z₀ ≤ N-p) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hMiss p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1
  rw [hEmpty] at hB
  simp only [Finset.card_empty,Nat.cast_zero,mul_zero,zero_add] at hB
  linarith only [hB]
