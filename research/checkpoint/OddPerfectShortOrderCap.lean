import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace OddPerfectBlue

private def sigma (n : ℕ) : ℕ := n.divisors.sum id

private def incoming (n q : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)

private noncomputable def degree (p q : ℕ) : ℕ := orderOf (p : ZMod q)

private noncomputable def targets (D n : ℕ) (choose : ℕ → ℕ → Prop) : Finset ℕ := by
  classical
  exact n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
    0 < degree p q ∧ degree p q ≤ D ∧ choose p q

private noncomputable def captured (D n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter fun q =>
    ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sigma (p ^ n.factorization p) ∧
      ∃ h ∈ Finset.Icc 1 D, p ^ h % q = 1

private theorem mem_incoming {n p q : ℕ} :
    p ∈ incoming n q ↔ p ∈ n.primeFactors ∧ p ≠ q ∧ q ∣ sigma (p ^ n.factorization p) := by
  simp only [incoming, Finset.mem_filter]

private theorem mem_targets {D n q : ℕ} {choose : ℕ → ℕ → Prop} :
    q ∈ targets D n choose ↔ q ∈ n.primeFactors ∧ ∃ p ∈ incoming n q,
      0 < degree p q ∧ degree p q ≤ D ∧ choose p q := by
  simp only [targets, Finset.mem_filter]

private theorem mem_captured {D n q : ℕ} : q ∈ captured D n ↔
    q ∈ n.primeFactors ∧ ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sigma (p ^ n.factorization p) ∧
      ∃ h ∈ Finset.Icc 1 D, p ^ h % q = 1 := by
  simp only [captured, Finset.mem_filter]

private theorem shortOrder_iff {p q D : ℕ} (hq : q.Prime) :
    (∃ h ∈ Finset.Icc 1 D, p ^ h % q = 1) ↔ (0 < degree p q ∧ degree p q ≤ D) := by
  have congruence (h : ℕ) : ((p : ZMod q) ^ h = 1) ↔ p ^ h % q = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change p ^ h % q = 1 % q ↔ p ^ h % q = 1
    rw [Nat.mod_eq_of_lt hq.one_lt]
  constructor
  · rintro ⟨h, hh, hv⟩
    rcases Finset.mem_Icc.mp hh with ⟨hl, hu⟩
    have hpos : 0 < h := Nat.zero_lt_of_lt hl
    have hpow := (congruence h).mpr hv
    have hfin := isOfFinOrder_iff_pow_eq_one.mpr ⟨h, hpos, hpow⟩
    exact ⟨hfin.orderOf_pos, (Nat.le_of_dvd hpos (orderOf_dvd_of_pow_eq_one hpow)).trans hu⟩
  · rintro ⟨hpos, hbound⟩
    exact ⟨degree p q, Finset.mem_Icc.mpr ⟨hpos, hbound⟩,
      (congruence _).mp (pow_orderOf_eq_one (p : ZMod q))⟩

private theorem cap_of_four
    (hOne : ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect → (targets 1 n (fun _ _ => True)).card ≤ A)
    (hEuler : ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets D n (fun p q => 1 < degree p q ∧ Odd (n.factorization p))).card ≤ A)
    (hUp : ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ p < q)).card ≤ A)
    (hDown : ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ q < p)).card ≤ A) :
    ∀ D : ℕ, ∃ C : ℕ, ∀ n : ℕ, Odd n → n.Perfect → (captured D n).card ≤ C := by
  classical
  intro D
  obtain ⟨A₁, oneBound⟩ := hOne
  obtain ⟨A₂, eulerBound⟩ := hEuler D
  obtain ⟨A₃, upBound⟩ := hUp D
  obtain ⟨A₄, downBound⟩ := hDown D
  refine ⟨A₁ + A₂ + A₃ + A₄, ?_⟩
  intro n hn hp
  let one := targets 1 n (fun _ _ => True)
  let euler := targets D n (fun p q => 1 < degree p q ∧ Odd (n.factorization p))
  let up := targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ p < q)
  let down := targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ q < p)
  have covered : captured D n ⊆ one ∪ euler ∪ up ∪ down := by
    intro q hq
    rcases mem_captured.mp hq with ⟨hq', p, hp', hne, hsigma, hpow⟩
    obtain ⟨hpos, hbound⟩ := (shortOrder_iff (Nat.prime_of_mem_primeFactors hq')).mp hpow
    have hedge : p ∈ incoming n q := mem_incoming.mpr ⟨hp', hne, hsigma⟩
    by_cases hOneOrder : degree p q ≤ 1
    · have hmem : q ∈ one := mem_targets.mpr ⟨hq', p, hedge, hpos, hOneOrder, trivial⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))
    · have hlarge := Nat.lt_of_not_ge hOneOrder
      rcases Nat.even_or_odd (n.factorization p) with heven | hodd
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : q ∈ up := mem_targets.mpr ⟨hq', p, hedge, hpos, hbound, hlarge, heven, hlt⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
        · have hmem : q ∈ down := mem_targets.mpr ⟨hq', p, hedge, hpos, hbound, hlarge, heven, hgt⟩
          exact Finset.mem_union_right _ hmem
      · have hmem : q ∈ euler := mem_targets.mpr ⟨hq', p, hedge, hpos, hbound, hlarge, hodd⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
  have h₁ : one.card ≤ A₁ := oneBound n hn hp
  have h₂ : euler.card ≤ A₂ := eulerBound n hn hp
  have h₃ : up.card ≤ A₃ := upBound n hn hp
  have h₄ : down.card ≤ A₄ := downBound n hn hp
  have h₁₂ := Finset.card_union_le one euler
  have h₁₂₃ := Finset.card_union_le (one ∪ euler) up
  have h₁₂₃₄ := Finset.card_union_le (one ∪ euler ∪ up) down
  have hcov := Finset.card_le_card covered
  omega

example : (by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
      n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
        0 < degree p q ∧ degree p q ≤ D ∧ choose p q
    ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets 1 n (fun _ _ => True)).card ≤ A) →
(by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
      n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
        0 < degree p q ∧ degree p q ≤ D ∧ choose p q
    ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets D n (fun p q => 1 < degree p q ∧ Odd (n.factorization p))).card ≤ A) →
(by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
      n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
        0 < degree p q ∧ degree p q ≤ D ∧ choose p q
    ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ p < q)).card ≤ A) →
(by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
      n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
        0 < degree p q ∧ degree p q ≤ D ∧ choose p q
    ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ q < p)).card ≤ A) →
(by
  classical
  exact
    let sigma := fun n : ℕ => n.divisors.sum id
    let captured := fun D n : ℕ => (n.primeFactors.filter fun q =>
      ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sigma (p ^ n.factorization p) ∧
        ∃ h ∈ Finset.Icc 1 D, p ^ h % q = 1).card
    ∀ D : ℕ, ∃ C : ℕ, ∀ n : ℕ, Odd n → n.Perfect → captured D n ≤ C) := cap_of_four

end OddPerfectBlue
