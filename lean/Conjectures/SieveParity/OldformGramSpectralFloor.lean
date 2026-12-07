import Mathlib

namespace OldformGramAux

open scoped Classical

private noncomputable def gramKernel (D : ℕ) (α : ℕ → ℝ) (d₁ d₂ : ℕ) : ℝ :=
  ∏ p ∈ D.primeFactors, if ((p ∣ d₁) ↔ (p ∣ d₂)) then (1 : ℝ) else α p

private noncomputable def gramQuad (D : ℕ) (α v : ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ D.divisors, ∑ d₂ ∈ D.divisors, v d₁ * v d₂ * gramKernel D α d₁ d₂

private lemma divisors_mul_prime {p D' : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ D') (hD' : 1 ≤ D') :
    Disjoint D'.divisors (D'.divisors.image (p * ·)) ∧
      (p * D').divisors = D'.divisors ∪ D'.divisors.image (p * ·) := by
  have hD'0 : D' ≠ 0 := by omega
  have hpD'0 : p * D' ≠ 0 := mul_ne_zero hp.ne_zero hD'0
  constructor
  · rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    have hdvd : d ∣ D' := (Nat.mem_divisors.mp hd₁).1
    rcases Finset.mem_image.mp hd₂ with ⟨k, _, rfl⟩
    exact hnd (dvd_trans (dvd_mul_right p k) hdvd)
  · ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hd, _⟩
      by_cases hpd : p ∣ d
      · right
        rcases hpd with ⟨k, rfl⟩
        refine ⟨k, ⟨?_, hD'0⟩, rfl⟩
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      · left
        refine ⟨?_, hD'0⟩
        have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        exact hcop.dvd_of_dvd_mul_left hd
    · rintro (⟨hd, _⟩ | ⟨k, ⟨hk, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hd p, hpD'0⟩
      · exact ⟨mul_dvd_mul_left p hk, hpD'0⟩

private lemma sum_divisors_mul_prime {p D' : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ D') (hD' : 1 ≤ D')
    (f : ℕ → ℝ) :
    ∑ d ∈ (p * D').divisors, f d = (∑ d ∈ D'.divisors, f d) + ∑ d ∈ D'.divisors, f (p * d) := by
  obtain ⟨hdisj, hunion⟩ := divisors_mul_prime hp hnd hD'
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image]
  intro x _ y _ hxy
  exact mul_left_cancel₀ hp.ne_zero hxy

private lemma primeFactors_mul_prime {p D' : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ D') (hD' : 1 ≤ D') :
    p ∉ D'.primeFactors ∧ (p * D').primeFactors = insert p D'.primeFactors := by
  have hD'0 : D' ≠ 0 := by omega
  constructor
  · intro hmem
    exact hnd (Nat.mem_primeFactors.mp hmem).2.1
  · rw [Nat.primeFactors_mul hp.ne_zero hD'0, hp.primeFactors, Finset.singleton_union]

private lemma gramKernel_split {p D' d₁ d₂ : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ D') (hD' : 1 ≤ D')
    (α : ℕ → ℝ) (hd₁ : d₁ ∈ D'.divisors) (hd₂ : d₂ ∈ D'.divisors) :
    gramKernel (p * D') α d₁ d₂ = gramKernel D' α d₁ d₂ ∧
    gramKernel (p * D') α (p * d₁) (p * d₂) = gramKernel D' α d₁ d₂ ∧
    gramKernel (p * D') α d₁ (p * d₂) = α p * gramKernel D' α d₁ d₂ ∧
    gramKernel (p * D') α (p * d₁) d₂ = α p * gramKernel D' α d₁ d₂ := by
  obtain ⟨hpnot, hpf⟩ := primeFactors_mul_prime hp hnd hD'
  have hdvd₁ : d₁ ∣ D' := (Nat.mem_divisors.mp hd₁).1
  have hdvd₂ : d₂ ∣ D' := (Nat.mem_divisors.mp hd₂).1
  have hnp₁ : ¬ p ∣ d₁ := fun h => hnd (h.trans hdvd₁)
  have hnp₂ : ¬ p ∣ d₂ := fun h => hnd (h.trans hdvd₂)
  have hpp₁ : p ∣ p * d₁ := dvd_mul_right p d₁
  have hpp₂ : p ∣ p * d₂ := dvd_mul_right p d₂
  have hq_mul : ∀ q ∈ D'.primeFactors, ∀ x : ℕ, (q ∣ p * x) ↔ (q ∣ x) := by
    intro q hq x
    have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
    have hqne : q ≠ p := fun heq => hpnot (heq ▸ hq)
    have hqnp : ¬ q ∣ p := (Nat.prime_dvd_prime_iff_eq hqp hp).not.mpr hqne
    constructor
    · intro hqx
      exact (hqp.dvd_mul.mp hqx).resolve_left hqnp
    · intro hqx
      exact dvd_mul_of_dvd_right hqx p
  have hprod₁ : ∏ q ∈ D'.primeFactors, (if ((q ∣ p * d₁) ↔ (q ∣ p * d₂)) then (1 : ℝ) else α q) =
      gramKernel D' α d₁ d₂ := by
    refine Finset.prod_congr rfl fun q hq => ?_
    simp only [hq_mul q hq d₁, hq_mul q hq d₂]
  have hprod₂ : ∏ q ∈ D'.primeFactors, (if ((q ∣ d₁) ↔ (q ∣ p * d₂)) then (1 : ℝ) else α q) =
      gramKernel D' α d₁ d₂ := by
    refine Finset.prod_congr rfl fun q hq => ?_
    simp only [hq_mul q hq d₂]
  have hprod₃ : ∏ q ∈ D'.primeFactors, (if ((q ∣ p * d₁) ↔ (q ∣ d₂)) then (1 : ℝ) else α q) =
      gramKernel D' α d₁ d₂ := by
    refine Finset.prod_congr rfl fun q hq => ?_
    simp only [hq_mul q hq d₁]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gramKernel
    rw [hpf, Finset.prod_insert hpnot]
    simp only [hnp₁, hnp₂, iff_self, ite_true, one_mul]
  · unfold gramKernel
    rw [hpf, Finset.prod_insert hpnot]
    simp only [hpp₁, hpp₂, iff_self, ite_true, one_mul]
    exact hprod₁
  · unfold gramKernel
    rw [hpf, Finset.prod_insert hpnot]
    simp only [hnp₁, hpp₂, false_iff, not_true_eq_false, ite_false]
    exact congrArg (α p * ·) hprod₂
  · unfold gramKernel
    rw [hpf, Finset.prod_insert hpnot]
    simp only [hpp₁, hnp₂, true_iff, ite_false]
    exact congrArg (α p * ·) hprod₃

private lemma gramQuad_mul_prime {p D' : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ D') (hD' : 1 ≤ D')
    (α v : ℕ → ℝ) :
    gramQuad (p * D') α v =
      ((1 + α p) / 2) * gramQuad D' α (fun d => v d + v (p * d)) +
        ((1 - α p) / 2) * gramQuad D' α (fun d => v d - v (p * d)) := by
  unfold gramQuad
  rw [sum_divisors_mul_prime hp hnd hD']
  simp_rw [sum_divisors_mul_prime hp hnd hD']
  have h00 : ∑ d₁ ∈ D'.divisors, ∑ d₂ ∈ D'.divisors, v d₁ * v d₂ * gramKernel (p * D') α d₁ d₂ =
      ∑ d₁ ∈ D'.divisors, ∑ d₂ ∈ D'.divisors, v d₁ * v d₂ * gramKernel D' α d₁ d₂ := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [(gramKernel_split hp hnd hD' α hd₁ hd₂).1]
  have h11 : ∑ d₁ ∈ D'.divisors, ∑ d₂ ∈ D'.divisors,
        v (p * d₁) * v (p * d₂) * gramKernel (p * D') α (p * d₁) (p * d₂) =
      ∑ d₁ ∈ D'.divisors, ∑ d₂ ∈ D'.divisors,
        v (p * d₁) * v (p * d₂) * gramKernel D' α d₁ d₂ := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [(gramKernel_split hp hnd hD' α hd₁ hd₂).2.1]
  have h01 : ∑ d₁ ∈ D'.divisors, ∑ d₂ ∈ D'.divisors,
        v d₁ * v (p * d₂) * gramKernel (p * D') α d₁ (p * d₂) =
      ∑ d₁ ∈ D'.divisors, ∑ d₂ ∈ D'.divisors,
        v d₁ * v (p * d₂) * (α p * gramKernel D' α d₁ d₂) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [(gramKernel_split hp hnd hD' α hd₁ hd₂).2.2.1]
  have h10 : ∑ d₁ ∈ D'.divisors, ∑ d₂ ∈ D'.divisors,
        v (p * d₁) * v d₂ * gramKernel (p * D') α (p * d₁) d₂ =
      ∑ d₁ ∈ D'.divisors, ∑ d₂ ∈ D'.divisors,
        v (p * d₁) * v d₂ * (α p * gramKernel D' α d₁ d₂) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [(gramKernel_split hp hnd hD' α hd₁ hd₂).2.2.2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h00, h01, h10, h11]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
  ring

private lemma prod_one_sub_abs_nonneg {D : ℕ} {α : ℕ → ℝ} (hα : ∀ p ∈ D.primeFactors, |α p| < 1) :
    0 ≤ ∏ p ∈ D.primeFactors, (1 - |α p|) := by
  refine Finset.prod_nonneg fun p hp => ?_
  linarith [hα p hp]

private lemma main_aux : ∀ (n D : ℕ) (α v : ℕ → ℝ),
    D.primeFactors.card = n → 1 ≤ D → Squarefree D → (∀ p ∈ D.primeFactors, |α p| < 1) →
    (∏ p ∈ D.primeFactors, (1 - |α p|)) * (∑ d ∈ D.divisors, (v d) ^ 2) ≤ gramQuad D α v := by
  intro n
  induction n with
  | zero =>
    intro D α v hcard hD _ _
    have hD1 : D = 1 := by
      by_contra hne
      have hgt1 : 1 < D := by omega
      have hmin_prime : D.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_mem : D.minFac ∈ D.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmin_prime, Nat.minFac_dvd D, by omega⟩
      have hpos : 0 < D.primeFactors.card := Finset.card_pos.mpr ⟨D.minFac, hmin_mem⟩
      omega
    subst hD1
    simp [gramQuad, gramKernel, sq]
  | succ n ih =>
    intro D α v hcard hD hsq hα
    have hpos_card : 0 < D.primeFactors.card := by omega
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hpos_card
    have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hpdvd : p ∣ D := (Nat.mem_primeFactors.mp hp_mem).2.1
    set D' := D / p
    have hD_eq : D = p * D' := (Nat.mul_div_cancel' hpdvd).symm
    have hD' : 1 ≤ D' := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
    have hsq' : Squarefree D' := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hD_eq⟩
    have hnd : ¬ p ∣ D' := by
      intro hpD'
      have hpp : p * p ∣ D := by
        rw [hD_eq]
        exact mul_dvd_mul_left p hpD'
      exact hp.not_isUnit (hsq p hpp)
    have hα_p : |α p| < 1 := hα p hp_mem
    obtain ⟨hpnot', hpf'⟩ := primeFactors_mul_prime hp hnd hD'
    have hpf : D.primeFactors = insert p D'.primeFactors := by
      rw [hD_eq]
      exact hpf'
    have hcard' : D'.primeFactors.card = n := by
      rw [hpf, Finset.card_insert_of_notMem hpnot'] at hcard
      exact Nat.succ.inj hcard
    have hα' : ∀ q ∈ D'.primeFactors, |α q| < 1 := by
      intro q hq
      apply hα q
      rw [hpf]
      exact Finset.mem_insert_of_mem hq
    let uPlus : ℕ → ℝ := fun d => v d + v (p * d)
    let uMinus : ℕ → ℝ := fun d => v d - v (p * d)
    have hplus := ih D' α uPlus hcard' hD' hsq' hα'
    have hminus := ih D' α uMinus hcard' hD' hsq' hα'
    have hP'_nn : 0 ≤ ∏ q ∈ D'.primeFactors, (1 - |α q|) := prod_one_sub_abs_nonneg hα'
    have hgp_nn : 0 ≤ gramQuad D' α uPlus :=
      (mul_nonneg hP'_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hplus
    have hgm_nn : 0 ≤ gramQuad D' α uMinus :=
      (mul_nonneg hP'_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hminus
    have hc0 : 0 ≤ (1 - |α p|) / 2 := by linarith
    have hc_plus : (1 - |α p|) / 2 ≤ (1 + α p) / 2 := by
      linarith [neg_abs_le (α p)]
    have hc_minus : (1 - |α p|) / 2 ≤ (1 - α p) / 2 := by
      linarith [le_abs_self (α p)]
    have hprod_eq : (∏ q ∈ D.primeFactors, (1 - |α q|)) =
        (1 - |α p|) * ∏ q ∈ D'.primeFactors, (1 - |α q|) := by
      rw [hpf, Finset.prod_insert hpnot']
    have hsum_eq : ∑ d ∈ D.divisors, (v d) ^ 2 =
        ∑ d ∈ D'.divisors, ((v d) ^ 2 + (v (p * d)) ^ 2) := by
      rw [hD_eq, sum_divisors_mul_prime hp hnd hD', Finset.sum_add_distrib]
    have hquad_eq : ∑ d ∈ D'.divisors, ((v d) ^ 2 + (v (p * d)) ^ 2) =
        ((∑ d ∈ D'.divisors, (uPlus d) ^ 2) + ∑ d ∈ D'.divisors, (uMinus d) ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [uPlus, uMinus]
      ring
    have hlhs_eq : (∏ q ∈ D.primeFactors, (1 - |α q|)) * (∑ d ∈ D.divisors, (v d) ^ 2) =
        ((1 - |α p|) / 2) * ((∏ q ∈ D'.primeFactors, (1 - |α q|)) * ∑ d ∈ D'.divisors, (uPlus d) ^ 2) +
          ((1 - |α p|) / 2) * ((∏ q ∈ D'.primeFactors, (1 - |α q|)) * ∑ d ∈ D'.divisors, (uMinus d) ^ 2) := by
      rw [hprod_eq, hsum_eq, hquad_eq]
      ring
    have hstep1 :
        ((1 - |α p|) / 2) * ((∏ q ∈ D'.primeFactors, (1 - |α q|)) * ∑ d ∈ D'.divisors, (uPlus d) ^ 2) +
          ((1 - |α p|) / 2) * ((∏ q ∈ D'.primeFactors, (1 - |α q|)) * ∑ d ∈ D'.divisors, (uMinus d) ^ 2) ≤
        ((1 - |α p|) / 2) * gramQuad D' α uPlus + ((1 - |α p|) / 2) * gramQuad D' α uMinus := by
      linarith [mul_le_mul_of_nonneg_left hplus hc0, mul_le_mul_of_nonneg_left hminus hc0]
    have hstep2 :
        ((1 - |α p|) / 2) * gramQuad D' α uPlus + ((1 - |α p|) / 2) * gramQuad D' α uMinus ≤
        ((1 + α p) / 2) * gramQuad D' α uPlus + ((1 - α p) / 2) * gramQuad D' α uMinus := by
      linarith [mul_le_mul_of_nonneg_right hc_plus hgp_nn, mul_le_mul_of_nonneg_right hc_minus hgm_nn]
    have hrhs_eq : gramQuad D α v =
        ((1 + α p) / 2) * gramQuad D' α uPlus + ((1 - α p) / 2) * gramQuad D' α uMinus := by
      rw [hD_eq]
      exact gramQuad_mul_prime hp hnd hD' α v
    linarith

end OldformGramAux

theorem Conjectures.SieveParity.OldformGramSpectralFloor : (letI := Classical.propDecidable; ∀ (D : ℕ) (α : ℕ → ℝ) (v : ℕ → ℝ), 1 ≤ D → Squarefree D → (∀ p ∈ D.primeFactors, |α p| < 1) → (∏ p ∈ D.primeFactors, (1 - |α p|)) * (∑ d ∈ D.divisors, (v d) ^ 2) ≤ ∑ d₁ ∈ D.divisors, ∑ d₂ ∈ D.divisors, v d₁ * v d₂ * (∏ p ∈ D.primeFactors, if ((p ∣ d₁) ↔ (p ∣ d₂)) then (1 : ℝ) else α p)) := by
  classical
  intro D α v hD hsq hα
  have hmain := OldformGramAux.main_aux D.primeFactors.card D α v rfl hD hsq hα
  refine hmain.trans_eq ?_
  unfold OldformGramAux.gramQuad OldformGramAux.gramKernel
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> rfl
