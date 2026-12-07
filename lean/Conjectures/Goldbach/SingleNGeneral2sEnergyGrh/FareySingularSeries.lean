import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.TentKernel

/-!
Farey dissection of [0, 1], Ramanujan sums, singular-series lower bounds for arbitrary even q,
and exact O(log X) L^1 major-arc energy bound.
-/

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

private lemma moebius_sq_eq_one_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma moebius_abs_eq_sq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    |(ArithmeticFunction.moebius n : ℝ)| = (ArithmeticFunction.moebius n : ℝ) ^ 2 := by
  rw [moebius_sq_eq_one_of_squarefree hn, ArithmeticFunction.moebius_apply_of_squarefree hn]
  push_cast
  rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Farey list of order `Q ≥ 1`: consecutive pairs satisfy `c₂ * r₁ - c₁ * r₂ = 1` and `r₁ + r₂ > Q`,
and every reduced fraction `0 ≤ c ≤ r ≤ Q` appears! -/
def fareyStep (Q : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if x.2 + y.2 = Q then
        x :: (x.1 + y.1, x.2 + y.2) :: fareyStep Q (y :: rest)
      else
        x :: fareyStep Q (y :: rest)

def fareyList : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 1), (1, 1)]
  | 1 => [(0, 1), (1, 1)]
  | Q + 1 => fareyStep (Q + 1) (fareyList Q)

/-- Inductive invariant of `fareyList Q` (`Q ≥ 1`). -/
structure FareyInv (Q : ℕ) (L : List (ℕ × ℕ)) : Prop where
  head_eq : L.head? = some (0, 1)
  last_eq : L.getLast? = some (1, 1)
  valid : ∀ x ∈ L, 1 ≤ x.2 ∧ x.2 ≤ Q ∧ x.1 ≤ x.2 ∧ Nat.Coprime x.1 x.2
  adj : L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2)
  complete : ∀ (c r : ℕ), 1 ≤ r → r ≤ Q → c ≤ r → Nat.Coprime c r → (c, r) ∈ L

lemma fareyStep_head {Q : ℕ} {x : ℕ × ℕ} {xs : List (ℕ × ℕ)} :
    (fareyStep Q (x :: xs)).head? = some x := by
  cases xs with
  | nil => rfl
  | cons y rest => unfold fareyStep; split_ifs <;> rfl

lemma fareyStep_last {Q : ℕ} {L : List (ℕ × ℕ)} (h : L ≠ []) :
    (fareyStep Q L).getLast? = L.getLast? := by
  induction L with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      have hne : y :: rest ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne
      have hne_step : fareyStep Q (y :: rest) ≠ [] := by
        cases rest with
        | nil => simp [fareyStep]
        | cons z rs => unfold fareyStep; split_ifs <;> simp
      unfold fareyStep; split_ifs
      · rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne_step, ih', List.getLast?_cons_cons]
      · rw [List.getLast?_cons_of_ne_nil hne_step, ih', List.getLast?_cons_cons]

lemma mem_fareyStep_of_mem {Q : ℕ} {x : ℕ × ℕ} {L : List (ℕ × ℕ)} (hx : x ∈ L) :
    x ∈ fareyStep Q L := by
  induction L with
  | nil => cases hx
  | cons a xs ih =>
    cases xs with
    | nil => simpa [fareyStep] using hx
    | cons b rest =>
      unfold fareyStep
      rcases List.mem_cons.mp hx with rfl | hmem
      · split_ifs <;> simp
      · split_ifs
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hmem))
        · exact List.mem_cons_of_mem _ (ih hmem)

lemma fareyStep_adj {Q : ℕ} {L : List (ℕ × ℕ)}
    (hpos : ∀ x ∈ L, 1 ≤ x.2)
    (hadj : L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2)) :
    (fareyStep (Q + 1) L).IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q + 1 < x.2 + y.2) := by
  induction L with
  | nil => simp [fareyStep]
  | cons x xs ih =>
    cases xs with
    | nil => simp [fareyStep]
    | cons y rest =>
      have hrel := List.isChain_cons_cons.mp hadj
      have htail := ih (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hrel.2
      have hxy := hrel.1
      have hx_pos : 1 ≤ x.2 := hpos x List.mem_cons_self
      have hy_pos : 1 ≤ y.2 := hpos y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hne_tail : ∃ rest', fareyStep (Q + 1) (y :: rest) = y :: rest' := by
        have hhd : (fareyStep (Q + 1) (y :: rest)).head? = some y := fareyStep_head
        cases h : fareyStep (Q + 1) (y :: rest) with
        | nil => rw [h] at hhd; simp at hhd
        | cons z zs => rw [h] at hhd; injection hhd with hz; exact ⟨zs, by rw [hz]⟩
      obtain ⟨rest', hrest'⟩ := hne_tail
      rw [hrest'] at htail
      unfold fareyStep
      rw [hrest']
      split_ifs with hsum
      · rw [List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨⟨by nlinarith only [hxy.1], by omega⟩, ⟨by nlinarith only [hxy.1], by omega⟩, htail⟩
      · rw [List.isChain_cons_cons]
        exact ⟨⟨hxy.1, by omega⟩, htail⟩

lemma fareyStep_valid {Q : ℕ} {L : List (ℕ × ℕ)}
    (hval : ∀ x ∈ L, 1 ≤ x.2 ∧ x.2 ≤ Q ∧ x.1 ≤ x.2 ∧ Nat.Coprime x.1 x.2)
    (hadj : L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2)) :
    ∀ z ∈ fareyStep (Q + 1) L, 1 ≤ z.2 ∧ z.2 ≤ Q + 1 ∧ z.1 ≤ z.2 ∧ Nat.Coprime z.1 z.2 := by
  induction L with
  | nil => intro z hz; simp [fareyStep] at hz
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro z hz; simp [fareyStep] at hz; rw [hz]
      obtain ⟨h1, h2, h3, h4⟩ := hval x List.mem_cons_self
      exact ⟨h1, by omega, h3, h4⟩
    | cons y rest =>
      have hrel := List.isChain_cons_cons.mp hadj
      have htail := ih (fun w hw => hval w (List.mem_cons_of_mem _ hw)) hrel.2
      have hxy := hrel.1
      have hx := hval x List.mem_cons_self
      have hy := hval y (List.mem_cons_of_mem _ List.mem_cons_self)
      intro z hz
      unfold fareyStep at hz
      split_ifs at hz with hsum
      · rcases List.mem_cons.mp hz with rfl | hz1
        · exact ⟨hx.1, by omega, hx.2.2.1, hx.2.2.2⟩
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · refine ⟨by omega, by omega, by omega, ?_⟩
            -- Coprime (x.1 + y.1) (x.2 + y.2) from y.1 * x.2 = x.1 * y.2 + 1!
            have hdet : y.1 * (x.2 + y.2) = (x.1 + y.1) * y.2 + 1 := by nlinarith [hxy.1]
            exact Nat.coprime_iff_gcd_eq_one.mpr (by
              have hd1 : Nat.gcd (x.1 + y.1) (x.2 + y.2) ∣ y.1 * (x.2 + y.2) :=
                dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
              have hd2 : Nat.gcd (x.1 + y.1) (x.2 + y.2) ∣ (x.1 + y.1) * y.2 :=
                dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
              have hd3 : Nat.gcd (x.1 + y.1) (x.2 + y.2) ∣ 1 := by
                have := Nat.dvd_sub hd1 hd2
                rwa [hdet, Nat.add_sub_cancel_left] at this
              exact Nat.dvd_one.mp hd3)
          · exact htail z hz2
      · rcases List.mem_cons.mp hz with rfl | hz1
        · exact ⟨hx.1, by omega, hx.2.2.1, hx.2.2.2⟩
        · exact htail z hz1

private lemma fareyStep_complete_aux {Q c : ℕ} (hcop : Nat.Coprime c (Q + 1)) :
    ∀ L : List (ℕ × ℕ),
      (∀ z ∈ L, 1 ≤ z.2 ∧ z.2 ≤ Q ∧ z.1 ≤ z.2 ∧ Nat.Coprime z.1 z.2) →
      L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2) →
      ∀ x₀ y₀ : ℕ × ℕ, L.head? = some x₀ → L.getLast? = some y₀ →
      x₀.1 * (Q + 1) < c * x₀.2 → c * y₀.2 < y₀.1 * (Q + 1) →
      (c, Q + 1) ∈ fareyStep (Q + 1) L := by
  intro L
  induction L with
  | nil => intro _ _ _ _ hh; simp at hh
  | cons x xs ihL =>
    cases xs with
    | nil =>
      intro _ _ x₀ y₀ hh hl h1 h2
      simp at hh hl; subst hh; subst hl; omega
    | cons y rest =>
      intro hval hadj x₀ y₀ hh hl hx0 hy0
      simp at hh; subst hh
      have hrel := List.isChain_cons_cons.mp hadj
      have hxy := hrel.1
      have hx_v := hval x List.mem_cons_self
      have hy_v := hval y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hneq : c * y.2 ≠ y.1 * (Q + 1) := by
        intro heq
        have hdvd : Q + 1 ∣ c * y.2 := ⟨y.1, by linarith⟩
        have hdvd2 : Q + 1 ∣ y.2 := hcop.symm.dvd_of_dvd_mul_left hdvd
        have := Nat.le_of_dvd hy_v.1 hdvd2
        omega
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · set a : ℕ := c * x.2 - x.1 * (Q + 1)
        set b : ℕ := y.1 * (Q + 1) - c * y.2
        have ha1 : 1 ≤ a := by dsimp [a]; omega
        have hb1 : 1 ≤ b := by dsimp [b]; omega
        have haZ : (a : ℤ) = (c : ℤ) * (x.2 : ℤ) - (x.1 : ℤ) * ((Q + 1 : ℕ) : ℤ) := by
          dsimp [a]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hbZ : (b : ℤ) = (y.1 : ℤ) * ((Q + 1 : ℕ) : ℤ) - (c : ℤ) * (y.2 : ℤ) := by
          dsimp [b]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hdetZ : (y.1 : ℤ) * (x.2 : ℤ) = (x.1 : ℤ) * (y.2 : ℤ) + 1 := by exact_mod_cast hxy.1
        have hQ1_eq : Q + 1 = a * y.2 + b * x.2 := by
          have hZ : ((Q + 1 : ℕ) : ℤ) = (a : ℤ) * (y.2 : ℤ) + (b : ℤ) * (x.2 : ℤ) := by
            rw [haZ, hbZ]
            calc ((Q + 1 : ℕ) : ℤ) = ((Q + 1 : ℕ) : ℤ) * ((y.1 : ℤ) * (x.2 : ℤ) - (x.1 : ℤ) * (y.2 : ℤ)) := by
                  rw [hdetZ]; ring
              _ = _ := by ring
          exact_mod_cast hZ
        have hc_eq : c = a * y.1 + b * x.1 := by
          have hZ : (c : ℤ) = (a : ℤ) * (y.1 : ℤ) + (b : ℤ) * (x.1 : ℤ) := by
            rw [haZ, hbZ]
            calc (c : ℤ) = (c : ℤ) * ((y.1 : ℤ) * (x.2 : ℤ) - (x.1 : ℤ) * (y.2 : ℤ)) := by
                  rw [hdetZ]; ring
              _ = _ := by ring
          exact_mod_cast hZ
        have ha_eq : a = 1 := by
          by_contra ha_ne
          have ha2 : 2 ≤ a := by omega
          have h1 : 2 * y.2 ≤ a * y.2 := Nat.mul_le_mul_right y.2 ha2
          have h2 : 1 * x.2 ≤ b * x.2 := Nat.mul_le_mul_right x.2 hb1
          have hle : Q + 1 ≤ x.2 + y.2 := by omega
          have hy1 : 1 ≤ y.2 := hy_v.1
          omega
        have hb_eq : b = 1 := by
          by_contra hb_ne
          have hb2 : 2 ≤ b := by omega
          have h1 : 1 * y.2 ≤ a * y.2 := Nat.mul_le_mul_right y.2 ha1
          have h2 : 2 * x.2 ≤ b * x.2 := Nat.mul_le_mul_right x.2 hb2
          have hle : Q + 1 ≤ x.2 + y.2 := by omega
          have hx1 : 1 ≤ x.2 := hx_v.1
          omega
        have hsum : x.2 + y.2 = Q + 1 := by rw [ha_eq, hb_eq] at hQ1_eq; omega
        have hc_sum : x.1 + y.1 = c := by rw [ha_eq, hb_eq] at hc_eq; omega
        unfold fareyStep; rw [if_pos hsum]
        exact List.mem_cons_of_mem _ (by rw [hc_sum, hsum]; exact List.mem_cons_self)
      · have hlast_tail : (y :: rest).getLast? = some y₀ := by
          rwa [List.getLast?_cons_cons] at hl
        have hmem_tail := ihL (fun z hz => hval z (List.mem_cons_of_mem _ hz)) hrel.2 y y₀ rfl hlast_tail hgt hy0
        unfold fareyStep; split_ifs
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem_tail)
        · exact List.mem_cons_of_mem _ hmem_tail

lemma fareyList_inv (Q : ℕ) (hQ : 1 ≤ Q) : FareyInv Q (fareyList Q) := by
  induction Q, hQ using Nat.le_induction with
  | base =>
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro x hx; simp [fareyList] at hx; rcases hx with rfl | rfl <;> simp
    · simp [fareyList]
    · intro c r hr1 hr2 hcr hcop
      have : r = 1 := by omega
      subst this
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl <;> simp [fareyList]
  | succ Q hQ ih =>
    have hfl : fareyList (Q + 1) = fareyStep (Q + 1) (fareyList Q) := by
      cases Q with
      | zero => omega
      | succ k => rfl
    rw [hfl]
    have hne : fareyList Q ≠ [] := by intro h; have := ih.head_eq; simp [h] at this
    refine ⟨?_, ?_, fareyStep_valid ih.valid ih.adj, fareyStep_adj (fun x hx => (ih.valid x hx).1) ih.adj, ?_⟩
    · cases hL : fareyList Q with
      | nil => exact absurd hL hne
      | cons x xs =>
        have hx : x = (0, 1) := by have := ih.head_eq; rw [hL] at this; injection this
        rw [fareyStep_head, hx]
    · rw [fareyStep_last hne, ih.last_eq]
    · intro c r hr1 hrQ1 hcr hcop
      by_cases hrQ : r ≤ Q
      · exact mem_fareyStep_of_mem (ih.complete c r hr1 hrQ hcr hcop)
      · have hr_eq : r = Q + 1 := by omega
        subst hr_eq
        have hc_pos : 0 < c := by
          by_contra hc0; have hc_eq : c = 0 := by omega
          rw [hc_eq] at hcop
          have := (Nat.coprime_zero_left (Q + 1)).mp hcop; omega
        have hc_lt : c < Q + 1 := by
          by_contra hcge; have hc_eq : c = Q + 1 := by omega
          rw [hc_eq] at hcop
          have := (Nat.coprime_self (Q + 1)).mp hcop; omega
        exact fareyStep_complete_aux hcop (fareyList Q) ih.valid ih.adj (0, 1) (1, 1) ih.head_eq ih.last_eq
          (by simp [hc_pos]) (by simp [hc_lt])

/-- Product bound `∑_{r ≤ M, r odd} μ(r)^2 / φ(r)^2 < 3 / 2`. -/
lemma sum_odd_mu_sq_div_totient_sq_lt (M : ℕ) :
    ∑ r ∈ (Finset.Icc 1 M).filter (fun r => r % 2 = 1),
      ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) ≤ 3 / 2 := by
  -- Every odd squarefree r ≤ M is a subset product of odd primes ≤ M!
  -- So the sum ≤ ∏_{p ∈ oddPrimes ≤ M} (1 + 1/(p-1)^2) ≤ (5/4)*(17/16)*(37/36)*exp(1/12) < 3/2!
  let P := (Finset.Icc 3 (max M 7)).filter Nat.Prime
  have hprod_ge :
      ∑ r ∈ (Finset.Icc 1 M).filter (fun r => r % 2 = 1),
        ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) ≤
      ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
    rw [Finset.prod_one_add]
    -- Map each squarefree odd r ≤ M to r.primeFactors ⊆ P!
    let S := (Finset.Icc 1 M).filter (fun r => r % 2 = 1 ∧ Squarefree r)
    have hsum_S :
        ∑ r ∈ (Finset.Icc 1 M).filter (fun r => r % 2 = 1),
          ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) =
        ∑ r ∈ S, (1 : ℝ) / ((Nat.totient r : ℝ) ^ 2) := by
      rw [← Finset.sum_subset (s₁ := S) (fun r hr => by
        have h := Finset.mem_filter.mp hr; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩) (fun r hr hnr => ?_)]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.2
        have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
        rw [hμ]
      · have hnsq : ¬ Squarefree r := fun hsq => hnr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2, hsq⟩)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    rw [hsum_S]
    have hterm_eq : ∀ r ∈ S, (1 : ℝ) / ((Nat.totient r : ℝ) ^ 2) =
        ∏ p ∈ r.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
      intro r hr
      have hr_sq : Squarefree r := (Finset.mem_filter.mp hr).2.2
      have htot : (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
        have h1 := Nat.totient_eq_prod_factorization (Nat.pos_of_ne_zero hr_sq.ne_zero).ne'
        rw [h1, Finsupp.prod, Nat.support_factorization]
        push_cast
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpf := Nat.mem_primeFactors.mp hp
        have he1 : r.factorization p = 1 := by
          have hpos : 0 < r.factorization p := Nat.Prime.factorization_pos_of_dvd hpf.1 hpf.2.2 hpf.2.1
          have hle1 : r.factorization p ≤ 1 := by
            by_contra hgt
            have hd2 : p ^ 2 ∣ r := (Nat.Prime.pow_dvd_iff_le_factorization hpf.1 hpf.2.2).mpr (by omega)
            exact hpf.1.not_isUnit (hr_sq p (by simpa [sq] using hd2))
          omega
        simp [he1, Nat.cast_sub hpf.1.one_le]
      rw [htot, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => (one_div _).symm
    calc ∑ r ∈ S, (1 : ℝ) / ((Nat.totient r : ℝ) ^ 2)
        = ∑ r ∈ S, ∏ p ∈ r.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := Finset.sum_congr rfl hterm_eq
      _ = ∑ t ∈ S.image Nat.primeFactors, ∏ p ∈ t, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
          symm
          refine Finset.sum_image fun a ha b hb hab => ?_
          have ha_sq : Squarefree a := (Finset.mem_filter.mp ha).2.2
          have hb_sq : Squarefree b := (Finset.mem_filter.mp hb).2.2
          rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
      _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_powerset]
          intro p hp
          have hpf := Nat.mem_primeFactors.mp hp
          have hrf := Finset.mem_filter.mp hr
          have hr_le : r ≤ M := (Finset.mem_Icc.mp hrf.1).2
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrf.1).1
          have hp_le : p ≤ M := (Nat.le_of_dvd hr1 hpf.2.1).trans hr_le
          have hp_ne2 : p ≠ 2 := by intro h2; subst h2; have := hpf.2.1; omega
          have hp_ge3 : 3 ≤ p := by have := hpf.1.two_le; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge3, hp_le.trans (le_max_left _ _)⟩, hpf.1⟩
  -- Bound ∏_{p ∈ P} (1 + 1/(p-1)^2) ≤ (5/4)*(17/16)*(37/36)*exp(1/12) ≤ 3/2!
  let P0 : Finset ℕ := {3, 5, 7}
  let P1 : Finset ℕ := P.filter (fun p => 8 ≤ p)
  have hP0_sub : P0 ⊆ P := by
    intro p hp; simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by norm_num⟩ <;> omega
  have hP_eq : P = P0 ∪ P1 := by
    ext p; simp only [P, P0, P1, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h8 : 8 ≤ p
      · exact Or.inr ⟨⟨⟨h1, h2⟩, hp⟩, h8⟩
      · left; interval_cases p <;> norm_num at hp <;> tauto
    · rintro ((rfl | rfl | rfl) | ⟨⟨⟨h1, h2⟩, hp⟩, _⟩)
      · exact ⟨⟨by omega, by omega⟩, by norm_num⟩
      · exact ⟨⟨by omega, by omega⟩, by norm_num⟩
      · exact ⟨⟨by omega, by omega⟩, by norm_num⟩
      · exact ⟨⟨h1, h2⟩, hp⟩
  have hdisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro p hp0 hp1
    have h8 := (Finset.mem_filter.mp hp1).2
    simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hp0
    rcases hp0 with rfl | rfl | rfl <;> omega
  have hP0_val : ∏ p ∈ P0, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) = 3145 / 2304 := by
    dsimp [P0]; norm_num
  have hP1_bd : ∏ p ∈ P1, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤ Real.exp (1 / 12) := by
    calc ∏ p ∈ P1, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2))
        ≤ ∏ p ∈ P1, Real.exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) :=
          prod_le_prod_nonneg (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2))])
      _ = Real.exp (∑ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / 12) := by
          apply Real.exp_le_exp.mpr
          -- Map each odd prime p ≥ 8 to k = (p - 1) / 2 ≥ 4, so (p - 1)^2 = 4 k^2!
          let K := max M 7 + 1
          have hsum_k : ∑ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤
              (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / ((k : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            have hterm_k : ∀ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) =
                (1 / 4 : ℝ) * ((1 : ℝ) / ((((p - 1) / 2 : ℕ) : ℝ) ^ 2)) := by
              intro p hp
              have hp1 := Finset.mem_filter.mp hp
              have h8 := hp1.2
              have hodd : p % 2 = 1 := by have := (Finset.mem_filter.mp hp1.1).2.eq_two_or_odd; omega
              have h2k : 2 * ((p - 1) / 2) = p - 1 := by omega
              have hcast : ((p : ℝ) - 1) = 2 * (((p - 1) / 2 : ℕ) : ℝ) := by
                have h2R : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h2k
                rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at h2R; linarith
              rw [hcast]; ring
            calc ∑ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)
                = ∑ p ∈ P1, (1 / 4 : ℝ) * ((1 : ℝ) / ((((p - 1) / 2 : ℕ) : ℝ) ^ 2)) := Finset.sum_congr rfl hterm_k
              _ = ∑ k ∈ P1.image (fun p : ℕ => (p - 1) / 2), (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
                  symm
                  refine Finset.sum_image fun a ha b hb hab => ?_
                  have ha1 := Finset.mem_filter.mp ha
                  have hb1 := Finset.mem_filter.mp hb
                  have ha_odd : a % 2 = 1 := by have := (Finset.mem_filter.mp ha1.1).2.eq_two_or_odd; have := ha1.2; omega
                  have hb_odd : b % 2 = 1 := by have := (Finset.mem_filter.mp hb1.1).2.eq_two_or_odd; have := hb1.2; omega
                  omega
              _ ≤ ∑ k ∈ Finset.Icc 4 K, (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
                  have hp1 := Finset.mem_filter.mp hp
                  have hpP := Finset.mem_filter.mp hp1.1
                  have hle := (Finset.mem_Icc.mp hpP.1).2
                  have h8 := hp1.2
                  have hodd : p % 2 = 1 := by have := hpP.2.eq_two_or_odd; omega
                  exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [K]; omega⟩
          have htele : ∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / 3 := by
            have hpt : ∀ k ∈ Finset.Icc 4 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
              intro k hk
              have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
              have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
              rw [div_sub_div _ _ hk1pos.ne' hkpos.ne', div_le_div_iff₀ (sq_pos_of_pos hkpos) (mul_pos hk1pos hkpos)]
              nlinarith only [hk4]
            refine (Finset.sum_le_sum hpt).trans ?_
            have heq : ∀ n : ℕ, 4 ≤ n → ∑ k ∈ Finset.Icc 4 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / 3 - 1 / (n : ℝ) := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => norm_num
              | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
            rw [heq K (by dsimp [K]; omega)]; linarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]
          linarith
  have hexp12 : Real.exp (1 / 12 : ℝ) ≤ 109 / 100 := by
    have h1 := Real.exp_bound (x := 1 / 12) (n := 2) (by norm_num) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    have h2 : Real.exp (1 / 12 : ℝ) - (1 + 1 / 12 : ℝ) ≤ |Real.exp (1 / 12 : ℝ) - (1 + 1 / 12 : ℝ)| := le_abs_self _
    norm_num at h1; linarith
  calc _ ≤ ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := hprod_ge
    _ = (∏ p ∈ P0, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ P1, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2))) := by rw [hP_eq, Finset.prod_union hdisj]
    _ ≤ (3145 / 2304 : ℝ) * (109 / 100 : ℝ) := by
        rw [hP0_val]; exact mul_le_mul_of_nonneg_left (hP1_bd.trans hexp12) (by norm_num)
    _ ≤ 3 / 2 := by norm_num

/-- Ramanujan sum `c_r(n) = ∑_{(b, r)=1} e(b n / r)`. -/
def ramanujanSum (r : ℕ) (n : ℕ) : ℂ :=
  ∑ b ∈ (Finset.Icc 1 r).filter (fun b => Nat.Coprime b r), e (((b * n : ℕ) : ℝ) / (r : ℝ))

/-- Exact evaluation of the Ramanujan sum for squarefree `r` (or general `r`, via Mobius inversion!). -/
lemma ramanujanSum_eq_moebius_sum {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ramanujanSum r n = ∑ d ∈ r.divisors, if d ∣ n then ((d : ℝ) * (ArithmeticFunction.moebius (r / d) : ℝ) : ℂ) else 0 := by
  -- Standard Mobius inversion over d | r using ∑_{b=1}^{r/d} e(b n / (r/d)) = if (r/d) | n then r/d else 0!
  have hmob : ∀ b : ℕ, (if Nat.Coprime b r then (1 : ℂ) else 0) =
      ∑ g ∈ r.divisors, if g ∣ b then (ArithmeticFunction.moebius g : ℂ) else 0 := by
    intro b
    have h1 : (∑ g ∈ (Nat.gcd b r).divisors, (ArithmeticFunction.moebius g : ℤ)) =
        if Nat.gcd b r = 1 then 1 else 0 := by
      have := ArithmeticFunction.moebius_mul_coe_zeta
      have hconv := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd b r)
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero] at hconv
      rw [← hconv, Nat.sum_divisorsAntidiagonal (fun d e => if e = 0 then 0 else ArithmeticFunction.moebius d)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ Nat.gcd b r := (Nat.mem_divisors.mp hd).1
      have hpos : 0 < Nat.gcd b r := Nat.gcd_pos_of_pos_right b hr
      have hdiv_ne : Nat.gcd b r / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hpos)).ne'
      rw [if_neg hdiv_ne]
    have h1C : (∑ g ∈ (Nat.gcd b r).divisors, (ArithmeticFunction.moebius g : ℂ)) =
        if Nat.Coprime b r then 1 else 0 := by
      unfold Nat.Coprime; exact_mod_cast h1
    rw [← h1C]
    symm
    rw [← Finset.sum_subset (s₁ := (Nat.gcd b r).divisors)]
    · refine Finset.sum_congr rfl fun g hg => ?_
      have hgb : g ∣ b := (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hg).1).1
      rw [if_pos hgb]
    · intro g hg
      have h1 := Nat.mem_divisors.mp hg
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_gcd_iff.mp h1.1).2, by omega⟩
    · intro g hg hng
      have hnb : ¬ g ∣ b := fun hgb => hng (Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd hgb (Nat.mem_divisors.mp hg).1, (Nat.gcd_pos_of_pos_right b hr).ne'⟩)
      rw [if_neg hnb]
  unfold ramanujanSum
  rw [Finset.sum_filter]
  have hrew : ∀ b ∈ Finset.Icc 1 r,
      (if Nat.Coprime b r then e (((b * n : ℕ) : ℝ) / (r : ℝ)) else 0) =
      ∑ g ∈ r.divisors, (ArithmeticFunction.moebius g : ℂ) *
        (if g ∣ b then e (((b * n : ℕ) : ℝ) / (r : ℝ)) else 0) := by
    intro b _
    have hmul : (if Nat.Coprime b r then e (((b * n : ℕ) : ℝ) / (r : ℝ)) else 0) =
        (if Nat.Coprime b r then (1 : ℂ) else 0) * e (((b * n : ℕ) : ℝ) / (r : ℝ)) := by split_ifs <;> simp
    rw [hmul, hmob b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  -- Reindex g ↦ d = r / g (bijection on r.divisors!)
  refine Finset.sum_bij (fun g _ => r / g) (fun g hg => ?_) (fun a ha b hb hab => ?_)
    (fun d hd => ⟨r / d, ?_, ?_⟩) (fun g hg => ?_)
  · have hgd := (Nat.mem_divisors.mp hg).1
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hgd, by omega⟩
  · have ha1 := (Nat.mem_divisors.mp ha).1
    have hb1 := (Nat.mem_divisors.mp hb).1
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha1 hr
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb1 hr
    have hr1 : a * (r / a) = r := Nat.mul_div_cancel' ha1
    have hr2 : b * (r / b) = r := Nat.mul_div_cancel' hb1
    rw [hab] at hr1
    have hpos_div : 0 < r / b := Nat.div_pos (Nat.le_of_dvd hr hb1) hb_pos
    exact Nat.eq_of_mul_eq_mul_right hpos_div (hr1.trans hr2.symm)
  · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
  · exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)
  · have hgd : g ∣ r := (Nat.mem_divisors.mp hg).1
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgd hr
    set d := r / g
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hr hgd) hg_pos
    have hgd_eq : g * d = r := Nat.mul_div_cancel' hgd
    have hr_div_d : r / d = g := by rw [← hgd_eq, Nat.mul_div_cancel _ hd_pos]
    rw [hr_div_d, ← Finset.mul_sum]
    -- Compute ∑_{b ∈ Icc 1 r, g ∣ b} e(b n / r) = ∑_{j=1}^d e(j n / d) = if d ∣ n then d else 0
    have hsum_j :
        (∑ b ∈ Finset.Icc 1 r, if g ∣ b then e (((b * n : ℕ) : ℝ) / (r : ℝ)) else 0) =
        ∑ j ∈ Finset.Icc 1 d, e (((j * n : ℕ) : ℝ) / (d : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun b _ => b / g) (fun b hb => ?_) (fun a ha b hb hab => ?_)
        (fun j hj => ⟨g * j, ?_, Nat.mul_div_cancel_left j hg_pos⟩) (fun b hb => ?_)
      · have hbf := Finset.mem_filter.mp hb
        have hbI := Finset.mem_Icc.mp hbf.1
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hbI.1 hbf.2) hg_pos, ?_⟩
        exact Nat.div_le_of_le_mul (by rw [hgd_eq]; exact hbI.2)
      · have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', hab]
      · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjd⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos hj1, by rw [← hgd_eq]; exact Nat.mul_le_mul_left g hjd⟩, dvd_mul_right g j⟩
      · have hgb := (Finset.mem_filter.mp hb).2
        congr 1
        have hbg : (g : ℝ) * ((b / g : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hgb
        have hrR : (r : ℝ) = (g : ℝ) * (d : ℝ) := by exact_mod_cast hgd_eq.symm
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        push_cast; rw [hrR, ← hbg]; field_simp [hgR, hdR]
    have horth : (∑ j ∈ Finset.Icc 1 d, e (((j * n : ℕ) : ℝ) / (d : ℝ))) =
        if d ∣ n then (d : ℂ) else 0 := by
      by_cases hdn : d ∣ n
      · rw [if_pos hdn]
        obtain ⟨k, rfl⟩ := hdn
        have h1 : ∀ j ∈ Finset.Icc 1 d, e (((j * (d * k) : ℕ) : ℝ) / (d : ℝ)) = 1 := by
          intro j _
          have : (((j * (d * k) : ℕ) : ℝ) / (d : ℝ)) = ((j * k : ℤ) : ℝ) := by
            have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            push_cast; field_simp [hdR]
          rw [this, e_int]
        rw [Finset.sum_congr rfl h1]; simp
      · rw [if_neg hdn]
        set ζ : ℂ := e ((n : ℝ) / (d : ℝ))
        have hζ_ne : ζ ≠ 1 := by
          intro h1
          have hnorm := norm_one_sub_e ((n : ℝ) / (d : ℝ))
          rw [show e ((n : ℝ) / (d : ℝ)) = ζ from rfl, h1, sub_self, norm_zero] at hnorm
          have hsin0 : Real.sin (Real.pi * ((n : ℝ) / (d : ℝ))) = 0 := abs_eq_zero.mp (by linarith)
          rw [Real.sin_eq_zero_iff] at hsin0
          obtain ⟨k, hk⟩ := hsin0
          have hk' : (k : ℝ) * (d : ℝ) = (n : ℝ) := by
            have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have : (k : ℝ) = (n : ℝ) / (d : ℝ) := mul_right_cancel₀ hpi (by linarith)
            field_simp [hdR] at this; linarith
          have hk_nn : 0 ≤ k := by
            have : (0 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by rw [hk']; exact Nat.cast_nonneg n
            have : (0 : ℝ) ≤ (k : ℝ) := nonneg_of_mul_nonneg_left this (by exact_mod_cast hd_pos)
            exact_mod_cast this
          refine hdn ⟨k.toNat, ?_⟩
          have hkZ : (k.toNat : ℝ) * (d : ℝ) = (n : ℝ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hk_nn]; exact hk'
          have : k.toNat * d = n := by exact_mod_cast hkZ
          rw [mul_comm]; exact this.symm
        have hgeom : (1 - ζ) * ∑ j ∈ Finset.Icc 1 d, e (((j * n : ℕ) : ℝ) / (d : ℝ)) = 0 := by
          have hpow : ∀ j : ℕ, e (((j * n : ℕ) : ℝ) / (d : ℝ)) = ζ ^ j := by
            intro j
            induction j with
            | zero => simp [e_zero]
            | succ m ih =>
              rw [pow_succ, ← ih]
              dsimp [ζ]; rw [← e_add]; congr 1; push_cast; ring
          simp_rw [hpow]
          have hsh : ζ * ∑ j ∈ Finset.Icc 1 d, ζ ^ j = ∑ j ∈ Finset.Icc 2 (d + 1), ζ ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => j + 1) (fun j hj => ?_) (fun a _ b _ h => by omega)
              (fun m hm => ⟨m - 1, ?_, by have := (Finset.mem_Icc.mp hm).1; omega⟩) (fun j _ => by rw [pow_succ, mul_comm])
            · rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hζd : ζ ^ d = 1 := by
            rw [← hpow d]; have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            have : (((d * n : ℕ) : ℝ) / (d : ℝ)) = ((n : ℤ) : ℝ) := by push_cast; field_simp [hdR]
            rw [this, e_int]
          have h1 : (∑ j ∈ Finset.Icc 1 d, ζ ^ j) - (∑ j ∈ Finset.Icc 2 (d + 1), ζ ^ j) = ζ - ζ ^ (d + 1) := by
            have hs1 : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs1, Finset.sum_insert (by simp), Finset.sum_Icc_succ_top (by omega)]; ring
          calc (1 - ζ) * ∑ j ∈ Finset.Icc 1 d, ζ ^ j
              = (∑ j ∈ Finset.Icc 1 d, ζ ^ j) - ζ * (∑ j ∈ Finset.Icc 1 d, ζ ^ j) := by ring
            _ = (∑ j ∈ Finset.Icc 1 d, ζ ^ j) - (∑ j ∈ Finset.Icc 2 (d + 1), ζ ^ j) := by rw [hsh]
            _ = ζ - ζ ^ (d + 1) := h1
            _ = ζ - ζ ^ d * ζ := by rw [pow_succ]
            _ = 0 := by rw [hζd, one_mul, sub_self]
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne.symm)
    rw [hsum_j, horth]
    split_ifs <;> push_cast <;> ring

/-- For squarefree `r ≥ 1`, `c_r(n) = μ(r / gcd(r, n)) * φ(gcd(r, n))`. -/
lemma ramanujanSum_squarefree {r : ℕ} (hr : Squarefree r) (n : ℕ) :
    ramanujanSum r n =
      ((ArithmeticFunction.moebius (r / Nat.gcd r n) : ℝ) * (Nat.totient (Nat.gcd r n) : ℝ) : ℂ) := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr.ne_zero
  rw [ramanujanSum_eq_moebius_sum hr1 n]
  set g := Nat.gcd r n
  have hgr : g ∣ r := Nat.gcd_dvd_left r n
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left n hr1
  have hgsq : Squarefree g := hr.squarefree_of_dvd hgr
  have hcop : Nat.Coprime (r / g) g := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ r / g := hpd.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ g := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp_sq : p * p ∣ r := by
      rw [← Nat.mul_div_cancel' hgr]; exact mul_dvd_mul hp2 hp1
    exact hp.not_isUnit (hr p hp_sq)
  -- Only d ∣ g survive!
  rw [← Finset.sum_subset (s₁ := g.divisors) (fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hgr, by omega⟩) (fun d hd hnd => ?_)]
  · have hterm : ∀ d ∈ g.divisors,
        (if d ∣ n then ((d : ℝ) * (ArithmeticFunction.moebius (r / d) : ℝ) : ℂ) else 0) =
        (ArithmeticFunction.moebius (r / g) : ℂ) * ((d : ℝ) * (ArithmeticFunction.moebius (g / d) : ℝ) : ℂ) := by
      intro d hd
      have hdg : d ∣ g := (Nat.mem_divisors.mp hd).1
      rw [if_pos (hdg.trans (Nat.gcd_dvd_right r n))]
      have hdiv_eq : r / d = (r / g) * (g / d) := by
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg hg1
        have h1 : d * ((r / g) * (g / d)) = r := by
          calc d * ((r / g) * (g / d)) = (r / g) * (d * (g / d)) := by ring
            _ = (r / g) * g := by rw [Nat.mul_div_cancel' hdg]
            _ = r := by rw [mul_comm, Nat.mul_div_cancel' hgr]
        exact Nat.eq_of_mul_eq_mul_left hd_pos ((Nat.mul_div_cancel' (hdg.trans hgr)).trans h1.symm)
      have hcop_gd : Nat.Coprime (r / g) (g / d) :=
        hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdg)
      rw [hdiv_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_gd]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hphi : (∑ d ∈ g.divisors, (d : ℤ) * ArithmeticFunction.moebius (g / d)) = (Nat.totient g : ℤ) := by
      have hmob_div : ∀ n : ℕ, 1 ≤ n →
          (∑ m ∈ n.divisors, (ArithmeticFunction.moebius m : ℤ)) = if n = 1 then 1 else 0 := by
        intro n hn
        have hconv := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
          ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero] at hconv
        rw [← hconv, Nat.sum_divisorsAntidiagonal (fun d e => if e = 0 then 0 else ArithmeticFunction.moebius d)]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hdiv_ne : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hn)).ne'
        rw [if_neg hdiv_ne]
      calc ∑ d ∈ g.divisors, (d : ℤ) * ArithmeticFunction.moebius (g / d)
          = ∑ d ∈ g.divisors, (∑ k ∈ d.divisors, (Nat.totient k : ℤ)) * ArithmeticFunction.moebius (g / d) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            have : (d : ℤ) = ∑ k ∈ d.divisors, (Nat.totient k : ℤ) := by exact_mod_cast (Nat.sum_totient d).symm
            rw [this]
        _ = ∑ d ∈ g.divisors, ∑ k ∈ g.divisors,
              if k ∣ d then (Nat.totient k : ℤ) * ArithmeticFunction.moebius (g / d) else 0 := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr (by
              ext k; simp only [Finset.mem_filter, Nat.mem_divisors]
              have hdg := (Nat.mem_divisors.mp hd).1
              have hd_ne : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdg hg1).ne'
              constructor
              · rintro ⟨hkd, _⟩; exact ⟨⟨hkd.trans hdg, by omega⟩, hkd⟩
              · rintro ⟨_, hkd⟩; exact ⟨hkd, hd_ne⟩) fun _ _ => rfl
        _ = ∑ k ∈ g.divisors, (Nat.totient k : ℤ) *
              ∑ d ∈ g.divisors.filter (fun d => k ∣ d), ArithmeticFunction.moebius (g / d) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
        _ = ∑ k ∈ g.divisors, (Nat.totient k : ℤ) * ∑ m ∈ (g / k).divisors, ArithmeticFunction.moebius m := by
            refine Finset.sum_congr rfl fun k hk => ?_
            congr 1
            have hkg : k ∣ g := (Nat.mem_divisors.mp hk).1
            have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkg hg1
            have hgk_pos : 0 < g / k := Nat.div_pos (Nat.le_of_dvd hg1 hkg) hk_pos
            refine Finset.sum_bij (fun d _ => g / d) (fun d hd => ?_) (fun a ha b hb hab => ?_)
              (fun m hm => ⟨g / m, ?_, ?_⟩) (fun _ _ => rfl)
            · have hdf := Finset.mem_filter.mp hd
              have hdg := (Nat.mem_divisors.mp hdf.1).1
              have hkd := hdf.2
              have hdiv_dvd : g / d ∣ g / k := by
                obtain ⟨t, rfl⟩ := hkd
                obtain ⟨s, hs⟩ := hdg
                have ht_pos : 0 < t := by
                  rcases Nat.eq_zero_or_pos t with rfl | hp
                  · simp at hs; omega
                  · exact hp
                have hg_eq : g = k * (t * s) := by rw [hs]; ring
                have hgd : g / (k * t) = s := by rw [hs, Nat.mul_div_cancel_left s (Nat.mul_pos hk_pos ht_pos)]
                have hgk : g / k = t * s := by rw [hg_eq, Nat.mul_div_cancel_left (t * s) hk_pos]
                rw [hgd, hgk]; exact dvd_mul_left s t
              exact Nat.mem_divisors.mpr ⟨hdiv_dvd, hgk_pos.ne'⟩
            · have hda := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
              have hdb := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
              have hga_pos : 0 < g / a := Nat.div_pos (Nat.le_of_dvd hg1 hda) (Nat.pos_of_dvd_of_pos hda hg1)
              have hmul : a * (g / a) = b * (g / a) := by
                rw [Nat.mul_div_cancel' hda, hab, Nat.mul_div_cancel' hdb]
              exact Nat.eq_of_mul_eq_mul_right hga_pos hmul
            · have hmgk : m ∣ g / k := (Nat.mem_divisors.mp hm).1
              have hmg : m ∣ g := hmgk.trans (Nat.div_dvd_of_dvd hkg)
              have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmg hg1
              have hkgm : k ∣ g / m := by
                obtain ⟨t, ht⟩ := hmgk
                have hg_eq : g = m * (k * t) := by
                  calc g = k * (g / k) := (Nat.mul_div_cancel' hkg).symm
                    _ = k * (m * t) := by rw [ht]
                    _ = m * (k * t) := by ring
                rw [hg_eq, Nat.mul_div_cancel_left (k * t) hm_pos]
                exact dvd_mul_right k t
              exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmg, by omega⟩, hkgm⟩
            · have hmg : m ∣ g := (Nat.mem_divisors.mp hm).1.trans (Nat.div_dvd_of_dvd hkg)
              exact Nat.div_div_self hmg (by omega)
        _ = ∑ k ∈ g.divisors, (Nat.totient k : ℤ) * (if g / k = 1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkg : k ∣ g := (Nat.mem_divisors.mp hk).1
            have hgk1 : 1 ≤ g / k := Nat.div_pos (Nat.le_of_dvd hg1 hkg) (Nat.pos_of_dvd_of_pos hkg hg1)
            rw [hmob_div (g / k) hgk1]
        _ = (Nat.totient g : ℤ) := by
            have hmem : g ∈ g.divisors := Nat.mem_divisors.mpr ⟨dvd_refl g, by omega⟩
            rw [Finset.sum_eq_single g]
            · rw [Nat.div_self hg1, if_pos rfl, mul_one]
            · intro k hk hne
              have hkg : k ∣ g := (Nat.mem_divisors.mp hk).1
              have hgk_ne : g / k ≠ 1 := by
                intro h1
                have := Nat.mul_div_cancel' hkg
                rw [h1, mul_one] at this; exact hne this
              rw [if_neg hgk_ne, mul_zero]
            · intro h; exact absurd hmem h
    have hphiC : (∑ d ∈ g.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (g / d) : ℝ) : ℂ)) = (Nat.totient g : ℂ) := by
      have : (∑ d ∈ g.divisors, ((d : ℤ) * ArithmeticFunction.moebius (g / d) : ℂ)) = (Nat.totient g : ℂ) := by
        exact_mod_cast hphi
      simpa using this
    rw [hphiC]; push_cast; ring
  · have hndn : ¬ d ∣ n := fun hdn => hnd (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 hdn, by omega⟩)
    rw [if_neg hndn]

/-- Singular-series lower bound for arbitrary even modulus `q ≥ 2`, even target `n ≥ 2`, and `Q ≥ 1`:
`∑_{r ≤ Q, (r, q) = 1} μ(r)^2 c_r(n) / φ(r)^2 ≥ 1/2` and `∑_{u ∣ q} μ(u)^2 c_u(n) / φ(u)^2 ≥ 1`. -/
lemma coprime_singular_series_ge_half {q n Q : ℕ} (hq : Even q) (hn : Even n) (hQ : 1 ≤ Q) :
    (1 / 2 : ℝ) ≤
      (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n).re := by
  have h1_mem : 1 ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, Nat.coprime_one_left q⟩
  -- For r coprime to even q, r is odd! Group by d = gcd(r, n) and r' = r / d (both odd, coprime)!
  have hsum_real :
      (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n).re =
      ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q ∧ Squarefree r),
        (ArithmeticFunction.moebius (r / Nat.gcd r n) : ℝ) * (Nat.totient (Nat.gcd r n) : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
    rw [Complex.re_sum]
    rw [← Finset.sum_subset (s₁ := (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q ∧ Squarefree r))
      (fun r hr => by have h := Finset.mem_filter.mp hr; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩)
      (fun r hr hnr => ?_)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.2
      rw [ramanujanSum_squarefree hsq n]
      have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
      rw [hμ]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
    · have hnsq : ¬ Squarefree r := fun hsq => hnr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2, hsq⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  rw [hsum_real]
  -- Group by d = gcd(r, n) (odd squarefree divisor of n, ≤ Q, coprime to q) and r' = r / d (odd squarefree ≤ Q/d, coprime to q and n)!
  let S := (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q ∧ Squarefree r)
  let Dset := (Finset.Icc 1 Q).filter (fun d => d ∣ n ∧ Nat.Coprime d q ∧ Squarefree d)
  have h1D : 1 ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, one_dvd n, Nat.coprime_one_left q, squarefree_one⟩
  have hfiber :
      ∑ r ∈ S, (ArithmeticFunction.moebius (r / Nat.gcd r n) : ℝ) * (Nat.totient (Nat.gcd r n) : ℝ) / (Nat.totient r : ℝ) ^ 2 =
      ∑ d ∈ Dset, ∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
        (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => Nat.gcd r n)]
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    · intro r hr
      have hrf := Finset.mem_filter.mp hr
      have hrI := Finset.mem_Icc.mp hrf.1
      have hgd : Nat.gcd r n ∣ r := Nat.gcd_dvd_left r n
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left n hrI.1, (Nat.le_of_dvd hrI.1 hgd).trans hrI.2⟩,
        Nat.gcd_dvd_right r n, hrf.2.1.coprime_dvd_left hgd, hrf.2.2.squarefree_of_dvd hgd⟩
  rw [hfiber]
  -- For EVERY d ∈ Dset, the inner sum is ≥ (1 / 2) / φ(d) (and at d = 1 it is ≥ 1 / 2)!
  have hinner_ge : ∀ d ∈ Dset,
      (1 / 2 : ℝ) / (Nat.totient d : ℝ) ≤
        ∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
          (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
    intro d hd
    have hdf := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdf.1).1
    have hd_tot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hd_mem : d ∈ S.filter (fun r => Nat.gcd r n = d) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdf.1, hdf.2.2.1, hdf.2.2.2⟩, Nat.gcd_eq_left hdf.2.1⟩
    let S_rest := (S.filter (fun r => Nat.gcd r n = d)).erase d
    have hsplit :
        (∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
          (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2) =
        1 / (Nat.totient d : ℝ) +
        ∑ r ∈ S_rest, (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ hd_mem, Nat.div_self hd1, ArithmeticFunction.moebius_apply_one]
      simp only [Int.cast_one, one_mul]; congr 1; field_simp [hd_tot_pos.ne']
    rw [hsplit]
    -- Bound |∑_{r ∈ S_rest} ...| ≤ (1 / φ(d)) * ∑_{r' ≥ 3 odd} μ(r')^2 / φ(r')^2 ≤ (1/2) / φ(d)!
    have hrest_bd :
        |∑ r ∈ S_rest, (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2| ≤
        (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by
      have hterm_eq : ∀ r ∈ S_rest,
          |(ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2| =
          (1 / (Nat.totient d : ℝ)) * (((ArithmeticFunction.moebius (r / d) : ℝ) ^ 2) / (Nat.totient (r / d) : ℝ) ^ 2) := by
        intro r hr
        have hrf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)
        have hrS := Finset.mem_filter.mp hrf.1
        have hdr : d ∣ r := hrf.2 ▸ Nat.gcd_dvd_left r n
        have hsq_r : Squarefree r := hrS.2.2
        have hcop_dr : Nat.Coprime d (r / d) := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne; obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hp_sq : p * p ∣ r := by
            rw [← Nat.mul_div_cancel' hdr]; exact mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))
          exact hp.not_isUnit (hsq_r p hp_sq)
        have htot_mul : (Nat.totient r : ℝ) = (Nat.totient d : ℝ) * (Nat.totient (r / d) : ℝ) := by
          have : Nat.totient r = Nat.totient d * Nat.totient (r / d) := by
            rw [← Nat.totient_mul hcop_dr, Nat.mul_div_cancel' hdr]
          exact_mod_cast this
        have hsq_div : Squarefree (r / d) := hsq_r.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr)
        have hμ_abs : |(ArithmeticFunction.moebius (r / d) : ℝ)| = (ArithmeticFunction.moebius (r / d) : ℝ) ^ 2 := moebius_abs_eq_sq_of_squarefree hsq_div
        rw [abs_div, abs_mul, abs_of_pos hd_tot_pos, abs_of_nonneg (sq_nonneg ((Nat.totient r : ℝ))), hμ_abs, htot_mul, mul_pow]
        field_simp [hd_tot_pos.ne']
      calc |∑ r ∈ S_rest, (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2|
          ≤ ∑ r ∈ S_rest, |(ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = (1 / (Nat.totient d : ℝ)) * ∑ r ∈ S_rest,
              ((ArithmeticFunction.moebius (r / d) : ℝ) ^ 2) / (Nat.totient (r / d) : ℝ) ^ 2 := by
            rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
        _ ≤ (1 / (Nat.totient d : ℝ)) * (1 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            -- Inject r ↦ r / d into odd integers in [2, Q] (so adding r'=1 gives ≤ 3/2!)
            let T_odd := ((Finset.Icc 1 Q).filter (fun m => m % 2 = 1)).erase 1
            have hinj : ∑ r ∈ S_rest, ((ArithmeticFunction.moebius (r / d) : ℝ) ^ 2) / (Nat.totient (r / d) : ℝ) ^ 2 ≤
                ∑ m ∈ T_odd, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
              calc ∑ r ∈ S_rest, ((ArithmeticFunction.moebius (r / d) : ℝ) ^ 2) / (Nat.totient (r / d) : ℝ) ^ 2
                  = ∑ m ∈ S_rest.image (fun r => r / d), ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                    symm; refine Finset.sum_image fun a ha b hb hab => ?_
                    have ha_d : d ∣ a := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2 ▸ Nat.gcd_dvd_left a n
                    have hb_d : d ∣ b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2 ▸ Nat.gcd_dvd_left b n
                    rw [← Nat.mul_div_cancel' ha_d, ← Nat.mul_div_cancel' hb_d, hab]
                _ ≤ ∑ m ∈ T_odd, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
                    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
                    have hne_d : r ≠ d := Finset.ne_of_mem_erase hr
                    have hrf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)
                    have hrS := Finset.mem_filter.mp hrf.1
                    have hrI := Finset.mem_Icc.mp hrS.1
                    have hdr : d ∣ r := hrf.2 ▸ Nat.gcd_dvd_left r n
                    have hdiv_ge2 : 2 ≤ r / d := by
                      have hpos := Nat.div_pos (Nat.le_of_dvd hrI.1 hdr) hd1
                      by_contra hlt
                      have h1 : r / d = 1 := by omega
                      exact hne_d (by have := Nat.mul_div_cancel' hdr; rw [h1, mul_one] at this; exact this.symm)
                    have hdiv_odd : (r / d) % 2 = 1 := by
                      obtain ⟨q2, rfl⟩ := hq
                      have hcop2 : Nat.Coprime (r / d) (q2 + q2) := hrS.2.1.coprime_dvd_left (Nat.div_dvd_of_dvd hdr)
                      have h2 : ¬ 2 ∣ (r / d) := fun h2d => by
                        have h2q : 2 ∣ q2 + q2 := ⟨q2, by ring⟩
                        have := Nat.dvd_gcd h2d h2q
                        rw [hcop2.gcd_eq_one] at this; omega
                      omega
                    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.div_le_self r d).trans hrI.2⟩, hdiv_odd⟩⟩
            have h1_in : 1 ∈ (Finset.Icc 1 Q).filter (fun m => m % 2 = 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, by norm_num⟩
            have htot_32 := sum_odd_mu_sq_div_totient_sq_lt Q
            rw [← Finset.add_sum_erase _ _ h1_in] at htot_32
            simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow, Nat.totient_one,
              Nat.cast_one, div_one] at htot_32
            linarith
        _ = (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by ring
    have h1 := (abs_le.mp hrest_bd).1
    linarith only [h1, show (1 : ℝ) / (Nat.totient d : ℝ) - (1 / 2 : ℝ) / (Nat.totient d : ℝ) = (1 / 2 : ℝ) / (Nat.totient d : ℝ) by ring]
  have hnn : ∀ d ∈ Dset, 0 ≤ ∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
      (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 := fun d hd => by
    have : 0 ≤ (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by positivity
    linarith [hinner_ge d hd]
  calc (1 / 2 : ℝ)
      = (1 / 2 : ℝ) / (Nat.totient 1 : ℝ) := by simp
    _ ≤ ∑ r ∈ S.filter (fun r => Nat.gcd r n = 1),
          (ArithmeticFunction.moebius (r / 1) : ℝ) * (Nat.totient 1 : ℝ) / (Nat.totient r : ℝ) ^ 2 := hinner_ge 1 h1D
    _ ≤ ∑ d ∈ Dset, ∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
          (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 :=
        Finset.single_le_sum hnn h1D

/-- Local singular series factor `S_q(n) = ∑_{u ∣ q} μ(u)^2 c_u(n) / φ(u)^2`. -/
def localSingSeries (q n : ℕ) : ℝ :=
  (∑ u ∈ q.divisors, (((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n).re

/-- `localSingSeries q n ≥ 1` for arbitrary even `q ≥ 2` and even `n ≥ 2`! -/
lemma localSingSeries_ge_one {q n : ℕ} (hq2 : 2 ≤ q) (hq : Even q) (hn : Even n) :
    1 ≤ localSingSeries q n := by
  -- Express as ∑_{u ∣ q, squarefree} ... and split into u odd (d=1) and u = 2 * u' (d=2)!
  -- Even cleaner: write localSingSeries q n as 2 * (odd divisors u' ∣ q) since 2 ∣ q and 2 ∣ n!
  unfold localSingSeries
  have hsum_real :
      (∑ u ∈ q.divisors, (((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n).re =
      ∑ u ∈ q.divisors.filter Squarefree,
        (ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) * (Nat.totient (Nat.gcd u n) : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    rw [Complex.re_sum]
    rw [← Finset.sum_subset (s₁ := q.divisors.filter Squarefree) (Finset.filter_subset _ _) (fun u hu hnu => ?_)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hsq : Squarefree u := (Finset.mem_filter.mp hu).2
      rw [ramanujanSum_squarefree hsq n]
      have hμ : (ArithmeticFunction.moebius u : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
      rw [hμ]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
    · have hnsq : ¬ Squarefree u := fun hsq => hnu (Finset.mem_filter.mpr ⟨hu, hsq⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  rw [hsum_real]
  -- Split q.divisors.filter Squarefree into odd u and even u = 2 * u' (both give the SAME sum!)
  let U_odd := (q.divisors.filter Squarefree).filter (fun u => u % 2 = 1)
  let U_even := (q.divisors.filter Squarefree).filter (fun u => u % 2 = 0)
  have hdisj : Disjoint U_odd U_even := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : q.divisors.filter Squarefree = U_odd ∪ U_even := by
    ext u; simp only [U_odd, U_even, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu; rcases Nat.mod_two_eq_zero_or_one u with h | h
      · exact Or.inr ⟨hu, h⟩
      · exact Or.inl ⟨hu, h⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have heven_eq :
      ∑ u ∈ U_even, (ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) * (Nat.totient (Nat.gcd u n) : ℝ) / (Nat.totient u : ℝ) ^ 2 =
      ∑ u ∈ U_odd, (ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) * (Nat.totient (Nat.gcd u n) : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun u _ => u / 2) (fun u hu => ?_) (fun a ha b hb hab => ?_)
      (fun v hv => ⟨2 * v, ?_, Nat.mul_div_cancel_left v (by norm_num)⟩) (fun u hu => ?_)
    · have huf := Finset.mem_filter.mp hu
      have huq := Finset.mem_filter.mp huf.1
      have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero huf.2
      have hdiv_odd : (u / 2) % 2 = 1 := by
        by_contra hne
        have h2d : 2 ∣ u / 2 := Nat.dvd_of_mod_eq_zero (by omega)
        have h4 : 2 * 2 ∣ u := by rw [← Nat.mul_div_cancel' h2u]; exact mul_dvd_mul_left 2 h2d
        exact Nat.prime_two.not_isUnit (huq.2 2 h4)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.div_dvd_of_dvd h2u).trans (Nat.mem_divisors.mp huq.1).1, by omega⟩,
        huq.2.squarefree_of_dvd (Nat.div_dvd_of_dvd h2u)⟩, hdiv_odd⟩
    · have ha2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp ha).2
      have hb2 : 2 ∣ b := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hb).2
      rw [← Nat.mul_div_cancel' ha2, ← Nat.mul_div_cancel' hb2, hab]
    · have hvf := Finset.mem_filter.mp hv
      have hvq := Finset.mem_filter.mp hvf.1
      have h2q : 2 ∣ q := even_iff_two_dvd.mp hq
      have hcop2v : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by omega)
      have h2v_dvd : 2 * v ∣ q := hcop2v.mul_dvd_of_dvd_of_dvd h2q (Nat.mem_divisors.mp hvq.1).1
      have hsq_2v : Squarefree (2 * v) := (Nat.squarefree_mul hcop2v).mpr ⟨Nat.prime_two.squarefree, hvq.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2v_dvd, by omega⟩, hsq_2v⟩, by omega⟩
    · have huf := Finset.mem_filter.mp hu
      have huq := Finset.mem_filter.mp huf.1
      have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero huf.2
      have h2n : 2 ∣ n := even_iff_two_dvd.mp hn
      have hcop2 : Nat.Coprime 2 (u / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d =>
        Nat.prime_two.not_isUnit (huq.2 2 (by rw [← Nat.mul_div_cancel' h2u]; exact mul_dvd_mul_left 2 h2d))
      have htot2 : Nat.totient 2 = 1 := by decide
      have htot_u : Nat.totient u = Nat.totient (u / 2) := by
        conv_lhs => rw [← Nat.mul_div_cancel' h2u]
        rw [Nat.totient_mul hcop2, htot2, one_mul]
      have hgcd_u : Nat.gcd u n = 2 * Nat.gcd (u / 2) n := by
        obtain ⟨n', rfl⟩ := h2n
        conv_lhs => rw [← Nat.mul_div_cancel' h2u]
        rw [Nat.gcd_mul_left]
        congr 1
        refine Nat.dvd_antisymm
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2))
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            ((hcop2.coprime_dvd_right (Nat.gcd_dvd_left (u / 2) (2 * n'))).symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)))
      have hdiv_eq : u / Nat.gcd u n = (u / 2) / Nat.gcd (u / 2) n := by
        rw [hgcd_u, ← Nat.div_div_eq_div_mul]
      have hcop_2g : Nat.Coprime 2 (Nat.gcd (u / 2) n) :=
        hcop2.coprime_dvd_right (Nat.gcd_dvd_left _ _)
      have htot_g : Nat.totient (Nat.gcd u n) = Nat.totient (Nat.gcd (u / 2) n) := by
        rw [hgcd_u, Nat.totient_mul hcop_2g, htot2, one_mul]
      rw [hdiv_eq, htot_g, htot_u]
  rw [hunion, Finset.sum_union hdisj, heven_eq, ← two_mul]
  -- Now prove ∑_{u ∈ U_odd} ... ≥ 1/2 using the exact same fiberwise argument as coprime_singular_series_ge_half!
  let Dset := U_odd.filter (fun d => d ∣ n)
  have h1D : 1 ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩, squarefree_one⟩, by norm_num⟩, one_dvd n⟩
  have hfiber :
      ∑ u ∈ U_odd, (ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) * (Nat.totient (Nat.gcd u n) : ℝ) / (Nat.totient u : ℝ) ^ 2 =
      ∑ d ∈ Dset, ∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
        (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => Nat.gcd u n)]
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    · intro u hu
      have huf := Finset.mem_filter.mp hu
      have huq := Finset.mem_filter.mp huf.1
      have hgd : Nat.gcd u n ∣ u := Nat.gcd_dvd_left u n
      have hg_odd : (Nat.gcd u n) % 2 = 1 := by
        by_contra hne; have h2g : 2 ∣ Nat.gcd u n := Nat.dvd_of_mod_eq_zero (by omega)
        have h2u : 2 ∣ u := h2g.trans hgd; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hgd.trans (Nat.mem_divisors.mp huq.1).1, by omega⟩,
         huq.2.squarefree_of_dvd hgd⟩, hg_odd⟩, Nat.gcd_dvd_right u n⟩
  rw [hfiber]
  have hinner_ge : ∀ d ∈ Dset,
      (1 / 2 : ℝ) / (Nat.totient d : ℝ) ≤
        ∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
          (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    intro d hd
    have hdf := Finset.mem_filter.mp hd
    have hdU := Finset.mem_filter.mp hdf.1
    have hdq := Finset.mem_filter.mp hdU.1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdq.1).1 (by omega)
    have hd_tot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hd_mem : d ∈ U_odd.filter (fun u => Nat.gcd u n = d) :=
      Finset.mem_filter.mpr ⟨hdf.1, Nat.gcd_eq_left hdf.2⟩
    let S_rest := (U_odd.filter (fun u => Nat.gcd u n = d)).erase d
    have hsplit :
        (∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
          (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2) =
        1 / (Nat.totient d : ℝ) +
        ∑ u ∈ S_rest, (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ hd_mem, Nat.div_self hd1, ArithmeticFunction.moebius_apply_one]
      simp only [Int.cast_one, one_mul]; congr 1; field_simp [hd_tot_pos.ne']
    rw [hsplit]
    have hrest_bd :
        |∑ u ∈ S_rest, (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2| ≤
        (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by
      have hterm_eq : ∀ u ∈ S_rest,
          |(ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2| =
          (1 / (Nat.totient d : ℝ)) * (((ArithmeticFunction.moebius (u / d) : ℝ) ^ 2) / (Nat.totient (u / d) : ℝ) ^ 2) := by
        intro u hu
        have huf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)
        have huU := Finset.mem_filter.mp huf.1
        have huq := Finset.mem_filter.mp huU.1
        have hdu : d ∣ u := huf.2 ▸ Nat.gcd_dvd_left u n
        have hcop_du : Nat.Coprime d (u / d) := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne; obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hp_sq : p * p ∣ u := by
            rw [← Nat.mul_div_cancel' hdu]; exact mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))
          exact hp.not_isUnit (huq.2 p hp_sq)
        have htot_mul : (Nat.totient u : ℝ) = (Nat.totient d : ℝ) * (Nat.totient (u / d) : ℝ) := by
          have : Nat.totient u = Nat.totient d * Nat.totient (u / d) := by
            rw [← Nat.totient_mul hcop_du, Nat.mul_div_cancel' hdu]
          exact_mod_cast this
        have hsq_div : Squarefree (u / d) := huq.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hdu)
        have hμ_abs : |(ArithmeticFunction.moebius (u / d) : ℝ)| = (ArithmeticFunction.moebius (u / d) : ℝ) ^ 2 := moebius_abs_eq_sq_of_squarefree hsq_div
        rw [abs_div, abs_mul, abs_of_pos hd_tot_pos, abs_of_nonneg (sq_nonneg ((Nat.totient u : ℝ))), hμ_abs, htot_mul, mul_pow]
        field_simp [hd_tot_pos.ne']
      calc |∑ u ∈ S_rest, (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2|
          ≤ ∑ u ∈ S_rest, |(ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = (1 / (Nat.totient d : ℝ)) * ∑ u ∈ S_rest,
              ((ArithmeticFunction.moebius (u / d) : ℝ) ^ 2) / (Nat.totient (u / d) : ℝ) ^ 2 := by
            rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
        _ ≤ (1 / (Nat.totient d : ℝ)) * (1 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            let T_odd := ((Finset.Icc 1 q).filter (fun m => m % 2 = 1)).erase 1
            have hinj : ∑ u ∈ S_rest, ((ArithmeticFunction.moebius (u / d) : ℝ) ^ 2) / (Nat.totient (u / d) : ℝ) ^ 2 ≤
                ∑ m ∈ T_odd, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
              calc ∑ u ∈ S_rest, ((ArithmeticFunction.moebius (u / d) : ℝ) ^ 2) / (Nat.totient (u / d) : ℝ) ^ 2
                  = ∑ m ∈ S_rest.image (fun u => u / d), ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                    symm; refine Finset.sum_image fun a ha b hb hab => ?_
                    have ha_d : d ∣ a := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2 ▸ Nat.gcd_dvd_left a n
                    have hb_d : d ∣ b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2 ▸ Nat.gcd_dvd_left b n
                    rw [← Nat.mul_div_cancel' ha_d, ← Nat.mul_div_cancel' hb_d, hab]
                _ ≤ ∑ m ∈ T_odd, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
                    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
                    have hne_d : u ≠ d := Finset.ne_of_mem_erase hu
                    have huf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)
                    have huU := Finset.mem_filter.mp huf.1
                    have huq := Finset.mem_filter.mp huU.1
                    have hu_le : u ≤ q := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp huq.1).1
                    have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp huq.1).1 (by omega)
                    have hdu : d ∣ u := huf.2 ▸ Nat.gcd_dvd_left u n
                    have hdiv_ge2 : 2 ≤ u / d := by
                      have hpos := Nat.div_pos (Nat.le_of_dvd hu1 hdu) hd1
                      by_contra hlt; have h1 : u / d = 1 := by omega
                      exact hne_d (by have := Nat.mul_div_cancel' hdu; rw [h1, mul_one] at this; exact this.symm)
                    have hdiv_odd : (u / d) % 2 = 1 := by
                      by_contra hne; have h2d : 2 ∣ u / d := Nat.dvd_of_mod_eq_zero (by omega)
                      have h2u : 2 ∣ u := h2d.trans (Nat.div_dvd_of_dvd hdu)
                      have := huU.2; omega
                    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.div_le_self u d).trans hu_le⟩, hdiv_odd⟩⟩
            have h1_in : 1 ∈ (Finset.Icc 1 q).filter (fun m => m % 2 = 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by norm_num⟩
            have htot_32 := sum_odd_mu_sq_div_totient_sq_lt q
            rw [← Finset.add_sum_erase _ _ h1_in] at htot_32
            simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow, Nat.totient_one,
              Nat.cast_one, div_one] at htot_32
            linarith
        _ = (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by ring
    have h1 := (abs_le.mp hrest_bd).1
    linarith only [h1, show (1 : ℝ) / (Nat.totient d : ℝ) - (1 / 2 : ℝ) / (Nat.totient d : ℝ) = (1 / 2 : ℝ) / (Nat.totient d : ℝ) by ring]
  have hnn : ∀ d ∈ Dset, 0 ≤ ∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
      (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := fun d hd => by
    have : 0 ≤ (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by positivity
    linarith [hinner_ge d hd]
  have hhalf : (1 / 2 : ℝ) ≤ ∑ d ∈ Dset, ∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
      (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) / (Nat.totient 1 : ℝ) := by simp
      _ ≤ _ := (hinner_ge 1 h1D).trans (Finset.single_le_sum hnn h1D)
  linarith

/-- Exact `O(log M)` bound for `∑_{m ≤ M} μ(m)^2 / φ(m)` (ZERO `log log M` loss!). -/
lemma sum_mu_sq_div_totient_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ≤
      12 * Real.log (M : ℝ) := by
  -- Use m / φ(m) = ∑_{d ∣ m} μ(d)^2 / φ(d) for squarefree m!
  have hratio : ∀ m : ℕ, Squarefree m →
      ((m : ℝ) / (Nat.totient m : ℝ)) =
        ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) := by
    intro m hm
    have h1 := Nat.totient_eq_prod_factorization (Nat.pos_of_ne_zero hm.ne_zero).ne'
    have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
      rw [Nat.cast_prod]
    have htot_prod : (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
      rw [h1, Finsupp.prod, Nat.support_factorization]; push_cast
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpf := Nat.mem_primeFactors.mp hp
      have he1 : m.factorization p = 1 := by
        have hpos := Nat.Prime.factorization_pos_of_dvd hpf.1 hpf.2.2 hpf.2.1
        have hle1 : m.factorization p ≤ 1 := by
          by_contra hgt
          have hd2 : p ^ 2 ∣ m := (Nat.Prime.pow_dvd_iff_le_factorization hpf.1 hpf.2.2).mpr (by omega)
          exact hpf.1.not_isUnit (hm p (by simpa [sq] using hd2))
        omega
      simp [he1, Nat.cast_sub hpf.1.one_le]
    rw [hm_prod, htot_prod, ← Finset.prod_div_distrib]
    have hstep : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hstep, Finset.prod_one_add]
    symm
    refine Finset.sum_bij (fun d _ => d.primeFactors)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hm.ne_zero))
      (fun a ha b hb hab => ?_)
      (fun s hs => ⟨∏ p ∈ s, p, ?_, ?_⟩)
      (fun d hd => ?_)
    · have ha_sq := hm.squarefree_of_dvd (Nat.mem_divisors.mp ha).1
      have hb_sq := hm.squarefree_of_dvd (Nat.mem_divisors.mp hb).1
      rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
    · have hs_sub := Finset.mem_powerset.mp hs
      have hdvd : (∏ p ∈ s, p) ∣ m := by
        rw [← Nat.prod_primeFactors_of_squarefree hm]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hs_sub
      exact Nat.mem_divisors.mpr ⟨hdvd, hm.ne_zero⟩
    · have hs_sub := Finset.mem_powerset.mp hs
      exact Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp (hs_sub hp)).1)
    · have hd_sq := hm.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
      have hμ : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hd_sq
      have hd_tot : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        have h1' := Nat.totient_eq_prod_factorization (Nat.pos_of_ne_zero hd_sq.ne_zero).ne'
        rw [h1', Finsupp.prod, Nat.support_factorization]; push_cast
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpf := Nat.mem_primeFactors.mp hp
        have he1 : d.factorization p = 1 := by
          have hpos := Nat.Prime.factorization_pos_of_dvd hpf.1 hpf.2.2 hpf.2.1
          have hle1 : d.factorization p ≤ 1 := by
            by_contra hgt
            have hd2 : p ^ 2 ∣ d := (Nat.Prime.pow_dvd_iff_le_factorization hpf.1 hpf.2.2).mpr (by omega)
            exact hpf.1.not_isUnit (hd_sq p (by simpa [sq] using hd2))
          omega
        simp [he1, Nat.cast_sub hpf.1.one_le]
      rw [hμ, hd_tot, one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => (one_div _).symm
  -- Swap sum over d ∣ m!
  have hswap :
      ∑ m ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ))) *
      (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) := by
    have h1 :
        ∑ m ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((m : ℝ) * (Nat.totient d : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      by_cases hsq : Squarefree m
      · have hμ : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
        rw [hμ]
        have hr := hratio m hsq
        have hdiv : 1 / (Nat.totient m : ℝ) = (1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) := by
          field_simp [hmpos.ne']
        rw [hdiv, hr, Finset.mul_sum]
        exact le_of_eq (Finset.sum_congr rfl fun d _ => by ring)
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
        exact Finset.sum_nonneg fun _ _ => by positivity
    refine h1.trans ?_
    -- Reindex (m, d) with d ∣ m into (d, k) with m = d * k!
    have h2 :
        (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((m : ℝ) * (Nat.totient d : ℝ))) ≤
        ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (((d * k : ℕ) : ℝ) * (Nat.totient d : ℝ)) := by
      rw [Finset.sum_sigma', ← Finset.sum_product']
      let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
      have hterm_eq : ∀ p ∈ (Finset.Icc 1 M).sigma Nat.divisors,
          ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2) / ((p.1 : ℝ) * (Nat.totient p.2 : ℝ)) =
          ((ArithmeticFunction.moebius (f p).1 : ℝ) ^ 2) / ((((f p).1 * (f p).2 : ℕ) : ℝ) * (Nat.totient (f p).1 : ℝ)) := by
        intro p hp
        have hdm := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1
        dsimp only [f]; rw [Nat.mul_div_cancel' hdm]
      calc ∑ p ∈ (Finset.Icc 1 M).sigma Nat.divisors,
            ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2) / ((p.1 : ℝ) * (Nat.totient p.2 : ℝ))
          = ∑ p ∈ (Finset.Icc 1 M).sigma Nat.divisors,
            ((ArithmeticFunction.moebius (f p).1 : ℝ) ^ 2) / ((((f p).1 * (f p).2 : ℕ) : ℝ) * (Nat.totient (f p).1 : ℝ)) :=
              Finset.sum_congr rfl hterm_eq
        _ = ∑ q ∈ ((Finset.Icc 1 M).sigma Nat.divisors).image f,
            ((ArithmeticFunction.moebius q.1 : ℝ) ^ 2) / (((q.1 * q.2 : ℕ) : ℝ) * (Nat.totient q.1 : ℝ)) := by
              symm; refine Finset.sum_image fun a ha b hb hab => ?_
              have hda := (Nat.mem_divisors.mp (Finset.mem_sigma.mp ha).2).1
              have hdb := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hb).2).1
              have hpair : a.2 = b.2 ∧ a.1 / a.2 = b.1 / b.2 := Prod.mk.inj hab
              have h1eq : a.1 = b.1 := by rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hpair.2, hpair.1]
              exact Sigma.ext h1eq (heq_of_eq hpair.1)
        _ ≤ ∑ q ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            ((ArithmeticFunction.moebius q.1 : ℝ) ^ 2) / (((q.1 * q.2 : ℕ) : ℝ) * (Nat.totient q.1 : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun _ _ _ => by positivity)
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
              have hp1 := Finset.mem_sigma.mp hp
              have hmI := Finset.mem_Icc.mp hp1.1
              have hdm := (Nat.mem_divisors.mp hp1.2).1
              have hd1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hdm hmI.1
              have hk1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hmI.1 hdm) hd1
              exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hmI.1 hdm).trans hmI.2⟩,
                Finset.mem_Icc.mpr ⟨hk1, (Nat.div_le_self p.1 p.2).trans hmI.2⟩⟩
    refine h2.trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  -- Bound ∑_{d ≤ M} μ(d)^2 / (d φ(d)) ≤ 3 (odd part ≤ 3/2, even part ≤ (1/2) * (3/2) = 3/4, total ≤ 9/4 ≤ 3!)
  have hd_sum : ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ 3 := by
    have hle_phi : ∀ d ∈ Finset.Icc 1 M,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
        if d % 2 = 1 then ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) ^ 2
        else if (d / 2) % 2 = 1 then
          (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
        else 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have htot_le : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
      have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      split_ifs with hodd hhalf
      · rw [sq (Nat.totient d : ℝ)]
        exact div_le_div_of_nonneg_left (sq_nonneg ((ArithmeticFunction.moebius d : ℝ))) (mul_pos htot_pos htot_pos) (mul_le_mul_of_nonneg_right htot_le htot_pos.le)
      · by_cases hsq : Squarefree d
        · have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
          have hcop2 : Nat.Coprime 2 (d / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
            Nat.prime_two.not_isUnit (hsq 2 (by rw [← Nat.mul_div_cancel' h2d]; exact mul_dvd_mul_left 2 h2))
          have htot2 : Nat.totient 2 = 1 := by decide
          have htot_eq : Nat.totient d = Nat.totient (d / 2) := by
            conv_lhs => rw [← Nat.mul_div_cancel' h2d]
            rw [Nat.totient_mul hcop2, htot2, one_mul]
          have hd_eq : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h2d).symm
          have hsq2 : Squarefree (d / 2) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2d)
          have hμ1 : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
          have hμ2 : (ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq2
          rw [hμ1, hμ2, htot_eq, hd_eq]
          have htot2_le : (Nat.totient (d / 2) : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le _
          have htot2_pos : (0 : ℝ) < (Nat.totient (d / 2) : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hd1 h2d) (by norm_num))
          rw [show (1 / 2 : ℝ) * (1 / (Nat.totient (d / 2) : ℝ) ^ 2) = 1 / (2 * (Nat.totient (d / 2) : ℝ) ^ 2) by ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by nlinarith only [htot2_le, htot2_pos])
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp; positivity
      · have hnot_sq : ¬ Squarefree d := by
          intro hsq
          have h4 : 4 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
          exact Nat.prime_two.not_isUnit (hsq 2 (by simpa using h4))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
    refine (Finset.sum_le_sum hle_phi).trans ?_
    rw [Finset.sum_ite]
    have h1 := sum_odd_mu_sq_div_totient_sq_lt M
    have h2 : ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1),
        (if (d / 2) % 2 = 1 then
          (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
        else 0) ≤ 3 / 4 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
      have hinj : ∑ d ∈ ((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1),
          ((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2 ≤
          ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % 2 = 1),
            ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
        calc ∑ d ∈ ((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1),
              ((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2
            = ∑ m ∈ (((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1)).image (fun d => d / 2),
              ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                symm; refine Finset.sum_image fun a ha b hb hab => ?_
                have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
                omega
          _ ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % 2 = 1),
              ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
                obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
                have h1' := Finset.mem_filter.mp hd
                have h2' := Finset.mem_filter.mp h1'.1
                have h3' := Finset.mem_Icc.mp h2'.1
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1'.2⟩
      linarith [h1, hinj]
    linarith
  -- Harmonic sum ≤ 1 + log M ≤ 4 * log M (for M ≥ 2, log 2 > 0.69)
  have hharm : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 4 * Real.log (M : ℝ) := by
    have hle : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
      have h1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Nat.cast_one, div_one]
      have hpt : ∀ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hkR2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hkm1]
        have hlog := Real.add_one_le_exp (-(1 / (k : ℝ)))
        have hinv : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hkpos.ne']
        have h2 : ((k : ℝ) - 1) / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by linarith
        have h3 := Real.log_le_log (div_pos hkm1_pos hkpos) h2
        rw [Real.log_exp, Real.log_div hkm1_pos.ne' hkpos.ne'] at h3
        linarith
      have htele : ∑ k ∈ Finset.Icc 2 M, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) = Real.log (M : ℝ) := by
        clear hpt hswap hd_sum hratio h1
        induction M, hM using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
      linarith [Finset.sum_le_sum hpt, htele]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM)
      linarith [Real.log_two_gt_d9]
    linarith
  calc _ ≤ 3 * (4 * Real.log (M : ℝ)) :=
        hswap.trans (mul_le_mul hd_sum hharm (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
    _ = 12 * Real.log (M : ℝ) := by ring

end SingleN2sMain
