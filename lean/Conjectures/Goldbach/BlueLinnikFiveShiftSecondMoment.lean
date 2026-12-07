import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Finset Real
open scoped BigOperators

namespace Conjectures.Goldbach.BlueLinnikFiveShiftSecondMoment_aux

open Goldbach.OrderTail

noncomputable def localFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def g (p : ℕ) : ℝ :=
  2 / (p : ℝ) + 1 / (p : ℝ) ^ 2

noncomputable def G (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, g p

noncomputable def smallDenoms (L : ℕ) : Finset ℕ :=
  ((Icc 3 L).filter Nat.Prime).powerset.image (fun S => ∏ p ∈ S, p)

lemma g_nonneg (p : ℕ) : 0 ≤ g p := by
  unfold g
  positivity

lemma G_nonneg (d : ℕ) : 0 ≤ G d := by
  unfold G
  exact prod_nonneg (fun p _ => g_nonneg p)

lemma one_add_g (p : ℕ) : 1 + g p = (1 + 1 / (p : ℝ)) ^ 2 := by
  unfold g
  ring

lemma sum_G_le_prod_sq (s : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hs : ∀ d ∈ s, Squarefree d ∧ d ∣ m) :
    (∑ d ∈ s, G d) ≤ (∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ))) ^ 2 := by
  let f : Finset ℕ → ℝ := fun a => ∏ p ∈ a, g p
  have inj : Set.InjOn Nat.primeFactors s := by
    intro a ha b hb hab
    simpa only [Nat.prod_primeFactors_of_squarefree (hs a ha).1,
      Nat.prod_primeFactors_of_squarefree (hs b hb).1] using
      congrArg (fun t : Finset ℕ => ∏ p ∈ t, p) hab
  have sub : s.image Nat.primeFactors ⊆ m.primeFactors.powerset := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (Nat.primeFactors_mono (hs d hd).2 hm.ne')
  have hprod : (∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ))) ^ 2 =
      ∏ p ∈ m.primeFactors, (1 + g p) := by
    rw [← prod_pow]
    exact prod_congr rfl (fun p _ => (one_add_g p).symm)
  rw [hprod, prod_one_add]
  calc
    (∑ d ∈ s, G d) = ∑ a ∈ s.image Nat.primeFactors, f a := by
      rw [sum_image inj]
      rfl
    _ ≤ ∑ a ∈ m.primeFactors.powerset, f a :=
      sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => prod_nonneg (fun p _ => g_nonneg p))

lemma order_tail_G_generic : ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, ∀ s : Finset ℕ, 8 ≤ t →
    (∀ d ∈ s, Squarefree d ∧ t < ord d) →
    (∑ d ∈ s, G d / (ord d : ℝ)) ≤ C * (Real.log (2 * (t : ℝ))) ^ 2 / (t : ℝ) := by
  classical
  obtain ⟨A, hA, hEuler⟩ := Goldbach.OrderTail.euler_bound
  let w : ℕ → ℝ := fun d => G d / (ord d : ℝ)
  have window (t : ℕ) (ht : 8 ≤ t) (s : Finset ℕ)
      (hs : ∀ d ∈ s, Squarefree d ∧ t < ord d ∧ ord d ≤ 2 * t) :
      (∑ d ∈ s, w d) ≤ A ^ 2 * (Real.log (2 * (2 * (t : ℝ)))) ^ 2 / (t : ℝ) := by
    have hrec := sum_G_le_prod_sq s (common (2 * t)) (common_pos _) (fun d hd =>
      ⟨(hs d hd).1, dvd_common (by have h := (hs d hd).2.1; omega) (hs d hd).2.2⟩)
    have he := hEuler (2 * t) (by omega)
    have hsq : (∏ p ∈ (common (2 * t)).primeFactors, (1 + 1 / (p : ℝ))) ^ 2 ≤
        (A * Real.log (2 * ((2 * t : ℕ) : ℝ))) ^ 2 := by
      apply pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) he 2
    have hh : (∑ d ∈ s, G d) ≤ A ^ 2 * (Real.log (2 * (2 * (t : ℝ)))) ^ 2 := by
      have h1 := hrec.trans hsq
      push_cast at h1
      linarith [h1, show (A * Real.log (2 * (2 * (t : ℝ)))) ^ 2 =
        A ^ 2 * (Real.log (2 * (2 * (t : ℝ)))) ^ 2 by ring]
    calc
      (∑ d ∈ s, w d) ≤ ∑ d ∈ s, G d / (t : ℝ) := by
        apply sum_le_sum
        intro d hd
        exact div_le_div_of_nonneg_left (G_nonneg d) (by exact_mod_cast (show 0 < t by omega))
          (by exact_mod_cast (hs d hd).2.1.le)
      _ = (∑ d ∈ s, G d) / (t : ℝ) := (sum_div ..).symm
      _ ≤ _ := div_le_div_of_nonneg_right hh (Nat.cast_nonneg t)
  have iter (j t : ℕ) (ht : 8 ≤ t) (s : Finset ℕ)
      (hs : ∀ d ∈ s, Squarefree d ∧ t < ord d ∧ ord d ≤ 2 ^ j * t) :
      (∑ d ∈ s, w d) ≤ 8 * A ^ 2 * (Real.log (2 * (t : ℝ))) ^ 2 / (t : ℝ) := by
    induction j generalizing s t with
    | zero =>
      have emp : s = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨_, ha, hb⟩ := hs d hd
        simp only [pow_zero, one_mul] at hb
        omega
      rw [emp, sum_empty]
      positivity
    | succ j ih =>
      let P : ℕ → Prop := fun d => ord d ≤ 2 * t
      have hlow := window t ht (s.filter P) (fun d hd =>
        ⟨(hs d (mem_filter.mp hd).1).1, (hs d (mem_filter.mp hd).1).2.1, (mem_filter.mp hd).2⟩)
      have hhigh := ih (2 * t) (by omega) (s.filter (fun d => ¬ P d)) (by
        intro d hd
        obtain ⟨hmem, hh⟩ := mem_filter.mp hd
        obtain ⟨hsq, _, hle⟩ := hs d hmem
        exact ⟨hsq, lt_of_not_ge hh, by simpa only [pow_succ, mul_assoc] using hle⟩)
      have hsplit := sum_filter_add_sum_filter_not s P w
      have htr : (8 : ℝ) ≤ t := by exact_mod_cast ht
      have htpos : (0 : ℝ) < t := by linarith
      have hlog16 : 4 * Real.log 2 ≤ Real.log (2 * (t : ℝ)) := by
        have h16 : (2 : ℝ) ^ 4 ≤ 2 * (t : ℝ) := by linarith
        have hle := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 4) h16
        rw [Real.log_pow] at hle
        push_cast at hle
        exact hle
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hLpos : 0 < Real.log (2 * (t : ℝ)) := by linarith
      have hlog' : Real.log (2 * (2 * (t : ℝ))) = Real.log 2 + Real.log (2 * (t : ℝ)) :=
        Real.log_mul (by norm_num) (by positivity)
      have hsq_step : (Real.log 2 + Real.log (2 * (t : ℝ))) ^ 2 ≤
          (25 / 16 : ℝ) * (Real.log (2 * (t : ℝ))) ^ 2 := by
        nlinarith [hlog16, hlog2pos, hLpos]
      push_cast at hhigh
      rw [le_div_iff₀ htpos] at hlow ⊢
      rw [le_div_iff₀ (by positivity : 0 < 2 * (t : ℝ))] at hhigh
      rw [hlog'] at hlow hhigh
      have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
      have h1 : (∑ d ∈ s.filter P, w d) * (t : ℝ) ≤
          (25 / 16 : ℝ) * A ^ 2 * (Real.log (2 * (t : ℝ))) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq_step hA2
        linarith
      have h2 : (∑ d ∈ s.filter (fun d => ¬ P d), w d) * (2 * (t : ℝ)) ≤
          8 * (25 / 16 : ℝ) * A ^ 2 * (Real.log (2 * (t : ℝ))) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq_step (by positivity : 0 ≤ 8 * A ^ 2)
        linarith
      rw [← hsplit, add_mul]
      nlinarith [h1, h2, hA2, sq_nonneg (Real.log (2 * (t : ℝ)))]
  refine ⟨8 * A ^ 2, by positivity, ?_⟩
  intro t s ht hs
  apply iter (s.sup ord) t ht s
  intro d hd
  refine ⟨(hs d hd).1, (hs d hd).2, ?_⟩
  have hb : ord d ≤ s.sup ord := Finset.le_sup hd
  exact hb.trans ((Nat.le_of_lt (show s.sup ord < 2 ^ (s.sup ord) from Nat.lt_two_pow_self)).trans
    (Nat.le_mul_of_pos_right _ (by omega)))

lemma order_tail_G_total : ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ,
    (∀ d ∈ s, Squarefree d ∧ 0 < ord d) → (∑ d ∈ s, G d / (ord d : ℝ)) ≤ C := by
  classical
  obtain ⟨C₁, hC₁, hgen⟩ := order_tail_G_generic
  obtain ⟨A, hA, hEuler⟩ := Goldbach.OrderTail.euler_bound
  refine ⟨(A ^ 2 + C₁ / 8) * (Real.log 16) ^ 2, by
    have : 0 < Real.log 16 := Real.log_pos (by norm_num)
    positivity, ?_⟩
  intro s hs
  let P : ℕ → Prop := fun d => ord d ≤ 8
  let w : ℕ → ℝ := fun d => G d / (ord d : ℝ)
  have hhigh := hgen 8 (s.filter (fun d => ¬ P d)) (by decide) (fun d hd =>
    ⟨(hs d (mem_filter.mp hd).1).1, lt_of_not_ge (mem_filter.mp hd).2⟩)
  have hlow_rec := sum_G_le_prod_sq (s.filter P) (common 8) (common_pos _) (fun d hd =>
    ⟨(hs d (mem_filter.mp hd).1).1, dvd_common (hs d (mem_filter.mp hd).1).2 (mem_filter.mp hd).2⟩)
  have hE8 := hEuler 8 (by decide)
  have hlow_sq : (∏ p ∈ (common 8).primeFactors, (1 + 1 / (p : ℝ))) ^ 2 ≤
      (A * Real.log (2 * (8 : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) hE8 2
  have hcomp : (∑ d ∈ s.filter P, w d) ≤ ∑ d ∈ s.filter P, G d := by
    apply sum_le_sum
    intro d hd
    have h1 : (1 : ℝ) ≤ (ord d : ℝ) := by exact_mod_cast (hs d (mem_filter.mp hd).1).2
    exact div_le_self (G_nonneg d) h1
  have hsplit := sum_filter_add_sum_filter_not s P w
  change (∑ d ∈ s, w d) ≤ _
  rw [← hsplit]
  norm_num at hhigh hlow_sq hlow_rec
  have hlow : (∑ d ∈ s.filter P, w d) ≤ A ^ 2 * (Real.log 16) ^ 2 := by
    linarith [hcomp, hlow_rec, hlow_sq,
      show (A * Real.log 16) ^ 2 = A ^ 2 * (Real.log 16) ^ 2 by ring]
  have hhigh' : (∑ d ∈ s.filter (fun d => ¬ P d), w d) ≤ (C₁ / 8) * (Real.log 16) ^ 2 := by
    linarith [hhigh, show C₁ * (Real.log 16) ^ 2 / 8 = (C₁ / 8) * (Real.log 16) ^ 2 by ring]
  linarith [hlow, hhigh']

lemma odd_telescope (m : ℕ) :
    (∏ j ∈ Icc 2 (m + 1), ((2 * (j : ℝ) - 1) / (2 * (j : ℝ) - 3))) = 2 * (m : ℝ) + 1 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hnot : m + 2 ∉ Icc 2 (m + 1) := by simp
    have hins : Icc 2 (m + 2) = insert (m + 2) (Icc 2 (m + 1)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hins, prod_insert hnot, ih]
    have hne : (2 * ((m + 2 : ℕ) : ℝ) - 3) ≠ 0 := by
      push_cast
      linarith
    field_simp
    push_cast
    ring

lemma smallDenoms_props {L k : ℕ} (hk : k ∈ smallDenoms L) :
    Squarefree k ∧ 0 < ord k ∧ 0 < k := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hk
  have hprimes : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p := by
    intro p hp
    have hmem := (mem_powerset.mp hS) hp
    obtain ⟨hIcc, hpr⟩ := mem_filter.mp hmem
    exact ⟨hpr, (mem_Icc.mp hIcc).1⟩
  have hpf : (∏ p ∈ S, p).primeFactors = S :=
    Nat.primeFactors_prod (fun p hp => (hprimes p hp).1)
  have hsq : Squarefree (∏ p ∈ S, p) := by
    have eqp : ∏ p ∈ (∏ p ∈ S, p).primeFactors, p = ∏ p ∈ S, p := by rw [hpf]
    simpa only [eqp] using Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
  have hcop : Nat.Coprime 2 (∏ p ∈ S, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    have ⟨hpr, h3⟩ := hprimes p hp
    exact (Nat.coprime_primes Nat.prime_two hpr).mpr (by omega)
  have hu : IsUnit (2 : ZMod (∏ p ∈ S, p)) := (ZMod.isUnit_iff_coprime 2 _).mpr hcop
  have : NeZero (∏ p ∈ S, p) := ⟨hsq.ne_zero⟩
  obtain ⟨u, hu⟩ := hu
  have ho : 0 < ord (∏ p ∈ S, p) := by
    unfold ord
    rw [← hu, orderOf_units]
    exact orderOf_pos u
  exact ⟨hsq, ho, Nat.pos_of_ne_zero hsq.ne_zero⟩

lemma smallDenoms_sum_G_le (L : ℕ) (hL : 3 ≤ L) :
    (∑ k ∈ smallDenoms L, G k) ≤ 4 * (L : ℝ) := by
  let P := (Icc 3 L).filter Nat.Prime
  have hpf : ∀ S ∈ P.powerset, (∏ p ∈ S, p).primeFactors = S := fun S hS =>
    Nat.primeFactors_prod (fun p hp => (mem_filter.mp ((mem_powerset.mp hS) hp)).2)
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) P.powerset := by
    intro a ha b hb hab
    exact (hpf a ha).symm.trans ((congrArg Nat.primeFactors hab).trans (hpf b hb))
  have hsum : (∑ k ∈ smallDenoms L, G k) = ∏ p ∈ P, (1 + g p) := by
    unfold smallDenoms
    rw [sum_image hinj, prod_one_add]
    apply sum_congr rfl
    intro S hS
    unfold G
    rw [hpf S hS]
  rw [hsum]
  have hle_lf : (∏ p ∈ P, (1 + g p)) ≤ ∏ p ∈ P, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 := by
    apply prod_le_prod₀ (fun p _ => by linarith [g_nonneg p])
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    rw [one_add_g]
    apply pow_le_pow_left₀ (by positivity)
    have h1 : 1 + 1 / (p : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      have hp0 : (0 : ℝ) < p := by linarith
      have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      rw [le_div_iff₀ hp2]
      have : (1 + 1 / (p : ℝ)) * ((p : ℝ) - 2) = (p : ℝ) - 1 - 2 / (p : ℝ) := by
        field_simp
        ring
      linarith [show (0 : ℝ) ≤ 2 / (p : ℝ) by positivity]
    exact h1
  have h3mem : 3 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hL⟩, by decide⟩
  have hsplit : (∏ p ∈ P, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2) =
      4 * ∏ p ∈ P.erase 3, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 := by
    rw [← mul_prod_erase P _ h3mem]
    norm_num
  have hsub : P.erase 3 ⊆ (Icc 2 (L / 2)).image (fun j => 2 * j + 1) := by
    intro p hp
    obtain ⟨hne3, hmem⟩ := mem_erase.mp hp
    obtain ⟨hIcc, hpr⟩ := mem_filter.mp hmem
    obtain ⟨hp3, hpL⟩ := mem_Icc.mp hIcc
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · omega
      · exact h
    refine mem_image.mpr ⟨(p - 1) / 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hge1 : ∀ x : ℕ, x ∈ (Icc 2 (L / 2)).image (fun j : ℕ => 2 * j + 1) →
      (1 : ℝ) ≤ (((x : ℝ) - 1) / ((x : ℝ) - 2)) ^ 2 := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_image.mp hx
    subst hxj
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
    have h1 : (1 : ℝ) ≤ ((((2 * j + 1 : ℕ) : ℝ) - 1) / (((2 * j + 1 : ℕ) : ℝ) - 2)) := by
      push_cast
      rw [le_div_iff₀ (by linarith)]
      linarith
    nlinarith
  have hprod_le : (∏ p ∈ P.erase 3, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2) ≤
      ∏ j ∈ Icc 2 (L / 2), ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) ^ 2 := by
    let T := (Icc 2 (L / 2)).image (fun j : ℕ => 2 * j + 1)
    have hsplit_T : (∏ x ∈ T \ P.erase 3, (((x : ℝ) - 1) / ((x : ℝ) - 2)) ^ 2) *
        (∏ p ∈ P.erase 3, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2) =
        ∏ x ∈ T, (((x : ℝ) - 1) / ((x : ℝ) - 2)) ^ 2 :=
      prod_sdiff hsub
    have h1_le : (1 : ℝ) ≤ ∏ x ∈ T \ P.erase 3, (((x : ℝ) - 1) / ((x : ℝ) - 2)) ^ 2 :=
      one_le_prod₀ (fun x hx => hge1 x (mem_sdiff.mp hx).1)
    have hnn_P : (0 : ℝ) ≤ ∏ p ∈ P.erase 3, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 :=
      prod_nonneg (fun _ _ => sq_nonneg _)
    calc
      (∏ p ∈ P.erase 3, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2)
          ≤ ∏ x ∈ T, (((x : ℝ) - 1) / ((x : ℝ) - 2)) ^ 2 := by
            rw [← hsplit_T]
            exact le_mul_of_one_le_left hnn_P h1_le
      _ = ∏ j ∈ Icc 2 (L / 2), ((((2 * j + 1 : ℕ) : ℝ) - 1) / (((2 * j + 1 : ℕ) : ℝ) - 2)) ^ 2 :=
            prod_image (fun a _ b _ hab => by omega)
      _ = ∏ j ∈ Icc 2 (L / 2), ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) ^ 2 := by
            apply prod_congr rfl
            intro j _
            push_cast
            ring
  have htele : (∏ j ∈ Icc 2 (L / 2), ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) ^ 2) ≤ (L : ℝ) := by
    have hstep : (∏ j ∈ Icc 2 (L / 2), ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) ^ 2) ≤
        ∏ j ∈ Icc 2 (L / 2), ((2 * (j : ℝ) - 1) / (2 * (j : ℝ) - 3)) := by
      apply prod_le_prod₀ (fun j _ => by positivity)
      intro j hj
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
      have h1 : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
      have h3 : (0 : ℝ) < 2 * (j : ℝ) - 3 := by linarith
      rw [div_pow, div_le_div_iff₀ (by positivity) h3]
      nlinarith [sq_nonneg ((j : ℝ) - 2)]
    have hL2 : L / 2 = (L / 2 - 1) + 1 := by omega
    rw [hL2] at hstep
    rw [odd_telescope (L / 2 - 1)] at hstep
    have hcast : 2 * ((L / 2 - 1 : ℕ) : ℝ) + 1 ≤ (L : ℝ) := by
      exact_mod_cast (show 2 * (L / 2 - 1) + 1 ≤ L by omega)
    exact hstep.trans hcast
  linarith [hle_lf, hsplit, hprod_le, htele]

lemma localFactor_sq_le (N L m : ℕ) (hL : 10 ≤ L) (hLdef : L = Nat.log 2 N / 20)
    (hm0 : 0 < m) (hmN : m ≤ N) :
    (localFactor m) ^ 2 ≤ Real.exp (88 + 12 * (∑' n : ℕ, 1 / (n : ℝ) ^ 2)) *
      ∑ k ∈ smallDenoms L, if k ∣ m then G k else 0 := by
  classical
  let Z := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  let Q := m.primeFactors.filter (fun p => 2 < p)
  let Qs := Q.filter (fun p => p ≤ L)
  let Qb := Q.filter (fun p => ¬ p ≤ L)
  have hQsplit : localFactor m =
      (∏ p ∈ Qs, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (∏ p ∈ Qb, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    unfold localFactor
    exact (prod_filter_mul_prod_filter_not Q (fun p => p ≤ L) _).symm
  have hcard : m.primeFactors.card ≤ 22 * L := by
    have h2pow : 2 ^ m.primeFactors.card ≤ N := by
      calc
        2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by simp
        _ ≤ ∏ p ∈ m.primeFactors, p :=
            prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ m := Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)
        _ ≤ N := hmN
    have hlog : m.primeFactors.card ≤ Nat.log 2 N :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N ≠ 0)).mpr h2pow
    omega
  have hbig : (∏ p ∈ Qb, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ Real.exp 44 := by
    have hpt : ∀ p ∈ Qb, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp (2 / (L : ℝ)) := by
      intro p hp
      have hpL : L < p := lt_of_not_ge (mem_filter.mp hp).2
      have hLr : (10 : ℝ) ≤ L := by exact_mod_cast hL
      have hpr : (L : ℝ) + 1 ≤ p := by exact_mod_cast (show L + 1 ≤ p by omega)
      have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
        have : (p : ℝ) - 2 ≠ 0 := by linarith
        field_simp
        ring
      have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / (L : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      rw [h1]
      have hexp := Real.add_one_le_exp (2 / (L : ℝ))
      linarith
    calc
      (∏ p ∈ Qb, ((p : ℝ) - 1) / ((p : ℝ) - 2))
          ≤ ∏ _p ∈ Qb, Real.exp (2 / (L : ℝ)) :=
            prod_le_prod₀ (fun p hp => by
              have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
              exact div_nonneg (by linarith) (by linarith)) hpt
      _ = Real.exp ((Qb.card : ℝ) * (2 / (L : ℝ))) := by
            rw [prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp 44 := by
            apply Real.exp_le_exp.mpr
            have hQb : Qb.card ≤ 22 * L :=
              ((card_filter_le ..).trans (card_filter_le ..)).trans hcard
            have hQbr : (Qb.card : ℝ) ≤ 22 * (L : ℝ) := by exact_mod_cast hQb
            have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
            rw [mul_div_assoc', div_le_iff₀ hLpos]
            linarith
  have hsmall_pt : ∀ p ∈ Qs, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤
      Real.exp (12 / (p : ℝ) ^ 2) * (1 + g p) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by
      have hp2 : 2 < p := (mem_filter.mp (mem_filter.mp hp).1).2
      exact_mod_cast (show 3 ≤ p by omega)
    have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp (6 / (p : ℝ) ^ 2) * (1 + 1 / (p : ℝ)) := by
      have hp0 : (0 : ℝ) < p := by linarith
      have hd : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have heq : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
        field_simp; ring
      have hgap : 1 / ((p : ℝ) - 2) ≤ 1 / (p : ℝ) + 6 / (p : ℝ) ^ 2 := by
        field_simp
        nlinarith [hp3]
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (6 / (p : ℝ) ^ 2))
        (show (0 : ℝ) ≤ 1 + 1 / (p : ℝ) by positivity)
      rw [heq]
      nlinarith [hgap, hmul, show (0 : ℝ) ≤ 6 / (p : ℝ) ^ 2 * (1 / (p : ℝ)) by positivity]
    have hsq := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 2
    rw [mul_pow, ← Real.exp_nat_mul, ← one_add_g] at hsq
    have h26 : ((2 : ℕ) : ℝ) * (6 / (p : ℝ) ^ 2) = 12 / (p : ℝ) ^ 2 := by
      push_cast
      ring
    rw [h26] at hsq
    exact hsq
  have hz : (∑ p ∈ Qs, 1 / (p : ℝ) ^ 2) ≤ Z :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (fun _ _ => by positivity)
  have hsmall : (∏ p ∈ Qs, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤
      Real.exp (12 * Z) * ∑ k ∈ smallDenoms L, if k ∣ m then G k else 0 := by
    rw [← prod_pow]
    have h1 : (∏ p ∈ Qs, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2) ≤
        Real.exp (12 * Z) * ∏ p ∈ Qs, (1 + g p) := by
      calc
        (∏ p ∈ Qs, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2)
            ≤ ∏ p ∈ Qs, (Real.exp (12 / (p : ℝ) ^ 2) * (1 + g p)) :=
              prod_le_prod₀ (fun _ _ => sq_nonneg _) hsmall_pt
        _ = Real.exp (12 * ∑ p ∈ Qs, 1 / (p : ℝ) ^ 2) * ∏ p ∈ Qs, (1 + g p) := by
              rw [prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
              simp only [mul_one_div]
        _ ≤ Real.exp (12 * Z) * ∏ p ∈ Qs, (1 + g p) := by
              apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
              exact prod_nonneg (fun p _ => by linarith [g_nonneg p])
    have h2 : (∏ p ∈ Qs, (1 + g p)) ≤ ∑ k ∈ smallDenoms L, if k ∣ m then G k else 0 := by
      rw [prod_one_add]
      let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
      have hpf : ∀ S ∈ Qs.powerset, (f S).primeFactors = S := fun S hS =>
        Nat.primeFactors_prod (fun p hp =>
          Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp ((mem_powerset.mp hS) hp)).1).1)
      have hsub : Qs ⊆ (Icc 3 L).filter Nat.Prime := by
        intro p hp
        obtain ⟨hQ, hpL⟩ := mem_filter.mp hp
        obtain ⟨hpfm, hp2⟩ := mem_filter.mp hQ
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpL⟩, Nat.prime_of_mem_primeFactors hpfm⟩
      apply sum_le_sum_of_injOn f
      · intro a ha b hb hab
        exact (hpf a ha).symm.trans ((congrArg Nat.primeFactors hab).trans (hpf b hb))
      · intro k hk
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hk
        exact mem_image.mpr ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hsub), rfl⟩
      · intro S hS
        have hdvd : f S ∣ m :=
          (prod_dvd_prod_of_subset S m.primeFactors _ (fun p hp =>
            (mem_filter.mp (mem_filter.mp ((mem_powerset.mp hS) hp)).1).1)).trans
            (Nat.prod_primeFactors_dvd m)
        simp only [hdvd, ↓reduceIte, G, hpf S hS, le_rfl]
      · intro k _ _
        split_ifs
        · exact G_nonneg k
        · exact le_rfl
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hbig_sq : (∏ p ∈ Qb, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤ Real.exp 88 := by
    have hnn : 0 ≤ ∏ p ∈ Qb, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      prod_nonneg (fun p hp => by
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
        exact div_nonneg (by linarith) (by linarith))
    calc
      (∏ p ∈ Qb, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤ (Real.exp 44) ^ 2 :=
        pow_le_pow_left₀ hnn hbig 2
      _ = Real.exp 88 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hQsplit, mul_pow]
  calc
    (∏ p ∈ Qs, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 *
        (∏ p ∈ Qb, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2
        ≤ (Real.exp (12 * Z) * ∑ k ∈ smallDenoms L, if k ∣ m then G k else 0) * Real.exp 88 :=
          mul_le_mul hsmall hbig_sq (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le
            (sum_nonneg (fun k _ => by split_ifs; exact G_nonneg k; exact le_rfl)))
    _ = Real.exp (88 + 12 * Z) * ∑ k ∈ smallDenoms L, if k ∣ m then G k else 0 := by
          rw [Real.exp_add]; ring

lemma pow2_sum_lt (m : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, j < m) :
    (∑ j ∈ S, (2 : ℕ) ^ j) < 2 ^ m := by
  have hgeom : ∀ n : ℕ, (∑ j ∈ range n, (2 : ℕ) ^ j) + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      omega
  have hsub : S ⊆ range m := fun j hj => mem_range.mpr (hS j hj)
  have hle : (∑ j ∈ S, (2 : ℕ) ^ j) ≤ ∑ j ∈ range m, (2 : ℕ) ^ j :=
    sum_le_sum_of_subset hsub
  have hm := hgeom m
  omega

lemma pow2_sum_inj : Function.Injective (fun J : Finset ℕ => ∑ j ∈ J, (2 : ℕ) ^ j) := by
  classical
  intro A B hab
  dsimp only at hab
  by_contra hne
  have hsd : (symmDiff A B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  let m := (symmDiff A B).max' hsd
  have hm_mem : m ∈ symmDiff A B := max'_mem _ hsd
  have hgt_eq : A.filter (fun j => m < j) = B.filter (fun j => m < j) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hjA, hmj⟩
      refine ⟨?_, hmj⟩
      by_contra hjB
      have hsdj : j ∈ symmDiff A B := mem_symmDiff.mpr (Or.inl ⟨hjA, hjB⟩)
      have := le_max' (symmDiff A B) j hsdj
      omega
    · rintro ⟨hjB, hmj⟩
      refine ⟨?_, hmj⟩
      by_contra hjA
      have hsdj : j ∈ symmDiff A B := mem_symmDiff.mpr (Or.inr ⟨hjB, hjA⟩)
      have := le_max' (symmDiff A B) j hsdj
      omega
  have hsplitA := (sum_filter_add_sum_filter_not A (fun j => m < j) (fun j => (2 : ℕ) ^ j)).symm
  have hsplitB := (sum_filter_add_sum_filter_not B (fun j => m < j) (fun j => (2 : ℕ) ^ j)).symm
  rw [hsplitA, hsplitB, hgt_eq] at hab
  have hle_eq : (∑ j ∈ A.filter (fun j => ¬ m < j), (2 : ℕ) ^ j) =
      ∑ j ∈ B.filter (fun j => ¬ m < j), (2 : ℕ) ^ j :=
    Nat.add_left_cancel hab
  rcases mem_symmDiff.mp hm_mem with ⟨hmA, hmB⟩ | ⟨hmB, hmA⟩
  · have hge : 2 ^ m ≤ ∑ j ∈ A.filter (fun j => ¬ m < j), (2 : ℕ) ^ j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hmA, Nat.not_lt.mpr le_rfl⟩)
    have hlt : (∑ j ∈ B.filter (fun j => ¬ m < j), (2 : ℕ) ^ j) < 2 ^ m :=
      pow2_sum_lt m _ (fun j hj => by
        obtain ⟨hjB, hjle⟩ := mem_filter.mp hj
        have : j ≠ m := fun h => hmB (h ▸ hjB)
        omega)
    omega
  · have hge : 2 ^ m ≤ ∑ j ∈ B.filter (fun j => ¬ m < j), (2 : ℕ) ^ j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hmB, Nat.not_lt.mpr le_rfl⟩)
    have hlt : (∑ j ∈ A.filter (fun j => ¬ m < j), (2 : ℕ) ^ j) < 2 ^ m :=
      pow2_sum_lt m _ (fun j hj => by
        obtain ⟨hjA, hjle⟩ := mem_filter.mp hj
        have : j ≠ m := fun h => hmA (h ▸ hjA)
        omega)
    omega

lemma one_shift_fiber (L A N k : ℕ) (hk : 0 < ord k) :
    ((Icc 1 L).filter (fun j => A + 2 ^ j < N ∧ k ∣ N - (A + 2 ^ j))).card ≤ L / ord k + 1 := by
  classical
  let S := (Icc 1 L).filter (fun j => A + 2 ^ j < N ∧ k ∣ N - (A + 2 ^ j))
  have same (j : ℕ) (hj : j ∈ S) : (A : ZMod k) + (2 : ZMod k) ^ j = N := by
    obtain ⟨_, hlt, hdiv⟩ := mem_filter.mp hj
    have eqv := (Nat.modEq_iff_dvd' hlt.le).mpr hdiv
    have eqc := (ZMod.natCast_eq_natCast_iff _ _ k).mpr eqv
    push_cast at eqc
    exact eqc
  change S.card ≤ _
  rw [← card_range (L / ord k + 1)]
  apply card_le_card_of_injOn (f := fun j => j / ord k)
  · intro j hj
    have h := (mem_Icc.mp (mem_filter.mp hj).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
  · intro i hi j hj heq
    have hp := add_left_cancel ((same i hi).trans (same j hj).symm)
    have ho : IsOfFinOrder (2 : ZMod k) := orderOf_pos_iff.mp hk
    have hmod : i % ord k = j % ord k := ho.pow_eq_pow_iff_modEq.mp hp
    have h := Nat.mod_add_div i (ord k)
    change i / ord k = j / ord k at heq
    rw [hmod, heq] at h
    exact h.symm.trans (Nat.mod_add_div j (ord k))

lemma five_shift_fiber (L N k : ℕ) (hL : 10 ≤ L) (hN : 2 ^ (L + 1) ≤ N) (hk : 0 < ord k) :
    let D := (((Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, (2 : ℕ) ^ j)).filter
      (fun d => d < N)
    ((D.filter (fun d => k ∣ N - d)).card : ℝ) ≤
      2 * (D.card : ℝ) / (ord k : ℝ) + 2 * (D.card : ℝ) / (L : ℝ) := by
  classical
  intro D
  let P5 := (Icc 1 L).powersetCard 5
  let P4 := (Icc 1 L).powersetCard 4
  let val : Finset ℕ → ℕ := fun J => ∑ j ∈ J, (2 : ℕ) ^ j
  have hval_lt : ∀ J ⊆ Icc 1 L, val J < N := fun J hJ =>
    (pow2_sum_lt (L + 1) J (fun j hj => by
      have := (mem_Icc.mp (hJ hj)).2; omega)).trans_le hN
  have hD_eq : D = P5.image val := by
    apply filter_true_of_mem
    intro d hd
    obtain ⟨J, hJ, rfl⟩ := mem_image.mp hd
    exact hval_lt J (mem_powersetCard.mp hJ).1
  have hD_card : D.card = L.choose 5 := by
    rw [hD_eq, card_image_of_injective _ pow2_sum_inj, card_powersetCard, Nat.card_Icc]
    simp
  let F5 := P5.filter (fun J => k ∣ N - val J)
  have hF_card : (D.filter (fun d => k ∣ N - d)).card = F5.card := by
    rw [hD_eq, filter_image, card_image_of_injective _ pow2_sum_inj]
  have hdouble : 5 * F5.card ≤ P4.card * (L / ord k + 1) := by
    let pairs := F5.biUnion (fun J => J.image (fun j => (J.erase j, j)))
    let target := P4.biUnion (fun J' =>
      ((Icc 1 L).filter (fun j => val J' + 2 ^ j < N ∧ k ∣ N - (val J' + 2 ^ j))).image
        (fun j => (J', j)))
    have hcard_pairs : pairs.card = 5 * F5.card := by
      rw [card_biUnion]
      · have h5 : ∀ J ∈ F5, (J.image (fun j => (J.erase j, j))).card = 5 := by
          intro J hJ
          rw [card_image_of_injOn (fun a _ b _ hab => (Prod.mk.inj hab).2)]
          exact (mem_powersetCard.mp (mem_filter.mp hJ).1).2
        rw [sum_congr rfl h5, sum_const, smul_eq_mul, mul_comm]
      · intro J₁ _ J₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨j₁, hj₁, rfl⟩ := mem_image.mp hx₁
        obtain ⟨j₂, hj₂, heq⟩ := mem_image.mp hx₂
        obtain ⟨hE, rfl⟩ := Prod.mk.inj heq
        have : J₁ = J₂ := by
          rw [← insert_erase hj₁, ← insert_erase hj₂, hE]
        exact hne this
    have hsub : pairs ⊆ target := by
      intro x hx
      obtain ⟨J, hJ, hJx⟩ := mem_biUnion.mp hx
      obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hJx
      obtain ⟨hJP5, hdvd⟩ := mem_filter.mp hJ
      obtain ⟨hJsub, hJcard⟩ := mem_powersetCard.mp hJP5
      have hJ'P4 : J.erase j ∈ P4 := mem_powersetCard.mpr
        ⟨(erase_subset j J).trans hJsub, by rw [card_erase_of_mem hjJ, hJcard]⟩
      have hval_eq : val (J.erase j) + 2 ^ j = val J := by
        unfold val
        rw [add_comm]
        exact add_sum_erase J (fun i => (2 : ℕ) ^ i) hjJ
      refine mem_biUnion.mpr ⟨J.erase j, hJ'P4, mem_image.mpr ⟨j, mem_filter.mpr
        ⟨hJsub hjJ, hval_eq.symm ▸ hval_lt J hJsub, hval_eq.symm ▸ hdvd⟩, rfl⟩⟩
    have hcard_target : target.card ≤ P4.card * (L / ord k + 1) := by
      calc
        target.card ≤ ∑ J' ∈ P4,
            (((Icc 1 L).filter (fun j => val J' + 2 ^ j < N ∧ k ∣ N - (val J' + 2 ^ j))).image
              (fun j => (J', j))).card := card_biUnion_le
        _ ≤ ∑ _J' ∈ P4, (L / ord k + 1) := by
            apply sum_le_sum
            intro J' _
            exact card_image_le.trans (one_shift_fiber L (val J') N k hk)
        _ = P4.card * (L / ord k + 1) := by simp
    have hle_pt : pairs.card ≤ target.card := card_le_card hsub
    omega
  have hP4_card : P4.card = L.choose 4 := by
    rw [card_powersetCard, Nat.card_Icc]; simp
  rw [hP4_card] at hdouble
  have hchoose : 5 * L.choose 5 = (L - 4) * L.choose 4 := by
    have h := Nat.choose_succ_right_eq L 4
    change L.choose 5 * 5 = L.choose 4 * (L - 4) at h
    linarith
  have hchoose_r : (L.choose 4 : ℝ) * (L : ℝ) ≤ 10 * (L.choose 5 : ℝ) := by
    have hnat : L.choose 4 * L ≤ 10 * L.choose 5 := by
      have hL2 : L ≤ 2 * (L - 4) := by omega
      calc
        L.choose 4 * L ≤ L.choose 4 * (2 * (L - 4)) := Nat.mul_le_mul_left _ hL2
        _ = 2 * ((L - 4) * L.choose 4) := by ring
        _ = 2 * (5 * L.choose 5) := by rw [hchoose]
        _ = 10 * L.choose 5 := by ring
    exact_mod_cast hnat
  have hdouble_r : 5 * (F5.card : ℝ) ≤ (L.choose 4 : ℝ) * ((L : ℝ) / (ord k : ℝ) + 1) := by
    have hcast : ((5 * F5.card : ℕ) : ℝ) ≤ ((L.choose 4 * (L / ord k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hdouble
    push_cast at hcast
    have hdiv : ((L / ord k : ℕ) : ℝ) ≤ (L : ℝ) / (ord k : ℝ) := Nat.cast_div_le
    nlinarith [hcast, hdiv, Nat.cast_nonneg (α := ℝ) (L.choose 4)]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hordpos : (0 : ℝ) < ord k := by exact_mod_cast hk
  have hratio : (L.choose 4 : ℝ) ≤ 10 * (L.choose 5 : ℝ) / (L : ℝ) :=
    (le_div_iff₀ hLpos).mpr hchoose_r
  rw [hF_card, hD_card]
  have h1 : 5 * (F5.card : ℝ) ≤
      (10 * (L.choose 5 : ℝ) / (L : ℝ)) * ((L : ℝ) / (ord k : ℝ) + 1) :=
    hdouble_r.trans (mul_le_mul_of_nonneg_right hratio (by positivity))
  have h2 : (10 * (L.choose 5 : ℝ) / (L : ℝ)) * ((L : ℝ) / (ord k : ℝ) + 1) =
      5 * (2 * (L.choose 5 : ℝ) / (ord k : ℝ) + 2 * (L.choose 5 : ℝ) / (L : ℝ)) := by
    field_simp
    ring
  linarith

theorem result : (by
  classical
  exact
    let localFactor := fun m : ℕ =>
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := (((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)).filter
        (fun d => d < N)
      (∑ d ∈ D, (localFactor (N-d))^2) ≤ C*(D.card : ℝ)) := by
  classical
  obtain ⟨C_R, hCR, hord⟩ := order_tail_G_total
  let Z := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  let E := Real.exp (88 + 12 * Z)
  refine ⟨E * (2 * C_R + 8), by positivity, 2 ^ 200, by decide, ?_⟩
  intro N hN _hEven
  let L := Nat.log 2 N / 20
  let D := (((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, (2 : ℕ) ^ j)).filter
    (fun d => d < N)
  have hlogN : 200 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N ≠ 0)).mpr hN
  have hL : 10 ≤ L := by omega
  have hNpow : 2 ^ (L + 1) ≤ N := by
    have hle : L + 1 ≤ Nat.log 2 N := by omega
    exact (Nat.pow_le_pow_right (by decide) hle).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hpt : ∀ d ∈ D, (localFactor (N - d)) ^ 2 ≤
      E * ∑ k ∈ smallDenoms L, if k ∣ N - d then G k else 0 := by
    intro d hd
    have hdN : d < N := (mem_filter.mp hd).2
    exact localFactor_sq_le N L (N - d) hL rfl (by omega) (Nat.sub_le N d)
  have hstep1 : (∑ d ∈ D, (localFactor (N - d)) ^ 2) ≤
      E * ∑ k ∈ smallDenoms L, G k * ((D.filter (fun d => k ∣ N - d)).card : ℝ) := by
    calc
      (∑ d ∈ D, (localFactor (N - d)) ^ 2)
          ≤ ∑ d ∈ D, (E * ∑ k ∈ smallDenoms L, if k ∣ N - d then G k else 0) :=
            sum_le_sum hpt
      _ = E * ∑ k ∈ smallDenoms L, ∑ d ∈ D, if k ∣ N - d then G k else 0 := by
            rw [← mul_sum, sum_comm]
      _ = E * ∑ k ∈ smallDenoms L, G k * ((D.filter (fun d => k ∣ N - d)).card : ℝ) := by
            congr 1
            apply sum_congr rfl
            intro k _
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hstep2 : (∑ k ∈ smallDenoms L, G k * ((D.filter (fun d => k ∣ N - d)).card : ℝ)) ≤
      (2 * C_R + 8) * (D.card : ℝ) := by
    have hfib : (∑ k ∈ smallDenoms L, G k * ((D.filter (fun d => k ∣ N - d)).card : ℝ)) ≤
        ∑ k ∈ smallDenoms L, G k * (2 * (D.card : ℝ) / (ord k : ℝ) + 2 * (D.card : ℝ) / (L : ℝ)) := by
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (five_shift_fiber L N k hL hNpow (smallDenoms_props hk).2.1) (G_nonneg k)
    have hsplit : (∑ k ∈ smallDenoms L,
          G k * (2 * (D.card : ℝ) / (ord k : ℝ) + 2 * (D.card : ℝ) / (L : ℝ))) =
        2 * (D.card : ℝ) * (∑ k ∈ smallDenoms L, G k / (ord k : ℝ)) +
          (2 * (D.card : ℝ) / (L : ℝ)) * (∑ k ∈ smallDenoms L, G k) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring
    have hord_le : (∑ k ∈ smallDenoms L, G k / (ord k : ℝ)) ≤ C_R :=
      hord (smallDenoms L) (fun k hk => ⟨(smallDenoms_props hk).1, (smallDenoms_props hk).2.1⟩)
    have hG_le : (∑ k ∈ smallDenoms L, G k) ≤ 4 * (L : ℝ) :=
      smallDenoms_sum_G_le L (by omega)
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hDnn : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
    have hterm1 : 2 * (D.card : ℝ) * (∑ k ∈ smallDenoms L, G k / (ord k : ℝ)) ≤
        2 * C_R * (D.card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hord_le (by positivity : 0 ≤ 2 * (D.card : ℝ))]
    have hterm2 : (2 * (D.card : ℝ) / (L : ℝ)) * (∑ k ∈ smallDenoms L, G k) ≤
        8 * (D.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hG_le (by positivity : 0 ≤ 2 * (D.card : ℝ) / (L : ℝ))
      have heq : (2 * (D.card : ℝ) / (L : ℝ)) * (4 * (L : ℝ)) = 8 * (D.card : ℝ) := by
        field_simp
        ring
      linarith
    linarith [hfib, hsplit, hterm1, hterm2]
  calc
    (∑ d ∈ D, (localFactor (N - d)) ^ 2)
        ≤ E * ((2 * C_R + 8) * (D.card : ℝ)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le)
    _ = E * (2 * C_R + 8) * (D.card : ℝ) := by ring

end Conjectures.Goldbach.BlueLinnikFiveShiftSecondMoment_aux

theorem Conjectures.Goldbach.BlueLinnikFiveShiftSecondMoment : (by
  classical
  exact
    let localFactor := fun m : ℕ =>
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := (((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)).filter
        (fun d => d < N)
      (∑ d ∈ D, (localFactor (N-d))^2) ≤ C*(D.card : ℝ)) :=
  Conjectures.Goldbach.BlueLinnikFiveShiftSecondMoment_aux.result
