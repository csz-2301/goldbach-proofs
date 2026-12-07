import Conjectures.Erdos.P319.Background

/-
Adapted from H0W4RD-dev/erdos319-density-one (commit 3c1e1c6, Apache-2.0 license),
which also adapts analytic background from plby/lean-proofs (commit 8822f7d).
Ported to v4.36.0 for Conjectures.Erdos.P319.
-/


-- END PINNED ANALYTIC BACKGROUND
open Filter Finset
open scoped Topology

namespace Erdos319Formal

def reciprocalSum (A : Finset ℕ) : ℚ := ∑ n ∈ A, (n : ℚ)⁻¹

def signedSum (A : Finset ℕ) (δ : ℕ → ℤˣ) : ℚ :=
  ∑ n ∈ A, (δ n : ℚ) / n

def Primitive (A : Finset ℕ) : Prop :=
  ∃ δ : ℕ → ℤˣ, signedSum A δ = 0 ∧
    ∀ C ⊆ A, signedSum C δ = 0 → C = ∅ ∨ C = A

noncomputable def maxSize (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).powerset.filter Primitive).sup Finset.card

def FullAsymptotic : Prop :=
  Tendsto (fun N : ℕ => (maxSize N : ℝ) / N) atTop (𝓝 1)

def NearFullWitnesses : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ Primitive A ∧
      (1 - ε) * N ≤ (A.card : ℝ)

def DIntegral (D : ℕ) (r : ℚ) : Prop := r.den.Coprime D

@[simp] theorem reciprocalSum_empty : reciprocalSum ∅ = 0 := by
  simp [reciprocalSum]

@[simp] theorem signedSum_empty (δ : ℕ → ℤˣ) : signedSum ∅ δ = 0 := by
  simp [signedSum]

theorem primitive_empty : Primitive ∅ := by
  refine ⟨fun _ => 1, by simp, ?_⟩
  intro C hC _
  exact Or.inl (Finset.subset_empty.mp hC)

theorem card_le_maxSize {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hP : Primitive A) : A.card ≤ maxSize N := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hP⟩)

theorem maxSize_le (N : ℕ) : maxSize N ≤ N := by
  classical
  apply Finset.sup_le
  intro A hA
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  simpa using Finset.card_le_card hsub

theorem reciprocalSum_pos {A : Finset ℕ}
    (hpos : ∀ n ∈ A, 0 < n) (hne : A.Nonempty) : 0 < reciprocalSum A := by
  apply Finset.sum_pos
  · intro n hn
    exact inv_pos.mpr (by exact_mod_cast hpos n hn)
  · exact hne

theorem reciprocalSum_eq_zero_iff {A : Finset ℕ}
    (hpos : ∀ n ∈ A, 0 < n) : reciprocalSum A = 0 ↔ A = ∅ := by
  constructor
  · intro h
    by_contra hne
    exact (ne_of_gt (reciprocalSum_pos hpos (Finset.nonempty_iff_ne_empty.mpr hne))) h
  · rintro rfl
    simp

theorem dIntegral_add {D : ℕ} {r s : ℚ}
    (hr : DIntegral D r) (hs : DIntegral D s) : DIntegral D (r + s) := by
  exact Nat.Coprime.of_dvd_left (Rat.add_den_dvd r s) (Nat.Coprime.mul_left hr hs)

theorem dIntegral_reciprocal {D n : ℕ} (hn : n.Coprime D) :
    DIntegral D ((n : ℚ)⁻¹) := by
  by_cases hn0 : n = 0
  · simp [hn0, DIntegral]
  · have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    simpa [DIntegral, Rat.den_inv_of_ne_zero hnq] using hn

theorem dIntegral_reciprocalSum {D : ℕ} {A : Finset ℕ}
    (hA : ∀ n ∈ A, n.Coprime D) : DIntegral D (reciprocalSum A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [DIntegral]
  | @insert n A hn ih =>
      simp only [reciprocalSum, Finset.sum_insert hn]
      apply dIntegral_add
      · exact dIntegral_reciprocal (hA n (Finset.mem_insert_self n A))
      · exact ih (fun m hm => hA m (Finset.mem_insert_of_mem hm))

theorem reciprocalSum_eq_of_subset {A B : Finset ℕ} (hAB : A ⊆ B)
    (hpos : ∀ n ∈ B, 0 < n) (heq : reciprocalSum A = reciprocalSum B) : A = B := by
  have hdiff : reciprocalSum (B \ A) = 0 := by
    have hsum := Finset.sum_sdiff hAB (f := fun n : ℕ => (n : ℚ)⁻¹)
    change reciprocalSum (B \ A) + reciprocalSum A = reciprocalSum B at hsum
    linarith
  have hempty : B \ A = ∅ := (reciprocalSum_eq_zero_iff
    (fun n hn => hpos n (Finset.mem_sdiff.mp hn).1)).mp hdiff
  exact Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.mp hempty)

noncomputable def sideSigns (E : Finset ℕ) (n : ℕ) : ℤˣ := by
  classical
  exact if n ∈ E then 1 else -1

theorem subset_union_partition {C E F : Finset ℕ} (hC : C ⊆ E ∪ F) :
    C = (C ∩ E) ∪ (C ∩ F) := by
  ext n
  simp only [Finset.mem_union, Finset.mem_inter]
  constructor
  · intro hn
    rcases Finset.mem_union.mp (hC hn) with he | hf
    · exact Or.inl ⟨hn, he⟩
    · exact Or.inr ⟨hn, hf⟩
  · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn

theorem signedSum_split {C E F : Finset ℕ}
    (hC : C ⊆ E ∪ F) (hdis : Disjoint E F) :
    signedSum C (sideSigns E) = reciprocalSum (C ∩ E) - reciprocalSum (C ∩ F) := by
  classical
  have hd : Disjoint (C ∩ E) (C ∩ F) :=
    hdis.mono Finset.inter_subset_right Finset.inter_subset_right
  have hp : signedSum (C ∩ E) (sideSigns E) = reciprocalSum (C ∩ E) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [sideSigns, (Finset.mem_inter.mp hn).2]
  have hn : signedSum (C ∩ F) (sideSigns E) = -reciprocalSum (C ∩ F) := by
    unfold signedSum reciprocalSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have he : n ∉ E := by
      intro he
      exact Finset.disjoint_left.mp hdis he (Finset.mem_inter.mp hn).2
    simp [sideSigns, he, div_eq_mul_inv]
  calc
    signedSum C (sideSigns E) =
        signedSum (C ∩ E) (sideSigns E) + signedSum (C ∩ F) (sideSigns E) := by
      unfold signedSum
      rw [← Finset.sum_union hd, ← subset_union_partition hC]
    _ = reciprocalSum (C ∩ E) - reciprocalSum (C ∩ F) := by rw [hp, hn, sub_eq_add_neg]

def MinimalCore (D : ℕ) (E : Finset ℕ) : Prop :=
  (∀ n ∈ E, 0 < n ∧ ¬n.Coprime D) ∧ DIntegral D (reciprocalSum E) ∧
    ∀ C ⊆ E, DIntegral D (reciprocalSum C) → C = ∅ ∨ C = E

theorem primitive_union_of_minimalCore {D : ℕ} {E F : Finset ℕ}
    (hcore : MinimalCore D E) (hFpos : ∀ n ∈ F, 0 < n)
    (hFcop : ∀ n ∈ F, n.Coprime D)
    (heq : reciprocalSum E = reciprocalSum F) : Primitive (E ∪ F) := by
  classical
  have hd : Disjoint E F := Finset.disjoint_left.mpr (fun n he hf => (hcore.1 n he).2 (hFcop n hf))
  have hiE : (E ∪ F) ∩ E = E := Finset.inter_eq_right.mpr Finset.subset_union_left
  have hiF : (E ∪ F) ∩ F = F := Finset.inter_eq_right.mpr Finset.subset_union_right
  refine ⟨sideSigns E, ?_, ?_⟩
  · rw [signedSum_split Finset.Subset.rfl hd, hiE, hiF, heq, sub_self]
  · intro C hC hzero
    have hsides : reciprocalSum (C ∩ E) = reciprocalSum (C ∩ F) := by
      exact sub_eq_zero.mp ((signedSum_split hC hd).symm.trans hzero)
    have hgood : DIntegral D (reciprocalSum (C ∩ E)) := by
      rw [hsides]
      exact dIntegral_reciprocalSum (fun n hn => hFcop n (Finset.mem_inter.mp hn).2)
    rcases hcore.2.2 (C ∩ E) Finset.inter_subset_right hgood with he | he
    · have hf : C ∩ F = ∅ := by
        apply (reciprocalSum_eq_zero_iff
          (fun n hn => hFpos n (Finset.mem_inter.mp hn).2)).mp
        rw [← hsides, he, reciprocalSum_empty]
      exact Or.inl (by rw [subset_union_partition hC, he, hf, Finset.empty_union])
    · have hf : C ∩ F = F := by
        apply reciprocalSum_eq_of_subset Finset.inter_subset_right hFpos
        rw [← hsides, he, heq]
      exact Or.inr (by rw [subset_union_partition hC, he, hf])

theorem maxSize_attained (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ Primitive A ∧ A.card = maxSize N := by
  classical
  have hne : ((Finset.Icc 1 N).powerset.filter Primitive).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), primitive_empty⟩⟩
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨A, Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1,
    (Finset.mem_filter.mp hA).2, hcard.symm⟩

theorem fullAsymptotic_of_nearFullWitnesses (h : NearFullWitnesses) : FullAsymptotic := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h ((1 - a) / 2) (by linarith), eventually_ge_atTop (1 : ℕ)] with N hN hNpos
    obtain ⟨A, hA, hP, hcard⟩ := hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hle : (A.card : ℝ) ≤ maxSize N := by exact_mod_cast card_le_maxSize hA hP
    apply (lt_div_iff₀ hNp).mpr
    nlinarith
  · intro b hb
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hle : (maxSize N : ℝ) ≤ N := by exact_mod_cast maxSize_le N
    exact lt_of_le_of_lt ((div_le_one hNp).mpr hle) hb

theorem nearFullWitnesses_of_fullAsymptotic (h : FullAsymptotic) : NearFullWitnesses := by
  intro ε hε
  have hlower := (tendsto_order.mp h).1 (1 - ε) (by linarith)
  filter_upwards [hlower, eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  obtain ⟨A, hA, hP, hcard⟩ := maxSize_attained N
  refine ⟨A, hA, hP, ?_⟩
  rw [hcard]
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact le_of_lt ((lt_div_iff₀ hNp).mp hN)

theorem nearFullWitnesses_iff_fullAsymptotic : NearFullWitnesses ↔ FullAsymptotic := by
  exact ⟨fullAsymptotic_of_nearFullWitnesses, nearFullWitnesses_of_fullAsymptotic⟩

theorem primitive_iff_proper_subsets (A : Finset ℕ) : Primitive A ↔
    ∃ δ : ℕ → ℤˣ, signedSum A δ = 0 ∧
      ∀ C ⊂ A, C.Nonempty → signedSum C δ ≠ 0 := by
  constructor
  · rintro ⟨δ, htotal, hminimal⟩
    refine ⟨δ, htotal, ?_⟩
    intro C hC hne hzero
    rcases hminimal C (Finset.ssubset_iff_subset_ne.mp hC).1 hzero with he | he
    · exact hne.ne_empty he
    · exact (Finset.ssubset_iff_subset_ne.mp hC).2 he
  · rintro ⟨δ, htotal, hminimal⟩
    refine ⟨δ, htotal, ?_⟩
    intro C hCA hzero
    by_cases he : C = ∅
    · exact Or.inl he
    · by_cases hfull : C = A
      · exact Or.inr hfull
      · exact False.elim (hminimal C (Finset.ssubset_iff_subset_ne.mpr ⟨hCA, hfull⟩)
          (Finset.nonempty_iff_ne_empty.mpr he) hzero)

theorem maxSize_isGreatest (N : ℕ) : IsGreatest
    {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ Primitive A ∧ A.card = k}
    (maxSize N) := by
  refine ⟨maxSize_attained N, ?_⟩
  rintro k ⟨A, hA, hP, rfl⟩
  exact card_le_maxSize hA hP

noncomputable def coprimeDensity (D : ℕ) : ℝ := (D.totient : ℝ) / D

theorem coprimeDensity_pos {D : ℕ} (hD : 0 < D) : 0 < coprimeDensity D := by
  exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hD) (by exact_mod_cast hD)

theorem coprimeDensity_le_one {D : ℕ} (hD : 0 < D) : coprimeDensity D ≤ 1 := by
  exact (div_le_one (by exact_mod_cast hD : (0 : ℝ) < D)).mpr
    (by exact_mod_cast Nat.totient_le D)

/- The two propositions below specify the remaining major proof obligations.
They are explicit hypotheses in the reduction theorem, never added axioms. -/
def CoreAmplification : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ∃ D : ℕ, ∃ E : Finset ℕ, 0 < D ∧ Squarefree D ∧ MinimalCore D E ∧
      0 < reciprocalSum E ∧ 1 - 2 * δ ≤ coprimeDensity D ∧
      Real.log (1 / δ) ≤ (reciprocalSum E : ℝ)

def DenseExpansions : Prop :=
  ∀ D : ℕ, 0 < D → Squarefree D → ∀ r : ℚ, 0 < r → DIntegral D r →
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 N ∧
        (∀ n ∈ F, n.Coprime D) ∧ reciprocalSum F = r ∧
        (coprimeDensity D * (1 - Real.exp (-(r : ℝ) / coprimeDensity D)) - η) * N ≤
          (F.card : ℝ)

theorem nearFullWitnesses_of_inputs
    (hamp : CoreAmplification) (hdense : DenseExpansions) : NearFullWitnesses := by
  intro ε hε
  let δ : ℝ := min (ε / 8) (1 / 8)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδsmall : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  obtain ⟨D, E, hD, hDsf, hcore, hr, hρlower, hrlog⟩ := hamp δ hδ hδsmall
  have hρpos := coprimeDensity_pos hD
  have hρupper := coprimeDensity_le_one hD
  have hrR : (0 : ℝ) < reciprocalSum E := by exact_mod_cast hr
  have hrdiv : (reciprocalSum E : ℝ) ≤ (reciprocalSum E : ℝ) / coprimeDensity D := by
    apply (le_div_iff₀ hρpos).mpr
    nlinarith
  have hexp : Real.exp (-(reciprocalSum E : ℝ) / coprimeDensity D) ≤ δ := by
    calc
      _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hprod : (1 - 2 * δ) * (1 - δ) ≤
      coprimeDensity D * (1 - Real.exp (-(reciprocalSum E : ℝ) / coprimeDensity D)) := by
    calc
      _ ≤ coprimeDensity D * (1 - δ) :=
        mul_le_mul_of_nonneg_right hρlower (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hρpos.le
  have hcoeff : 1 - ε ≤
      coprimeDensity D * (1 - Real.exp (-(reciprocalSum E : ℝ) / coprimeDensity D)) - ε / 2 := by
    nlinarith [sq_nonneg δ]
  have hf := hdense D hD hDsf (reciprocalSum E) hr hcore.2.1 (ε / 2) (by linarith)
  filter_upwards [hf, eventually_ge_atTop (E.sup id)] with N hF hEN
  obtain ⟨F, hFsub, hFcop, hFeq, hFcard⟩ := hF
  have hEsub : E ⊆ Finset.Icc 1 N := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(hcore.1 n hn).1, (Finset.le_sup (f := fun q : ℕ => q) hn).trans hEN⟩
  refine ⟨E ∪ F, Finset.union_subset hEsub hFsub, ?_, ?_⟩
  · exact primitive_union_of_minimalCore hcore
      (fun n hn => (Finset.mem_Icc.mp (hFsub hn)).1) hFcop hFeq.symm
  · calc
      _ ≤ (coprimeDensity D * (1 - Real.exp (-(reciprocalSum E : ℝ) / coprimeDensity D)) - ε / 2) * N :=
        mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg N)
      _ ≤ (F.card : ℝ) := hFcard
      _ ≤ ((E ∪ F).card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.subset_union_right

theorem fullAsymptotic_of_inputs
    (hamp : CoreAmplification) (hdense : DenseExpansions) : FullAsymptotic := by
  exact fullAsymptotic_of_nearFullWitnesses (nearFullWitnesses_of_inputs hamp hdense)

theorem dIntegral_mul {D : ℕ} {r s : ℚ}
    (hr : DIntegral D r) (hs : DIntegral D s) : DIntegral D (r * s) := by
  exact Nat.Coprime.of_dvd_left (Rat.mul_den_dvd r s) (Nat.Coprime.mul_left hr hs)

theorem dIntegral_div_nat {D a b : ℕ} (hb : b.Coprime D) :
    DIntegral D ((a : ℚ) / b) := by
  rw [div_eq_mul_inv]
  exact dIntegral_mul (by simp [DIntegral]) (dIntegral_reciprocal hb)

theorem dvd_cleared_numerator {D p Q U : ℕ} {r : ℚ}
    (hpD : p ∣ D) (hpQ : p ∣ Q) (hr : DIntegral D r)
    (hclear : (Q : ℚ) * r = U) : p ∣ U := by
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_nz r
  have hrd : r * (r.den : ℚ) = (r.num : ℚ) :=
    (eq_div_iff hden).mp (Rat.num_div_den r).symm
  have hcrossQ : (Q : ℚ) * (r.num : ℚ) = (U : ℚ) * r.den := by
    rw [← hrd, ← mul_assoc, hclear]
  have hcrossZ : (Q : ℤ) * r.num = (U : ℤ) * (r.den : ℤ) := by exact_mod_cast hcrossQ
  have habs : Q * r.num.natAbs = U * r.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcrossZ
  have hprod : p ∣ U * r.den := by
    rw [← habs]
    exact dvd_mul_of_dvd_left hpQ _
  have hcop : p.Coprime r.den := (Nat.Coprime.of_dvd_right hpD hr).symm
  exact hcop.dvd_mul_right.mp hprod

theorem bounded_weight_zero {p B b a : ℕ}
    (hb : b ≤ B) (hB : B < p) (hcop : p.Coprime a)
    (hcong : a * b ≡ 0 [MOD p]) : b = 0 := by
  have hdiv : p ∣ b := hcop.dvd_mul_left.mp (Nat.modEq_zero_iff_dvd.mp hcong)
  exact Nat.eq_zero_of_dvd_of_lt hdiv (hb.trans_lt hB)

theorem bounded_weight_full {p B b a L : ℕ}
    (hb : b ≤ B) (hB : B < p) (hcop : p.Coprime a)
    (hfull : a * B + L ≡ 0 [MOD p])
    (hcong : a * b + L ≡ 0 [MOD p]) : b = B := by
  have hm : a * b ≡ a * B [MOD p] :=
    Nat.ModEq.add_right_cancel' L (hcong.trans hfull.symm)
  exact (Nat.ModEq.cancel_left_of_coprime hcop hm).eq_of_lt_of_lt (hb.trans_lt hB) hB

theorem nat_weight_sum_zero_iff {ι : Type*} {I : Finset ι} {w : ι → ℕ}
    (hpos : ∀ i ∈ I, 0 < w i) : (∑ i ∈ I, w i) = 0 ↔ I = ∅ := by
  constructor
  · intro hsum
    by_contra hne
    have hpositive : 0 < ∑ i ∈ I, w i :=
      Finset.sum_pos hpos (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  · rintro rfl
    simp

theorem nat_weight_sum_eq_of_subset {ι : Type*} {I J : Finset ι} {w : ι → ℕ}
    (hJI : J ⊆ I) (hpos : ∀ i ∈ I, 0 < w i)
    (hsum : (∑ i ∈ J, w i) = ∑ i ∈ I, w i) : J = I := by
  classical
  have hz : (∑ i ∈ I \ J, w i) = 0 := by
    have hs := Finset.sum_sdiff hJI (f := w)
    omega
  have hempty : I \ J = ∅ := (nat_weight_sum_zero_iff
    (fun i hi => hpos i (Finset.mem_sdiff.mp hi).1)).mp hz
  exact Finset.Subset.antisymm hJI (Finset.sdiff_eq_empty_iff_subset.mp hempty)

theorem coherent_group_choices {ι : Type*}
    (P : Finset ℕ) (I : Finset ι) (w : ι → ℕ)
    (J : ℕ → Finset ι) (a : ℕ → ℕ) (L h : ℕ)
    (hpos : ∀ i ∈ I, 0 < w i)
    (hJ : ∀ p ∈ P, J p ⊆ I)
    (hlarge : ∀ p ∈ P, (∑ i ∈ I, w i) < p)
    (hcop : ∀ p ∈ P, p.Coprime (a p))
    (hfull : ∀ p ∈ P, a p * (∑ i ∈ I, w i) + L ≡ 0 [MOD p])
    (hseen : ∀ p ∈ P, a p * (∑ i ∈ J p, w i) + h * L ≡ 0 [MOD p])
    (hbit : h ≤ 1) :
    (h = 0 ∧ ∀ p ∈ P, J p = ∅) ∨ (h = 1 ∧ ∀ p ∈ P, J p = I) := by
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with rfl | rfl
  · refine Or.inl ⟨rfl, ?_⟩
    intro p hp
    apply (nat_weight_sum_zero_iff (fun i hi => hpos i (hJ p hp hi))).mp
    apply bounded_weight_zero
      (Finset.sum_le_sum_of_subset_of_nonneg (hJ p hp) (fun _ _ _ => Nat.zero_le _))
      (hlarge p hp) (hcop p hp)
    simpa using hseen p hp
  · refine Or.inr ⟨rfl, ?_⟩
    intro p hp
    apply nat_weight_sum_eq_of_subset (hJ p hp) hpos
    apply bounded_weight_full
      (Finset.sum_le_sum_of_subset_of_nonneg (hJ p hp) (fun _ _ _ => Nat.zero_le _))
      (hlarge p hp) (hcop p hp) (hfull p hp)
    simpa using hseen p hp

theorem exists_cancel_residue (p a L : ℕ) (hp : 0 < p) (ha : a.Coprime p) :
    ∃ x : ℕ, a * x + L ≡ 0 [MOD p] := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let x : ZMod p := -(L : ZMod p) * (a : ZMod p)⁻¹
  refine ⟨x.val, (ZMod.natCast_eq_natCast_iff _ 0 p).mp ?_⟩
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, ZMod.natCast_zmod_val]
  calc
    (a : ZMod p) * x + L = -(L : ZMod p) * ((a : ZMod p) * (a : ZMod p)⁻¹) + L := by
      dsimp [x]
      ring
    _ = 0 := by rw [ZMod.coe_mul_inv_eq_one a ha]; simp

theorem exists_positive_crt
    (P : Finset ℕ) (hpos : ∀ p ∈ P, 0 < p)
    (hpair : Set.Pairwise (↑P) Nat.Coprime) (res : ℕ → ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∀ p ∈ P, t ≡ res p [MOD p] := by
  let x := Nat.chineseRemainderOfFinset res id P
    (fun p hp => Nat.ne_of_gt (hpos p hp)) hpair
  let D := ∏ p ∈ P, p
  have hDpos : 0 < D := Finset.prod_pos hpos
  refine ⟨x.val + D, by omega, ?_⟩
  intro p hp
  have hpD : p ∣ D := Finset.dvd_prod_of_mem (f := fun q : ℕ => q) hp
  simpa using (x.prop p hp).add (Nat.modEq_zero_iff_dvd.mpr hpD)

theorem exists_positive_cancelling_crt
    (P : Finset ℕ) (a : ℕ → ℕ) (L : ℕ)
    (hpos : ∀ p ∈ P, 0 < p)
    (hpair : Set.Pairwise (↑P) Nat.Coprime)
    (hcop : ∀ p ∈ P, (a p).Coprime p) :
    ∃ t : ℕ, 0 < t ∧ ∀ p ∈ P, a p * t + L ≡ 0 [MOD p] := by
  classical
  let res : ℕ → ℕ := fun p => if hp : p ∈ P then
    Classical.choose (exists_cancel_residue p (a p) L (hpos p hp) (hcop p hp)) else 0
  have hres : ∀ p ∈ P, a p * res p + L ≡ 0 [MOD p] := by
    intro p hp
    simp only [res, dite_eq_left hp]
    exact Classical.choose_spec (exists_cancel_residue p (a p) L (hpos p hp) (hcop p hp))
  obtain ⟨t, ht, htr⟩ := exists_positive_crt P hpos hpair res
  refine ⟨t, ht, ?_⟩
  intro p hp
  exact (((htr p hp).mul_left (a p)).add_right L).trans (hres p hp)

theorem primeProduct_div_eq_erase (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    {p : ℕ} (hp : p ∈ P) : (∏ q ∈ P, q) / p = ∏ q ∈ P.erase p, q := by
  rw [← Finset.mul_prod_erase P (fun q : ℕ => q) hp,
    Nat.mul_div_cancel_left _ (hprime p hp).pos]

theorem primeProduct_div_coprime (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    {p : ℕ} (hp : p ∈ P) : p.Coprime ((∏ q ∈ P, q) / p) := by
  rw [primeProduct_div_eq_erase P hprime hp]
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqp, hqP⟩ := Finset.mem_erase.mp hq
  exact (Nat.coprime_primes (hprime p hp) (hprime q hqP)).mpr hqp.symm

theorem group_denominator_injective (P : Finset ℕ) (K : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K < p) :
    Set.InjOn (fun z : ℕ × ℕ => z.1 * z.2) (↑(P ×ˢ Finset.Icc 1 K)) := by
  intro x hx y hy heq
  change x.1 * x.2 = y.1 * y.2 at heq
  obtain ⟨hxp, hxm⟩ := Finset.mem_product.mp hx
  obtain ⟨hyp, hym⟩ := Finset.mem_product.mp hy
  have hdiv : x.1 ∣ y.1 * y.2 := by
    rw [← heq]
    exact dvd_mul_right _ _
  have hpq : x.1 = y.1 := by
    rcases (hprime x.1 hxp).dvd_mul.mp hdiv with hdiv | hdiv
    · rcases (Nat.dvd_prime (hprime y.1 hyp)).mp hdiv with he | he
      · exact False.elim ((hprime x.1 hxp).ne_one he)
      · exact he
    · have hle := Nat.le_of_dvd (Finset.mem_Icc.mp hym).1 hdiv
      have := hlarge x.1 hxp
      have := (Finset.mem_Icc.mp hym).2
      omega
  apply Prod.ext hpq
  exact mul_left_cancel₀ (hprime y.1 hyp).ne_zero (by simpa [hpq] using heq)

def groupDenominators (P : Finset ℕ) (K : ℕ) : Finset ℕ :=
  (P ×ˢ Finset.Icc 1 K).image (fun z : ℕ × ℕ => z.1 * z.2)

def crtSupport (P : Finset ℕ) (K t : ℕ) : Finset ℕ :=
  insert ((∏ p ∈ P, p) * t) (groupDenominators P K)

theorem mem_groupDenominators_iff {P : Finset ℕ} {K n : ℕ} :
    n ∈ groupDenominators P K ↔
      ∃ p ∈ P, ∃ m ∈ Finset.Icc 1 K, p * m = n := by
  constructor
  · rintro hn
    obtain ⟨⟨p, m⟩, hz, heq⟩ := Finset.mem_image.mp hn
    exact ⟨p, (Finset.mem_product.mp hz).1, m, (Finset.mem_product.mp hz).2, heq⟩
  · rintro ⟨p, hp, m, hm, heq⟩
    exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr ⟨hp, hm⟩, heq⟩

theorem not_coprime_of_common_prime {n D p : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) (hpD : p ∣ D) : ¬n.Coprime D := by
  intro hcop
  have hg : p ∣ n.gcd D := Nat.dvd_gcd hpn hpD
  change n.gcd D = 1 at hcop
  rw [hcop] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

theorem groupDenominators_pos_notCoprime (P : Finset ℕ) (K : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    ∀ n ∈ groupDenominators P K, 0 < n ∧ ¬n.Coprime (∏ p ∈ P, p) := by
  intro n hn
  obtain ⟨p, hp, m, hm, rfl⟩ := mem_groupDenominators_iff.mp hn
  exact ⟨Nat.mul_pos (hprime p hp).pos (Finset.mem_Icc.mp hm).1,
    not_coprime_of_common_prime (hprime p hp) (dvd_mul_right p m)
      (Finset.dvd_prod_of_mem (f := fun q : ℕ => q) hp)⟩

theorem connector_not_groupDenominators (P : Finset ℕ) (K t : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K < p)
    (htwo : ∃ p ∈ P, ∃ q ∈ P, p ≠ q) :
    (∏ p ∈ P, p) * t ∉ groupDenominators P K := by
  intro hmem
  obtain ⟨p, hp, m, hm, heq⟩ := mem_groupDenominators_iff.mp hmem
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := htwo
  have hother : ∃ q ∈ P, q ≠ p := by
    by_cases he : p₀ = p
    · exact ⟨q₀, hq₀, fun hqp => hpq₀ (he.trans hqp.symm)⟩
    · exact ⟨p₀, hp₀, he⟩
  obtain ⟨q, hq, hqp⟩ := hother
  have hdiv : q ∣ p * m := by
    rw [heq]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (f := fun q : ℕ => q) hq) t
  rcases (hprime q hq).dvd_mul.mp hdiv with hdiv | hdiv
  · rcases (Nat.dvd_prime (hprime p hp)).mp hdiv with he | he
    · exact (hprime q hq).ne_one he
    · exact hqp he
  · have hle := Nat.le_of_dvd (Finset.mem_Icc.mp hm).1 hdiv
    have := hlarge q hq
    have := (Finset.mem_Icc.mp hm).2
    omega

theorem crtSupport_pos_notCoprime (P : Finset ℕ) (K t : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (ht : 0 < t)
    (htwo : ∃ p ∈ P, ∃ q ∈ P, p ≠ q) :
    ∀ n ∈ crtSupport P K t, 0 < n ∧ ¬n.Coprime (∏ p ∈ P, p) := by
  intro n hn
  rcases Finset.mem_insert.mp hn with rfl | hn
  · obtain ⟨p, hp, q, hq, hpq⟩ := htwo
    exact ⟨Nat.mul_pos (Finset.prod_pos (fun p hp => (hprime p hp).pos)) ht,
      not_coprime_of_common_prime (hprime p hp)
        (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (f := fun q : ℕ => q) hp) t)
        (Finset.dvd_prod_of_mem (f := fun q : ℕ => q) hp)⟩
  · exact groupDenominators_pos_notCoprime P K hprime n hn

theorem reciprocalSum_groupDenominators (P : Finset ℕ) (K : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K < p) :
    reciprocalSum (groupDenominators P K) =
      reciprocalSum (Finset.Icc 1 K) * reciprocalSum P := by
  unfold reciprocalSum groupDenominators
  rw [Finset.sum_image (group_denominator_injective P K hprime hlarge), Finset.sum_product]
  simp_rw [Nat.cast_mul, mul_inv_rev, ← Finset.sum_mul]
  rw [← Finset.mul_sum]

theorem reciprocalSum_crtSupport (P : Finset ℕ) (K t : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K < p)
    (htwo : ∃ p ∈ P, ∃ q ∈ P, p ≠ q) :
    reciprocalSum (crtSupport P K t) =
      reciprocalSum (Finset.Icc 1 K) * reciprocalSum P + (((∏ p ∈ P, p) * t : ℕ) : ℚ)⁻¹ := by
  change (∑ n ∈ insert ((∏ p ∈ P, p) * t) (groupDenominators P K), (n : ℚ)⁻¹) = _
  rw [Finset.sum_insert (connector_not_groupDenominators P K t hprime hlarge htwo)]
  change (((∏ p ∈ P, p) * t : ℕ) : ℚ)⁻¹ + reciprocalSum (groupDenominators P K) = _
  rw [reciprocalSum_groupDenominators P K hprime hlarge, add_comm]

def localChoices (C : Finset ℕ) (p K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter (fun m => p * m ∈ C)

def localWeight (C : Finset ℕ) (p K L : ℕ) : ℕ :=
  ∑ m ∈ localChoices C p K, L / m

def connectorBit (P : Finset ℕ) (t : ℕ) (C : Finset ℕ) : ℕ :=
  if (∏ p ∈ P, p) * t ∈ C then 1 else 0

def coreNumerator (P : Finset ℕ) (K L t : ℕ) (C : Finset ℕ) : ℕ :=
  t * (∑ p ∈ P, ((∏ q ∈ P, q) / p) * localWeight C p K L) + connectorBit P t C * L

theorem reciprocalSum_subset_indicator {C E : Finset ℕ} (hC : C ⊆ E) :
    reciprocalSum C = ∑ n ∈ E, if n ∈ C then (n : ℚ)⁻¹ else 0 := by
  have hf : E.filter (fun n => n ∈ C) = C := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun hn => hn.2, fun hn => ⟨hC hn, hn⟩⟩
  unfold reciprocalSum
  rw [← Finset.sum_filter, hf]

theorem clear_group_term {D p m L t : ℕ}
    (hp : p ∣ D) (hm : m ∣ L) (hp0 : 0 < p) (hm0 : 0 < m) :
    ((D * t * L : ℕ) : ℚ) * (((p * m : ℕ) : ℚ)⁻¹) =
      ((t * (D / p) * (L / m) : ℕ) : ℚ) := by
  have hfac : t * (D / p) * (L / m) * (p * m) = D * t * L := by
    calc
      _ = ((D / p) * p) * t * ((L / m) * m) := by ring
      _ = _ := by rw [Nat.div_mul_cancel hp, Nat.div_mul_cancel hm]
  have hpm : ((p * m : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (Nat.ne_of_gt hp0) (Nat.ne_of_gt hm0))
  rw [← div_eq_mul_inv]
  apply (div_eq_iff hpm).mpr
  exact_mod_cast hfac.symm

theorem clear_connector_term {D t L : ℕ} (hD : 0 < D) (ht : 0 < t) :
    ((D * t * L : ℕ) : ℚ) * (((D * t : ℕ) : ℚ)⁻¹) = (L : ℚ) := by
  have hDt : ((D * t : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (Nat.ne_of_gt hD) (Nat.ne_of_gt ht))
  rw [Nat.cast_mul (D * t) L]
  calc
    ((D * t : ℕ) : ℚ) * L * (((D * t : ℕ) : ℚ)⁻¹) =
        (((D * t : ℕ) : ℚ) * (((D * t : ℕ) : ℚ)⁻¹)) * L := by ring
    _ = _ := by rw [mul_inv_cancel₀ hDt, one_mul]

theorem clear_local_group (P : Finset ℕ) (K L t : ℕ) (C : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hdiv : ∀ m ∈ Finset.Icc 1 K, m ∣ L)
    {p : ℕ} (hp : p ∈ P) :
    (((∏ q ∈ P, q) * t * L : ℕ) : ℚ) *
        (∑ m ∈ Finset.Icc 1 K, if p * m ∈ C then (((p * m : ℕ) : ℚ)⁻¹) else 0) =
      (t : ℚ) * (((∏ q ∈ P, q) / p : ℕ) : ℚ) * (localWeight C p K L : ℚ) := by
  unfold localWeight localChoices
  rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hmem : p * m ∈ C
  · simp only [ite_eq_left hmem]
    simpa only [Nat.cast_mul, mul_assoc] using clear_group_term
      (Finset.dvd_prod_of_mem (f := fun q : ℕ => q) hp) (hdiv m hm)
      (hprime p hp).pos (Finset.mem_Icc.mp hm).1 (t := t)
  · simp [hmem]

theorem clear_crtSupport_subset (P : Finset ℕ) (K L t : ℕ) (C : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K < p)
    (htwo : ∃ p ∈ P, ∃ q ∈ P, p ≠ q) (ht : 0 < t)
    (hdiv : ∀ m ∈ Finset.Icc 1 K, m ∣ L) (hC : C ⊆ crtSupport P K t) :
    (((∏ p ∈ P, p) * t * L : ℕ) : ℚ) * reciprocalSum C =
      (coreNumerator P K L t C : ℚ) := by
  have hsum := reciprocalSum_subset_indicator hC
  unfold crtSupport at hsum
  rw [Finset.sum_insert (connector_not_groupDenominators P K t hprime hlarge htwo),
    groupDenominators, Finset.sum_image (group_denominator_injective P K hprime hlarge),
    Finset.sum_product] at hsum
  have hconn : (((∏ p ∈ P, p) * t * L : ℕ) : ℚ) *
      (if (∏ p ∈ P, p) * t ∈ C then ((((∏ p ∈ P, p) * t : ℕ) : ℚ)⁻¹) else 0) =
      (connectorBit P t C : ℚ) * L := by
    by_cases hc : (∏ p ∈ P, p) * t ∈ C
    · simp only [connectorBit, ite_eq_left hc, Nat.cast_one, one_mul]
      exact clear_connector_term (Finset.prod_pos (fun p hp => (hprime p hp).pos)) ht
    · simp [connectorBit, hc]
  have hgroups : (((∏ p ∈ P, p) * t * L : ℕ) : ℚ) *
      (∑ p ∈ P, ∑ m ∈ Finset.Icc 1 K, if p * m ∈ C then (((p * m : ℕ) : ℚ)⁻¹) else 0) =
      (t : ℚ) * ∑ p ∈ P, (((∏ q ∈ P, q) / p : ℕ) : ℚ) * (localWeight C p K L : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simpa only [mul_assoc] using clear_local_group P K L t C hprime hdiv hp
  rw [hsum, mul_add, hconn, hgroups]
  simp only [coreNumerator, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  ring

theorem sum_modEq_single (P : Finset ℕ) (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ P)
    (hzero : ∀ q ∈ P, q ≠ p → p ∣ f q) : (∑ q ∈ P, f q) ≡ f p [MOD p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [Nat.cast_sum]
  apply Finset.sum_eq_single p
  · intro q hq hqp
    exact (ZMod.natCast_eq_zero_iff (f q) p).mpr (hzero q hq hqp)
  · intro hnot
    exact False.elim (hnot hp)

theorem coreNumerator_modEq (P : Finset ℕ) (K L t : ℕ) (C : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p ∈ P) :
    coreNumerator P K L t C ≡
      (t * ((∏ q ∈ P, q) / p)) * localWeight C p K L + connectorBit P t C * L [MOD p] := by
  have hs := sum_modEq_single P
    (fun q => ((∏ v ∈ P, v) / q) * localWeight C q K L) hp (by
      intro q hq hqp
      apply dvd_mul_of_dvd_left
      rw [primeProduct_div_eq_erase P hprime hq]
      exact Finset.dvd_prod_of_mem (f := fun v : ℕ => v) (Finset.mem_erase.mpr ⟨hqp.symm, hp⟩))
  simpa only [coreNumerator, Nat.mul_assoc] using (hs.mul_left t).add_right (connectorBit P t C * L)

theorem core_subset_dichotomy (P : Finset ℕ) (K t : ℕ) (C : Finset ℕ)
    (hC : C ⊆ crtSupport P K t)
    (hchoices : (connectorBit P t C = 0 ∧ ∀ p ∈ P, localChoices C p K = ∅) ∨
      (connectorBit P t C = 1 ∧ ∀ p ∈ P, localChoices C p K = Finset.Icc 1 K)) :
    C = ∅ ∨ C = crtSupport P K t := by
  rcases hchoices with ⟨hbit, hJ⟩ | ⟨hbit, hJ⟩
  · have hconn : (∏ p ∈ P, p) * t ∉ C := by
      intro hc
      simp [connectorBit, hc] at hbit
    refine Or.inl (Finset.Subset.antisymm ?_ (Finset.empty_subset C))
    intro n hn
    exfalso
    rcases Finset.mem_insert.mp (hC hn) with he | he
    · exact hconn (he ▸ hn)
    · obtain ⟨p, hp, m, hm, heq⟩ := mem_groupDenominators_iff.mp he
      have hmJ : m ∈ localChoices C p K := Finset.mem_filter.mpr ⟨hm, by rwa [heq]⟩
      rw [hJ p hp] at hmJ
      exact Finset.notMem_empty _ hmJ
  · have hconn : (∏ p ∈ P, p) * t ∈ C := by
      by_contra hc
      simp [connectorBit, hc] at hbit
    refine Or.inr (Finset.Subset.antisymm hC ?_)
    intro n hn
    rcases Finset.mem_insert.mp hn with he | he
    · exact he.symm ▸ hconn
    · obtain ⟨p, hp, m, hm, heq⟩ := mem_groupDenominators_iff.mp he
      have hmJ : m ∈ localChoices C p K := by rw [hJ p hp]; exact hm
      exact heq ▸ (Finset.mem_filter.mp hmJ).2

theorem crtSupport_subset_rigidity (P : Finset ℕ) (K L t : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K < p)
    (htwo : ∃ p ∈ P, ∃ q ∈ P, p ≠ q) (ht : 0 < t) (hL : 0 < L)
    (hdiv : ∀ m ∈ Finset.Icc 1 K, m ∣ L)
    (hB : ∀ p ∈ P, (∑ m ∈ Finset.Icc 1 K, L / m) < p)
    (hcop : ∀ p ∈ P, p.Coprime (t * ((∏ q ∈ P, q) / p)))
    (hfull : ∀ p ∈ P, (t * ((∏ q ∈ P, q) / p)) * (∑ m ∈ Finset.Icc 1 K, L / m) + L ≡ 0 [MOD p])
    (C : Finset ℕ) (hC : C ⊆ crtSupport P K t)
    (hint : DIntegral (∏ p ∈ P, p) (reciprocalSum C)) : C = ∅ ∨ C = crtSupport P K t := by
  have hseen : ∀ p ∈ P,
      (t * ((∏ q ∈ P, q) / p)) * localWeight C p K L + connectorBit P t C * L ≡ 0 [MOD p] := by
    intro p hp
    have hpD : p ∣ ∏ q ∈ P, q := Finset.dvd_prod_of_mem (f := fun q : ℕ => q) hp
    have hpu : p ∣ coreNumerator P K L t C := dvd_cleared_numerator hpD
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpD t) L) hint
      (clear_crtSupport_subset P K L t C hprime hlarge htwo ht hdiv hC)
    exact (coreNumerator_modEq P K L t C hprime hp).symm.trans (Nat.modEq_zero_iff_dvd.mpr hpu)
  apply core_subset_dichotomy P K t C hC
  apply coherent_group_choices P (Finset.Icc 1 K) (fun m => L / m)
    (fun p => localChoices C p K) (fun p => t * ((∏ q ∈ P, q) / p)) L (connectorBit P t C)
  · intro m hm
    exact Nat.div_pos (Nat.le_of_dvd hL (hdiv m hm)) (Finset.mem_Icc.mp hm).1
  · intro p hp
    exact Finset.filter_subset _ _
  · exact hB
  · exact hcop
  · exact hfull
  · exact hseen
  · by_cases hc : (∏ p ∈ P, p) * t ∈ C <;> simp [connectorBit, hc]

theorem primeProduct_dvd_of_all (P : Finset ℕ) (U : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, p ∣ U) : (∏ p ∈ P, p) ∣ U := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
      rw [Finset.prod_insert hp]
      have hcop : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr (by
        intro q hq
        apply (Nat.coprime_primes (hprime p (Finset.mem_insert_self p P))
          (hprime q (Finset.mem_insert_of_mem hq))).mpr
        intro he
        exact hp (he.symm ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd (hdiv p (Finset.mem_insert_self p P))
        (ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdiv q (Finset.mem_insert_of_mem hq)))

theorem primeProduct_squarefree (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
      have hcop : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr (by
        intro q hq
        apply (Nat.coprime_primes (hprime p (Finset.mem_insert_self p P))
          (hprime q (Finset.mem_insert_of_mem hq))).mpr
        intro he
        exact hp (he.symm ▸ hq))
      rw [Finset.prod_insert hp, Nat.squarefree_mul hcop]
      exact ⟨(hprime p (Finset.mem_insert_self p P)).squarefree,
        ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))⟩

theorem localChoices_crtSupport (P : Finset ℕ) (K t : ℕ) {p : ℕ} (hp : p ∈ P) :
    localChoices (crtSupport P K t) p K = Finset.Icc 1 K := by
  ext m
  simp only [localChoices, Finset.mem_filter]
  constructor
  · exact fun hm => hm.1
  · intro hm
    exact ⟨hm, Finset.mem_insert_of_mem
      (mem_groupDenominators_iff.mpr ⟨p, hp, m, hm, rfl⟩)⟩

theorem coreNumerator_full_dvd (P : Finset ℕ) (K L t : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hfull : ∀ p ∈ P, (t * ((∏ q ∈ P, q) / p)) * (∑ m ∈ Finset.Icc 1 K, L / m) + L ≡ 0 [MOD p]) :
    (∏ p ∈ P, p) ∣ coreNumerator P K L t (crtSupport P K t) := by
  apply primeProduct_dvd_of_all P _ hprime
  intro p hp
  apply Nat.modEq_zero_iff_dvd.mp
  apply (coreNumerator_modEq P K L t (crtSupport P K t) hprime hp).trans
  have hbit : connectorBit P t (crtSupport P K t) = 1 := by simp [connectorBit, crtSupport]
  simpa only [localWeight, localChoices_crtSupport P K t hp, hbit, one_mul] using hfull p hp

theorem cancelling_parameter_coprime (P : Finset ℕ) (B L t : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hL : 0 < L) (hLp : ∀ p ∈ P, L < p)
    (hfull : ∀ p ∈ P, (t * ((∏ q ∈ P, q) / p)) * B + L ≡ 0 [MOD p]) :
    t.Coprime (∏ p ∈ P, p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  apply Nat.Coprime.symm
  apply (hprime p hp).coprime_iff_not_dvd.mpr
  intro hpt
  have hz : (t * ((∏ q ∈ P, q) / p)) * B ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpt _) _)
  have hh : (t * ((∏ q ∈ P, q) / p)) * B + L ≡ L [MOD p] := by
    simpa using hz.add_right L
  have hLd : p ∣ L := Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (hfull p hp))
  exact (not_le_of_gt (hLp p hp)) (Nat.le_of_dvd hL hLd)

theorem small_common_multiple_coprime (P : Finset ℕ) (L : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hL : 0 < L) (hLp : ∀ p ∈ P, L < p) :
    L.Coprime (∏ p ∈ P, p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  apply Nat.Coprime.symm
  apply (hprime p hp).coprime_iff_not_dvd.mpr
  exact fun hdiv => (not_le_of_gt (hLp p hp)) (Nat.le_of_dvd hL hdiv)

theorem reciprocalSum_crtSupport_dIntegral (P : Finset ℕ) (K L t : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K < p)
    (htwo : ∃ p ∈ P, ∃ q ∈ P, p ≠ q) (ht : 0 < t) (hL : 0 < L)
    (hLp : ∀ p ∈ P, L < p) (hdiv : ∀ m ∈ Finset.Icc 1 K, m ∣ L)
    (hfull : ∀ p ∈ P, (t * ((∏ q ∈ P, q) / p)) * (∑ m ∈ Finset.Icc 1 K, L / m) + L ≡ 0 [MOD p]) :
    DIntegral (∏ p ∈ P, p) (reciprocalSum (crtSupport P K t)) := by
  let D := ∏ p ∈ P, p
  have hD : 0 < D := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have htL : ((t * L : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.ne_of_gt ht) (Nat.ne_of_gt hL)
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
  obtain ⟨u, hu⟩ := coreNumerator_full_dvd P K L t hprime hfull
  have hclear := clear_crtSupport_subset P K L t (crtSupport P K t)
    hprime hlarge htwo ht hdiv Finset.Subset.rfl
  have heq : reciprocalSum (crtSupport P K t) = (u : ℚ) / ((t * L : ℕ) : ℚ) := by
    apply (eq_div_iff htL).mpr
    apply mul_left_cancel₀ hDq
    calc
      (D : ℚ) * (reciprocalSum (crtSupport P K t) * ((t * L : ℕ) : ℚ)) =
          (((∏ p ∈ P, p) * t * L : ℕ) : ℚ) * reciprocalSum (crtSupport P K t) := by
        simp only [Nat.cast_mul, D]
        ring
      _ = (coreNumerator P K L t (crtSupport P K t) : ℚ) := hclear
      _ = (D : ℚ) * (u : ℚ) := by exact_mod_cast hu
  rw [heq]
  exact dIntegral_div_nat (Nat.Coprime.mul_left
    (cancelling_parameter_coprime P _ L t hprime hL hLp hfull)
    (small_common_multiple_coprime P L hprime hL hLp))

theorem totalWeight_ge_K (K L : ℕ) (hL : 0 < L)
    (hdiv : ∀ m ∈ Finset.Icc 1 K, m ∣ L) : K ≤ ∑ m ∈ Finset.Icc 1 K, L / m := by
  calc
    K = ∑ m ∈ Finset.Icc 1 K, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun m hm =>
      Nat.div_pos (Nat.le_of_dvd hL (hdiv m hm)) (Finset.mem_Icc.mp hm).1)

theorem totalWeight_ge_L (K L : ℕ) (hK : 0 < K) : L ≤ ∑ m ∈ Finset.Icc 1 K, L / m := by
  have h1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  simpa using Finset.single_le_sum (fun m _ => Nat.zero_le (L / m)) h1

theorem exists_crt_minimalCore (P : Finset ℕ) (K L : ℕ)
    (hK : 0 < K) (hL : 0 < L) (hdiv : ∀ m ∈ Finset.Icc 1 K, m ∣ L)
    (hprime : ∀ p ∈ P, p.Prime) (htwo : ∃ p ∈ P, ∃ q ∈ P, p ≠ q)
    (hB : ∀ p ∈ P, (∑ m ∈ Finset.Icc 1 K, L / m) < p) :
    ∃ t : ℕ, 0 < t ∧ MinimalCore (∏ p ∈ P, p) (crtSupport P K t) ∧
      reciprocalSum (crtSupport P K t) =
        reciprocalSum (Finset.Icc 1 K) * reciprocalSum P + (((∏ p ∈ P, p) * t : ℕ) : ℚ)⁻¹ := by
  let B := ∑ m ∈ Finset.Icc 1 K, L / m
  have hLB : L ≤ B := totalWeight_ge_L K L hK
  have hBpos : 0 < B := hL.trans_le hLB
  have hKB : K ≤ B := totalWeight_ge_K K L hL hdiv
  have hlarge : ∀ p ∈ P, K < p := fun p hp => hKB.trans_lt (hB p hp)
  have hLp : ∀ p ∈ P, L < p := fun p hp => hLB.trans_lt (hB p hp)
  have hpair : Set.Pairwise (↑P) Nat.Coprime := fun p hp q hq hpq =>
    (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  have hcoeff : ∀ p ∈ P, (B * ((∏ q ∈ P, q) / p)).Coprime p := by
    intro p hp
    have hpB : p.Coprime B := (hprime p hp).coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt (hB p hp)) (Nat.le_of_dvd hBpos hd))
    exact (Nat.Coprime.mul_right hpB (primeProduct_div_coprime P hprime hp)).symm
  obtain ⟨t, ht, hcancel⟩ := exists_positive_cancelling_crt P
    (fun p => B * ((∏ q ∈ P, q) / p)) L (fun p hp => (hprime p hp).pos) hpair hcoeff
  have hfull : ∀ p ∈ P,
      (t * ((∏ q ∈ P, q) / p)) * (∑ m ∈ Finset.Icc 1 K, L / m) + L ≡ 0 [MOD p] := by
    intro p hp
    simpa only [B, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcancel p hp
  have htCop := cancelling_parameter_coprime P B L t hprime hL hLp hfull
  have hcop : ∀ p ∈ P, p.Coprime (t * ((∏ q ∈ P, q) / p)) := by
    intro p hp
    have hpt : p.Coprime t := (Nat.Coprime.of_dvd_right
      (Finset.dvd_prod_of_mem (f := fun q : ℕ => q) hp) htCop).symm
    exact Nat.Coprime.mul_right hpt (primeProduct_div_coprime P hprime hp)
  refine ⟨t, ht, ?_, reciprocalSum_crtSupport P K t hprime hlarge htwo⟩
  exact ⟨crtSupport_pos_notCoprime P K t hprime ht htwo,
    reciprocalSum_crtSupport_dIntegral P K L t hprime hlarge htwo ht hL hLp hdiv hfull,
    fun C hC hint => crtSupport_subset_rigidity P K L t hprime hlarge htwo ht hL hdiv
      hB hcop hfull C hC hint⟩

theorem reciprocalSum_real (A : Finset ℕ) :
    (reciprocalSum A : ℝ) = ∑ n ∈ A, (1 : ℝ) / n := by
  simp [reciprocalSum, one_div]

theorem reciprocalSum_nonneg (A : Finset ℕ) : 0 ≤ reciprocalSum A := by
  exact Finset.sum_nonneg (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))

theorem reciprocalSum_Icc_real (K : ℕ) :
    (reciprocalSum (Finset.Icc 1 K) : ℝ) =
      ∑ i ∈ Finset.range K, (1 / (i + 1) : ℝ) := by
  rw [reciprocalSum_real]
  apply Finset.sum_bij (fun n _ => n - 1)
  · intro n hn
    apply Finset.mem_range.mpr
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    omega
  · intro n hn m hm hnm
    have := (Finset.mem_Icc.mp hn).1
    have := (Finset.mem_Icc.mp hm).1
    omega
  · intro j hj
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
    have := Finset.mem_range.mp hj
    omega
  · intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn1
    rw [hc]

theorem exists_large_harmonic (T : ℝ) :
    ∃ K : ℕ, 0 < K ∧ T ≤ (reciprocalSum (Finset.Icc 1 K) : ℝ) := by
  have ht : Tendsto (fun K : ℕ => (reciprocalSum (Finset.Icc 1 K) : ℝ)) atTop atTop := by
    simpa only [reciprocalSum_Icc_real] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨K, hT, hK⟩ := ((ht.eventually (eventually_ge_atTop T)).and (eventually_ge_atTop (1 : ℕ))).exists
  exact ⟨K, hK, hT⟩

theorem exists_subset_sum_window {ι : Type*} (S : Finset ι) (w : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : ∀ i ∈ S, w i < δ) (htotal : δ ≤ ∑ i ∈ S, w i) :
    ∃ P : Finset ι, P ⊆ S ∧ δ ≤ (∑ i ∈ P, w i) ∧ (∑ i ∈ P, w i) < 2 * δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at htotal; linarith
  | @insert i S hi ih =>
      by_cases hS : δ ≤ ∑ j ∈ S, w j
      · obtain ⟨P, hP, hl, hu⟩ := ih (fun j hj => hsmall j (Finset.mem_insert_of_mem hj)) hS
        exact ⟨P, hP.trans (Finset.subset_insert i S), hl, hu⟩
      · refine ⟨insert i S, Finset.Subset.rfl, htotal, ?_⟩
        rw [Finset.sum_insert hi]
        have hiδ := hsmall i (Finset.mem_insert_self i S)
        linarith

theorem one_sub_sum_le_prod {ι : Type*} (P : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ P, 0 ≤ w i ∧ w i ≤ 1) :
    1 - (∑ i ∈ P, w i) ≤ ∏ i ∈ P, (1 - w i) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have hiw := hw i (Finset.mem_insert_self i P)
      have hPw := fun j hj => hw j (Finset.mem_insert_of_mem hj)
      have hsum : 0 ≤ ∑ j ∈ P, w j := Finset.sum_nonneg (fun j hj => (hPw j hj).1)
      have hs := mul_le_mul_of_nonneg_left (ih hPw) (sub_nonneg.mpr hiw.2)
      nlinarith [mul_nonneg hiw.1 hsum]

theorem coprimeDensity_primeProduct (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    coprimeDensity (∏ p ∈ P, p) = ∏ p ∈ P, (1 - (1 : ℝ) / p) := by
  induction P using Finset.induction_on with
  | empty => simp [coprimeDensity]
  | @insert p P hp ih =>
      have hprimeP := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
      have hpprime := hprime p (Finset.mem_insert_self p P)
      have hcop : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr (by
        intro q hq
        apply (Nat.coprime_primes hpprime (hprimeP q hq)).mpr
        intro he
        exact hp (he.symm ▸ hq))
      have hpq : (p : ℝ) ≠ 0 := by exact_mod_cast hpprime.ne_zero
      have hratio : coprimeDensity p = 1 - (1 : ℝ) / p := by
        unfold coprimeDensity
        rw [Nat.totient_prime hpprime, Nat.cast_sub hpprime.one_lt.le,
          Nat.cast_one, sub_div, div_self hpq]
      calc
        coprimeDensity (∏ q ∈ insert p P, q) = coprimeDensity p * coprimeDensity (∏ q ∈ P, q) := by
          simp only [coprimeDensity, Finset.prod_insert hp, Nat.totient_mul hcop,
            Nat.cast_mul, mul_div_mul_comm]
        _ = (1 - (1 : ℝ) / p) * ∏ q ∈ P, (1 - (1 : ℝ) / q) := by rw [hratio, ih hprimeP]
        _ = _ := (Finset.prod_insert (f := fun q : ℕ => 1 - (1 : ℝ) / q) hp).symm

theorem coprimeDensity_primeProduct_lower (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    1 - (∑ p ∈ P, (1 : ℝ) / p) ≤ coprimeDensity (∏ p ∈ P, p) := by
  rw [coprimeDensity_primeProduct P hprime]
  apply one_sub_sum_le_prod
  intro p hp
  have hppos : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
  exact ⟨div_nonneg zero_le_one hppos.le,
    (div_le_one hppos).mpr (by exact_mod_cast (hprime p hp).one_lt.le)⟩

theorem exists_prime_packet (B : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 4) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ p ∈ P, B < p) ∧
      (∃ p ∈ P, ∃ q ∈ P, p ≠ q) ∧
      δ ≤ (∑ p ∈ P, (1 : ℝ) / p) ∧ (∑ p ∈ P, (1 : ℝ) / p) < 2 * δ := by
  let k := max (B + 1) (⌈1 / δ⌉₊ + 1)
  let S := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1
  have hkp : ∀ p ∈ S, k ≤ p := by
    intro p hp
    have hnot := (Finset.mem_sdiff.mp hp).2
    simpa [Nat.primesBelow, hSprime p hp] using hnot
  have hsmall : ∀ p ∈ S, (1 : ℝ) / p < δ := by
    intro p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast (hSprime p hp).pos
    have hkceil : ⌈1 / δ⌉₊ + 1 ≤ k := le_max_right _ _
    have hceilp : ⌈1 / δ⌉₊ < p := by have := hkp p hp; omega
    have hthreshold : 1 / δ < (p : ℝ) :=
      (Nat.le_ceil (1 / δ)).trans_lt (by exact_mod_cast hceilp)
    have hmul : 1 < (p : ℝ) * δ := (div_lt_iff₀ hδ).mp hthreshold
    exact (div_lt_iff₀ hppos).mpr (by nlinarith)
  have htotal : δ ≤ ∑ p ∈ S, (1 : ℝ) / p :=
    (by linarith : δ ≤ (1 : ℝ) / 2).trans (one_half_le_sum_primes_ge_one_div k)
  obtain ⟨P, hPS, hlower, hupper⟩ := exists_subset_sum_window S (fun p => (1 : ℝ) / p)
    δ hδ hsmall htotal
  have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    have hpositive := hδ.trans_le hlower
    simp [he] at hpositive)
  obtain ⟨p, hp⟩ := hPne
  have hother : ∃ q ∈ P, q ≠ p := by
    by_contra hnot
    have hsub : P ⊆ {p} := by
      intro q hq
      apply Finset.mem_singleton.mpr
      by_contra hqp
      exact hnot ⟨q, hq, hqp⟩
    have heq : P = {p} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hp)
    have hl : δ ≤ (1 : ℝ) / p := by simpa [heq] using hlower
    exact (not_le_of_gt (hsmall p (hPS hp))) hl
  obtain ⟨q, hq, hqp⟩ := hother
  refine ⟨P, fun p hp => hSprime p (hPS hp), ?_, ⟨p, hp, q, hq, hqp.symm⟩, hlower, hupper⟩
  intro p hp
  have hkB : B + 1 ≤ k := le_max_left _ _
  have := hkp p (hPS hp)
  omega

theorem coreAmplification_proved : CoreAmplification := by
  intro δ hδ hδsmall
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith))
  obtain ⟨K, hK, hHK⟩ := exists_large_harmonic (Real.log (1 / δ) / δ)
  -- Any common multiple works in the CRT argument; the factorial avoids
  -- additional least-common-multiple bookkeeping.
  let L := K.factorial
  have hL : 0 < L := Nat.factorial_pos K
  have hdiv : ∀ m ∈ Finset.Icc 1 K, m ∣ L := fun m hm =>
    Nat.dvd_factorial (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  let B := ∑ m ∈ Finset.Icc 1 K, L / m
  obtain ⟨P, hprime, hlargeB, htwo, hsumlower, hsumupper⟩ := exists_prime_packet B δ hδ hδsmall
  obtain ⟨t, ht, hcore, hmass⟩ := exists_crt_minimalCore P K L hK hL hdiv hprime htwo hlargeB
  let D := ∏ p ∈ P, p
  let E := crtSupport P K t
  have hHnonneg : (0 : ℝ) ≤ reciprocalSum (Finset.Icc 1 K) := by
    exact_mod_cast reciprocalSum_nonneg (Finset.Icc 1 K)
  have hmassR := congrArg (fun r : ℚ => (r : ℝ)) hmass
  push_cast at hmassR
  rw [reciprocalSum_real P] at hmassR
  have hterm : (0 : ℝ) ≤ (((∏ p ∈ P, p) * t : ℕ) : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmasslower : (reciprocalSum (Finset.Icc 1 K) : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) ≤
      (reciprocalSum E : ℝ) := by
    calc
      _ ≤ (reciprocalSum (Finset.Icc 1 K) : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) +
          (((∏ p ∈ P, p) * t : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right hterm
      _ = _ := by simpa only [Nat.cast_mul, Nat.cast_prod, E] using hmassR.symm
  have hRlog : Real.log (1 / δ) ≤ (reciprocalSum E : ℝ) :=
    ((div_le_iff₀ hδ).mp hHK).trans
      ((mul_le_mul_of_nonneg_left hsumlower hHnonneg).trans hmasslower)
  have hρlower : 1 - 2 * δ ≤ coprimeDensity D := by
    have hρ := coprimeDensity_primeProduct_lower P hprime
    change 1 - 2 * δ ≤ coprimeDensity (∏ p ∈ P, p)
    linarith
  exact ⟨D, E, Finset.prod_pos (fun p hp => (hprime p hp).pos),
    primeProduct_squarefree P hprime, hcore,
    by exact_mod_cast hlog.trans_le hRlog, hρlower, hRlog⟩

theorem fullAsymptotic_of_denseExpansions (hdense : DenseExpansions) : FullAsymptotic := by
  exact fullAsymptotic_of_inputs coreAmplification_proved hdense

theorem card_le_N_mul_reciprocalSum {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) : (A.card : ℝ) ≤ N * (reciprocalSum A : ℝ) := by
  calc
    (A.card : ℝ) = ∑ n ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ A, (N : ℝ) * ((1 : ℝ) / n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp (hA hn)).1
      have hnupper : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp (hA hn)).2
      simpa only [mul_one_div] using (one_le_div hnpos).mpr hnupper
    _ = _ := by rw [reciprocalSum_real, Finset.mul_sum]

theorem complement_expansion {N : ℕ} {W G : Finset ℕ} {r : ℚ}
    (hW : W ⊆ Finset.Icc 1 N) (hG : G ⊆ W)
    (hsum : reciprocalSum G = reciprocalSum W - r) :
    reciprocalSum (W \ G) = r ∧
      (W.card : ℝ) - N * (reciprocalSum G : ℝ) ≤ ((W \ G).card : ℝ) := by
  constructor
  · have hs := Finset.sum_sdiff hG (f := fun n : ℕ => (n : ℚ)⁻¹)
    change reciprocalSum (W \ G) + reciprocalSum G = reciprocalSum W at hs
    linarith
  · have hGc := card_le_N_mul_reciprocalSum (hG.trans hW)
    have hcards : (W \ G).card + G.card = W.card := by
      simpa using (Finset.sum_sdiff hG (f := fun _ : ℕ => (1 : ℕ)))
    have hcardsR : ((W \ G).card : ℝ) + G.card = W.card := by exact_mod_cast hcards
    linarith

def WindowDenseExpansions : Prop :=
  ∀ D : ℕ, 0 < D → Squarefree D → ∀ r : ℚ, 0 < r → DIntegral D r →
    ∀ κ : ℝ, 0 < κ → κ < min ((r : ℝ) / 2) (1 / 2) →
      ∀ θ : ℝ, 0 < θ → ∀ᶠ N : ℕ in atTop,
        ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 N ∧
          (∀ n ∈ F, n.Coprime D) ∧ reciprocalSum F = r ∧
          (coprimeDensity D * (1 - Real.exp (-((r : ℝ) + κ) / coprimeDensity D)) - κ - θ) * N ≤
            (F.card : ℝ)

theorem denseExpansions_of_window (hwindow : WindowDenseExpansions) : DenseExpansions := by
  intro D hD hDsf r hr hint η hη
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let κ := min (η / 4) (min ((r : ℝ) / 4) (1 / 4))
  have hκ : 0 < κ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hκη : κ ≤ η / 4 := min_le_left _ _
  have hκr : κ ≤ (r : ℝ) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hκsmall : κ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hκrange : κ < min ((r : ℝ) / 2) (1 / 2) := lt_min (by linarith) (by linarith)
  have hρpos := coprimeDensity_pos hD
  have hnegative : -((r : ℝ) + κ) / coprimeDensity D ≤ -(r : ℝ) / coprimeDensity D :=
    div_le_div_of_nonneg_right (by linarith) hρpos.le
  have hexp := Real.exp_le_exp.mpr hnegative
  have hγ : coprimeDensity D * (1 - Real.exp (-(r : ℝ) / coprimeDensity D)) ≤
      coprimeDensity D * (1 - Real.exp (-((r : ℝ) + κ) / coprimeDensity D)) :=
    mul_le_mul_of_nonneg_left (by linarith) hρpos.le
  have hcoeff : coprimeDensity D * (1 - Real.exp (-(r : ℝ) / coprimeDensity D)) - η ≤
      coprimeDensity D * (1 - Real.exp (-((r : ℝ) + κ) / coprimeDensity D)) - κ - η / 4 := by
    linarith
  filter_upwards [hwindow D hD hDsf r hr hint κ hκ hκrange (η / 4) (by linarith)] with N hN
  obtain ⟨F, hF, hcop, hsum, hcard⟩ := hN
  exact ⟨F, hF, hcop, hsum,
    (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg N)).trans hcard⟩

theorem fullAsymptotic_of_windowDenseExpansions (hwindow : WindowDenseExpansions) : FullAsymptotic := by
  exact fullAsymptotic_of_denseExpansions (denseExpansions_of_window hwindow)

/-! Finite Fourier foundations for the remaining analytic input. -/

noncomputable def selectionWeight {ι : Type*} (A : Finset ι) (p : ι → ℝ) (B : Finset ι) : ℝ := by
  classical
  exact (∏ i ∈ B, p i) * ∏ i ∈ A \ B, (1 - p i)

theorem selectionWeight_nonneg {ι : Type*} (A : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) {B : Finset ι} (hB : B ⊆ A) :
    0 ≤ selectionWeight A p B := by
  classical
  exact mul_nonneg (Finset.prod_nonneg (fun i hi => (hp i (hB hi)).1))
    (Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (Finset.mem_sdiff.mp hi).1).2))

theorem selectionWeight_sum {ι : Type*} (A : Finset ι) (p : ι → ℝ) :
    (∑ B ∈ A.powerset, selectionWeight A p B) = 1 := by
  classical
  unfold selectionWeight
  rw [← Finset.prod_add]
  simp

theorem selectionWeight_cast {ι : Type*} [DecidableEq ι] (A : Finset ι) (p : ι → ℝ) (B : Finset ι) :
    (selectionWeight A p B : ℂ) =
      (∏ i ∈ B, (p i : ℂ)) * ∏ i ∈ A \ B, (1 - (p i : ℂ)) := by
  classical
  unfold selectionWeight
  push_cast
  congr 1
  apply Finset.prod_congr
  · ext i
    simp
  · intro i hi
    rfl

theorem character_orthogonality {Q : ℕ} [NeZero Q] (t : ZMod Q) :
    (∑ h : ZMod Q, ZMod.stdAddChar (t * h)) = if t = 0 then (Q : ℂ) else 0 := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [ite_eq_right ht]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q ht)

theorem character_finset_sum {ι : Type*} {Q : ℕ} [NeZero Q]
    (B : Finset ι) (w : ι → ZMod Q) (h : ZMod Q) :
    ZMod.stdAddChar (h * ∑ i ∈ B, w i) = ∏ i ∈ B, ZMod.stdAddChar (h * w i) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
      rw [Finset.sum_insert hi, mul_add, AddChar.map_add_eq_mul, ih, Finset.prod_insert hi]

theorem weighted_characteristic {ι : Type*} {Q : ℕ} [NeZero Q]
    (A : Finset ι) (p : ι → ℝ) (w : ι → ZMod Q) (h : ZMod Q) :
    (∑ B ∈ A.powerset, (selectionWeight A p B : ℂ) *
      ZMod.stdAddChar (h * ∑ i ∈ B, w i)) =
      ∏ i ∈ A, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * ZMod.stdAddChar (h * w i)) := by
  classical
  symm
  calc
    _ = ∏ i ∈ A, ((p i : ℂ) * ZMod.stdAddChar (h * w i) + (1 - (p i : ℂ))) := by
      apply Finset.prod_congr rfl
      intro i hi
      push_cast
      ring
    _ = ∑ B ∈ A.powerset,
        (∏ i ∈ B, (p i : ℂ) * ZMod.stdAddChar (h * w i)) *
          ∏ i ∈ A \ B, (1 - (p i : ℂ)) := Finset.prod_add _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [Finset.prod_mul_distrib, selectionWeight_cast, character_finset_sum]
      ring

theorem weighted_fourier_identity {ι : Type*} {Q : ℕ} [NeZero Q]
    (A : Finset ι) (p : ι → ℝ) (w : ι → ZMod Q) (a : ZMod Q) :
    (∑ h : ZMod Q, ZMod.stdAddChar (-(h * a)) *
      ∏ i ∈ A, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * ZMod.stdAddChar (h * w i))) =
      (Q : ℂ) * ((∑ B ∈ A.powerset,
        if (∑ i ∈ B, w i) = a then selectionWeight A p B else 0 : ℝ) : ℂ) := by
  classical
  calc
    _ = ∑ h : ZMod Q, ∑ B ∈ A.powerset,
        (selectionWeight A p B : ℂ) * ZMod.stdAddChar (((∑ i ∈ B, w i) - a) * h) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [← weighted_characteristic, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      rw [show ((∑ i ∈ B, w i) - a) * h = -(h * a) + h * (∑ i ∈ B, w i) by ring,
        AddChar.map_add_eq_mul]
      ring
    _ = ∑ B ∈ A.powerset, (selectionWeight A p B : ℂ) *
        ∑ h : ZMod Q, ZMod.stdAddChar (((∑ i ∈ B, w i) - a) * h) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B hB
      rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [character_orthogonality, sub_eq_zero]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      by_cases he : (∑ i ∈ B, w i) = a <;> simp [he, mul_comm]

theorem bernoulli_norm_sq (p : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * z‖ ^ 2 =
      1 - 2 * p * (1 - p) * (1 - z.re) := by
  have hnorm : ‖z‖ ^ 2 = 1 := by rw [hz]; norm_num
  have hzsq : z.re * z.re + z.im * z.im = 1 := by
    simpa only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] using hnorm
  calc
    _ = (1 - p) ^ 2 + p ^ 2 * (z.re * z.re + z.im * z.im) +
        2 * p * (1 - p) * z.re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add, add_zero, sub_zero]
      ring
    _ = _ := by rw [hzsq]; ring

theorem bernoulli_norm_le_one (p : ℝ) (z : ℂ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz : ‖z‖ = 1) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * z‖ ≤ 1 := by
  calc
    _ ≤ ‖((1 - p : ℝ) : ℂ)‖ + ‖(p : ℂ) * z‖ := norm_add_le _ _
    _ = (1 - p) + p := by
      rw [norm_mul, hz]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0,
        abs_of_nonneg (sub_nonneg.mpr hp1), mul_one]
    _ = _ := by ring

theorem cosine_phase_bound {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.cos (2 * Real.pi * x) ≤ 1 - 8 * x ^ 2 := by
  have harg : |2 * Real.pi * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  calc
    _ ≤ 1 - 2 / Real.pi ^ 2 * (2 * Real.pi * x) ^ 2 :=
      Real.cos_le_one_sub_mul_cos_sq harg
    _ = _ := by field_simp [Real.pi_ne_zero]; ring

theorem bernoulli_norm_contraction (p x : ℝ) (z : ℂ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz : ‖z‖ = 1)
    (hre : z.re ≤ 1 - 8 * x ^ 2) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * z‖ ≤ 1 - 8 * p * (1 - p) * x ^ 2 := by
  let T := 8 * p * (1 - p) * x ^ 2
  have ha : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hscaled := mul_le_mul_of_nonneg_left hre (by nlinarith : 0 ≤ 2 * p * (1 - p))
  have hsq : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * z‖ ^ 2 ≤ 1 - 2 * T := by
    rw [bernoulli_norm_sq p z hz]
    dsimp [T]
    nlinarith only [hscaled]
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hright : 0 ≤ 1 - T := by
    nlinarith only [hsq, sq_nonneg ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * z‖]
  have hsquares : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * z‖ ^ 2 ≤ (1 - T) ^ 2 := by
    nlinarith only [hsq, sq_nonneg T]
  exact (sq_le_sq₀ (norm_nonneg _) hright).mp hsquares

theorem bernoulli_phase_contraction (p x : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : |x| ≤ 1 / 2) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)‖ ≤
      1 - 8 * p * (1 - p) * x ^ 2 := by
  apply bernoulli_norm_contraction p x _ hp0 hp1
  · rw [Complex.norm_exp]
    simp
  · simpa [Complex.exp_re] using cosine_phase_bound hx

theorem bernoulli_phase_norm_le_exp (p x : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : |x| ≤ 1 / 2) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)‖ ≤
      Real.exp (-(8 * p * (1 - p) * x ^ 2)) := by
  exact (bernoulli_phase_contraction p x hp0 hp1 hx).trans
    (Real.one_sub_le_exp_neg (8 * p * (1 - p) * x ^ 2))

theorem norm_prod_le_exp_neg_sum {ι : Type*} (A : Finset ι)
    (f : ι → ℂ) (c : ι → ℝ) (h : ∀ i ∈ A, ‖f i‖ ≤ Real.exp (-(c i))) :
    ‖∏ i ∈ A, f i‖ ≤ Real.exp (-(∑ i ∈ A, c i)) := by
  calc
    _ = ∏ i ∈ A, ‖f i‖ := norm_prod _ _
    _ ≤ ∏ i ∈ A, Real.exp (-(c i)) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg (f i)) h
    _ = _ := by rw [← Real.exp_sum, Finset.sum_neg_distrib]

theorem exists_subset_of_positive_fourier {ι : Type*} {Q : ℕ} [NeZero Q]
    (A : Finset ι) (p : ι → ℝ) (w : ι → ZMod Q) (a : ZMod Q)
    (hpositive : 0 < (∑ h : ZMod Q, ZMod.stdAddChar (-(h * a)) *
      ∏ i ∈ A, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * ZMod.stdAddChar (h * w i))).re) :
    ∃ B ⊆ A, (∑ i ∈ B, w i) = a := by
  classical
  by_contra hnone
  have hmass : (∑ B ∈ A.powerset,
      if (∑ i ∈ B, w i) = a then selectionWeight A p B else 0 : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro B hB
    apply ite_eq_right
    intro heq
    exact hnone ⟨B, Finset.mem_powerset.mp hB, heq⟩
  rw [weighted_fourier_identity, hmass] at hpositive
  simp at hpositive

noncomputable def selectionMass {ι : Type*} (A : Finset ι) (p : ι → ℝ)
    (event : Finset ι → Prop) : ℝ := by
  classical
  exact ∑ B ∈ A.powerset, if event B then selectionWeight A p B else 0

theorem selectionMass_mono {ι : Type*} (A : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) (E F : Finset ι → Prop)
    (hEF : ∀ B ⊆ A, E B → F B) : selectionMass A p E ≤ selectionMass A p F := by
  classical
  apply Finset.sum_le_sum
  intro B hB
  have hw := selectionWeight_nonneg A p hp (Finset.mem_powerset.mp hB)
  by_cases he : E B
  · simp only [ite_eq_left he, ite_eq_left (hEF B (Finset.mem_powerset.mp hB) he)]
    exact le_rfl
  · by_cases hf : F B <;> simp [he, hf, hw]

theorem clear_reciprocalSum {A : Finset ℕ} {Q : ℕ}
    (hdiv : ∀ n ∈ A, n ∣ Q) :
    (Q : ℚ) * reciprocalSum A = ((∑ n ∈ A, Q / n : ℕ) : ℚ) := by
  unfold reciprocalSum
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Rat.natCast_div Q n (hdiv n hn), div_eq_mul_inv]

theorem integer_difference_of_residue {Q x : ℕ} [NeZero Q] {B : Finset ℕ}
    (hdiv : ∀ n ∈ B, n ∣ Q)
    (hresidue : (∑ n ∈ B, ((Q / n : ℕ) : ZMod Q)) = (x : ZMod Q)) :
    ∃ z : ℤ, reciprocalSum B - (x : ℚ) / Q = (z : ℚ) := by
  let U := ∑ n ∈ B, Q / n
  have hres : (U : ZMod Q) = (x : ZMod Q) := by
    simpa only [U, Nat.cast_sum] using hresidue
  have hd : (Q : ℤ) ∣ (x : ℤ) - (U : ℤ) :=
    Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff U x Q).mp hres)
  obtain ⟨k, hk⟩ := hd
  refine ⟨-k, ?_⟩
  have hQ : (Q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hclear := clear_reciprocalSum hdiv
  have hr : reciprocalSum B = (U : ℚ) / Q :=
    (eq_div_iff hQ).mpr (by simpa only [mul_comm, U] using hclear)
  have hcross : (x : ℚ) - (U : ℚ) = (Q : ℚ) * (k : ℚ) := by exact_mod_cast hk
  rw [hr, ← sub_div]
  apply (div_eq_iff hQ).mpr
  push_cast
  nlinarith only [hcross]

theorem rational_eq_of_integer_difference {a b : ℚ}
    (hint : ∃ z : ℤ, a - b = (z : ℚ))
    (hclose : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
  obtain ⟨z, hz⟩ := hint
  have hzR : (a : ℝ) - (b : ℝ) = (z : ℝ) := by exact_mod_cast hz
  rw [hzR] at hclose
  have hlow : (-1 : ℤ) < z := by exact_mod_cast (abs_lt.mp hclose).1
  have hhigh : z < 1 := by exact_mod_cast (abs_lt.mp hclose).2
  have hz0 : z = 0 := by omega
  rw [hz0, Int.cast_zero] at hz
  exact sub_eq_zero.mp hz

theorem exact_reciprocalSum_of_residue_and_close {Q x : ℕ} [NeZero Q] {B : Finset ℕ}
    (hdiv : ∀ n ∈ B, n ∣ Q)
    (hresidue : (∑ n ∈ B, ((Q / n : ℕ) : ZMod Q)) = (x : ZMod Q))
    (hclose : |(reciprocalSum B : ℝ) - (x : ℝ) / Q| < 1) :
    reciprocalSum B = (x : ℚ) / Q := by
  apply rational_eq_of_integer_difference (integer_difference_of_residue hdiv hresidue)
  simpa only [Rat.cast_div, Rat.cast_natCast] using hclose

theorem exact_subset_of_modular_mass_gt_far_mass {Q x : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ)
    (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1) (hdiv : ∀ n ∈ A, n ∣ Q)
    (hgap : selectionMass A p (fun B => 1 ≤ |(reciprocalSum B : ℝ) - (x : ℝ) / Q|) <
      selectionMass A p (fun B => (∑ n ∈ B, ((Q / n : ℕ) : ZMod Q)) = (x : ZMod Q))) :
    ∃ B ⊆ A, reciprocalSum B = (x : ℚ) / Q := by
  classical
  by_contra hnone
  have hle := selectionMass_mono A p hp
    (fun B => (∑ n ∈ B, ((Q / n : ℕ) : ZMod Q)) = (x : ZMod Q))
    (fun B => 1 ≤ |(reciprocalSum B : ℝ) - (x : ℝ) / Q|) (by
      intro B hBA hres
      by_contra hfar
      exact hnone ⟨B, hBA, exact_reciprocalSum_of_residue_and_close
        (fun n hn => hdiv n (hBA hn)) hres (lt_of_not_ge hfar)⟩)
  exact (not_lt_of_ge hle) hgap

theorem weighted_fourier_real_identity {ι : Type*} {Q : ℕ} [NeZero Q]
    (A : Finset ι) (p : ι → ℝ) (w : ι → ZMod Q) (a : ZMod Q) :
    (∑ h : ZMod Q, ZMod.stdAddChar (-(h * a)) *
      ∏ i ∈ A, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * ZMod.stdAddChar (h * w i))).re =
      (Q : ℝ) * selectionMass A p (fun B => (∑ i ∈ B, w i) = a) := by
  rw [weighted_fourier_identity]
  rw [show (Q : ℂ) = ((Q : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  unfold selectionMass
  apply Finset.sum_congr rfl
  intro B hB
  by_cases he : (∑ i ∈ B, w i) = a <;> simp [he]

theorem exact_subset_of_fourier_and_tail {Q x : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ)
    (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1) (hdiv : ∀ n ∈ A, n ∣ Q) (α : ℝ)
    (hFourier : α ≤ (∑ h : ZMod Q, ZMod.stdAddChar (-(h * (x : ZMod Q))) *
      ∏ n ∈ A, (((1 - p n : ℝ) : ℂ) + (p n : ℂ) *
        ZMod.stdAddChar (h * ((Q / n : ℕ) : ZMod Q)))).re)
    (hTail : selectionMass A p (fun B => 1 ≤ |(reciprocalSum B : ℝ) - (x : ℝ) / Q|) <
      α / (Q : ℝ)) : ∃ B ⊆ A, reciprocalSum B = (x : ℚ) / Q := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hbound : α / (Q : ℝ) ≤
      selectionMass A p (fun B => (∑ n ∈ B, ((Q / n : ℕ) : ZMod Q)) = (x : ZMod Q)) := by
    apply (div_le_iff₀ hQ).mpr
    simpa only [weighted_fourier_real_identity, mul_comm] using hFourier
  exact exact_subset_of_modular_mass_gt_far_mass A p hp hdiv (hTail.trans_le hbound)

theorem real_exp_le_quadratic {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hu
  linarith [le_abs_self (Real.exp u - 1 - u)]

theorem centered_bernoulli_exp_le (p s : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : |s| ≤ 1) :
    (1 - p) * Real.exp (-p * s) + p * Real.exp ((1 - p) * s) ≤
      Real.exp (s ^ 2 / 4) := by
  have harg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : |a * s| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact (mul_le_mul_of_nonneg_right ha1 (abs_nonneg s)).trans (by simpa using hs)
  have hfirst : |-p * s| ≤ 1 := by simpa only [neg_mul, abs_neg] using harg p hp0 hp1
  have hsecond := harg (1 - p) (sub_nonneg.mpr hp1) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (real_exp_le_quadratic hfirst) (sub_nonneg.mpr hp1)
  have h2 := mul_le_mul_of_nonneg_left (real_exp_le_quadratic hsecond) hp0
  have hvar : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * p - 1)]
  calc
    _ ≤ 1 + p * (1 - p) * s ^ 2 := by nlinarith only [h1, h2]
    _ ≤ 1 + s ^ 2 / 4 := by nlinarith [mul_le_mul_of_nonneg_right hvar (sq_nonneg s)]
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (s ^ 2 / 4)

theorem weighted_laplace_identity {ι : Type*}
    (A : Finset ι) (p u : ι → ℝ) :
    (∑ B ∈ A.powerset, selectionWeight A p B * Real.exp (∑ i ∈ B, u i)) =
      ∏ i ∈ A, ((1 - p i) + p i * Real.exp (u i)) := by
  classical
  symm
  calc
    _ = ∏ i ∈ A, (p i * Real.exp (u i) + (1 - p i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      ring
    _ = ∑ B ∈ A.powerset,
        (∏ i ∈ B, p i * Real.exp (u i)) * ∏ i ∈ A \ B, (1 - p i) := Finset.prod_add _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B hB
      unfold selectionWeight
      rw [Finset.prod_mul_distrib, Real.exp_sum]
      ring

noncomputable def centeredLaplace {ι : Type*} (A : Finset ι) (p v : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ B ∈ A.powerset, selectionWeight A p B *
    Real.exp (t * ((∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i))

theorem centeredLaplace_product {ι : Type*} (A : Finset ι) (p v : ι → ℝ) (t : ℝ) :
    centeredLaplace A p v t =
      ∏ i ∈ A, ((1 - p i) * Real.exp (-t * p i * v i) +
        p i * Real.exp (t * (1 - p i) * v i)) := by
  classical
  have hterm (B : Finset ι) :
      Real.exp (t * ((∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i)) =
        Real.exp (-t * ∑ i ∈ A, p i * v i) * Real.exp (∑ i ∈ B, t * v i) := by
    rw [← Real.exp_add, ← Finset.mul_sum]
    congr 1
    ring
  have hmu : -t * (∑ i ∈ A, p i * v i) = ∑ i ∈ A, -t * p i * v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold centeredLaplace
  simp_rw [hterm]
  calc
    _ = Real.exp (-t * ∑ i ∈ A, p i * v i) *
        ∑ B ∈ A.powerset, selectionWeight A p B * Real.exp (∑ i ∈ B, t * v i) := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      ring
    _ = _ := by
      rw [weighted_laplace_identity, hmu, Real.exp_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have he : Real.exp (-t * p i * v i) * Real.exp (t * v i) =
          Real.exp (t * (1 - p i) * v i) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = (1 - p i) * Real.exp (-t * p i * v i) +
            p i * (Real.exp (-t * p i * v i) * Real.exp (t * v i)) := by ring
        _ = _ := by rw [he]

theorem centeredLaplace_le_exp {ι : Type*} (A : Finset ι) (p v : ι → ℝ) (t : ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) (hsmall : ∀ i ∈ A, |t * v i| ≤ 1) :
    centeredLaplace A p v t ≤ Real.exp ((t ^ 2 / 4) * ∑ i ∈ A, (v i) ^ 2) := by
  rw [centeredLaplace_product]
  calc
    _ ≤ ∏ i ∈ A, Real.exp ((t * v i) ^ 2 / 4) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp i hi).2) (Real.exp_pos _).le)
          (mul_nonneg (hp i hi).1 (Real.exp_pos _).le)
      · intro i hi
        have hfirst : -p i * (t * v i) = -t * p i * v i := by ring
        have hsecond : (1 - p i) * (t * v i) = t * (1 - p i) * v i := by ring
        simpa only [hfirst, hsecond] using centered_bernoulli_exp_le (p i) (t * v i)
          (hp i hi).1 (hp i hi).2 (hsmall i hi)
    _ = _ := by
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem selectionMass_union_le {ι : Type*} (A : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) (E F : Finset ι → Prop) :
    selectionMass A p (fun B => E B ∨ F B) ≤ selectionMass A p E + selectionMass A p F := by
  classical
  unfold selectionMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro B hB
  have hw := selectionWeight_nonneg A p hp (Finset.mem_powerset.mp hB)
  by_cases he : E B <;> by_cases hf : F B <;> simp [he, hf]
  linarith

theorem selectionMass_chernoff {ι : Type*} (A : Finset ι) (p v : ι → ℝ) (t ε : ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) (ht : 0 ≤ t) :
    selectionMass A p (fun B => ε ≤ (∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i) ≤
      Real.exp (-t * ε) * centeredLaplace A p v t := by
  classical
  unfold selectionMass centeredLaplace
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro B hB
  have hw := selectionWeight_nonneg A p hp (Finset.mem_powerset.mp hB)
  by_cases he : ε ≤ (∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i
  · rw [ite_eq_left he]
    have hpos : 0 ≤ -t * ε + t * ((∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i) := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr he)]
    have hExp : 1 ≤ Real.exp (-t * ε) *
        Real.exp (t * ((∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i)) := by
      rw [← Real.exp_add]
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hpos
    have hh := mul_le_mul_of_nonneg_left hExp hw
    simpa only [mul_one, mul_assoc, mul_left_comm, mul_comm] using hh
  · rw [ite_eq_right he]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hw (Real.exp_pos _).le)

theorem centeredLaplace_uniform {ι : Type*} (A : Finset ι) (p v : ι → ℝ) (M N : ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) (hM : 0 < M) (hN : 0 < N)
    (hMN : M ≤ N) (hcard : (A.card : ℝ) ≤ N) (hv : ∀ i ∈ A, |v i| ≤ 1 / M) :
    centeredLaplace A p v (M ^ 2 / N) ≤ Real.exp ((M ^ 2 / N) / 4) := by
  let t := M ^ 2 / N
  have ht : 0 ≤ t := div_nonneg (sq_nonneg M) hN.le
  have hsmall : ∀ i ∈ A, |t * v i| ≤ 1 := by
    intro i hi
    rw [abs_mul, abs_of_nonneg ht]
    calc
      _ ≤ t * (1 / M) := mul_le_mul_of_nonneg_left (hv i hi) ht
      _ = M / N := by dsimp [t]; field_simp [hM.ne', hN.ne']
      _ ≤ 1 := (div_le_one hN).mpr hMN
  have hsquares : (∑ i ∈ A, (v i) ^ 2) ≤ N * (1 / M) ^ 2 := by
    calc
      _ ≤ ∑ i ∈ A, (1 / M) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hsq := (sq_le_sq₀ (abs_nonneg (v i)) (div_nonneg zero_le_one hM.le)).mpr (hv i hi)
        simpa only [sq_abs] using hsq
      _ = (A.card : ℝ) * (1 / M) ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hconst : (t ^ 2 / 4) * (N * (1 / M) ^ 2) = t / 4 := by
    dsimp [t]
    field_simp [hM.ne', hN.ne']
  calc
    _ ≤ Real.exp ((t ^ 2 / 4) * ∑ i ∈ A, (v i) ^ 2) :=
      centeredLaplace_le_exp A p v t hp hsmall
    _ ≤ Real.exp ((t ^ 2 / 4) * (N * (1 / M) ^ 2)) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hsquares (by positivity))
    _ = _ := by rw [hconst]

theorem selectionMass_upper_uniform {ι : Type*} (A : Finset ι) (p v : ι → ℝ) (M N : ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) (hM : 0 < M) (hN : 0 < N)
    (hMN : M ≤ N) (hcard : (A.card : ℝ) ≤ N) (hv : ∀ i ∈ A, |v i| ≤ 1 / M) :
    selectionMass A p (fun B => 1 ≤ (∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i) ≤
      Real.exp (-(M ^ 2 / N) / 2) := by
  let t := M ^ 2 / N
  have ht : 0 ≤ t := div_nonneg (sq_nonneg M) hN.le
  have hMGF := centeredLaplace_uniform A p v M N hp hM hN hMN hcard hv
  calc
    _ ≤ Real.exp (-t * 1) * centeredLaplace A p v t := selectionMass_chernoff A p v t 1 hp ht
    _ ≤ Real.exp (-t) * Real.exp (t / 4) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hMGF (Real.exp_pos (-t)).le
    _ = Real.exp (-t + t / 4) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem selectionMass_abs_uniform {ι : Type*} (A : Finset ι) (p v : ι → ℝ) (M N : ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) (hM : 0 < M) (hN : 0 < N)
    (hMN : M ≤ N) (hcard : (A.card : ℝ) ≤ N) (hv : ∀ i ∈ A, |v i| ≤ 1 / M) :
    selectionMass A p (fun B => 1 ≤ |(∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i|) ≤
      2 * Real.exp (-(M ^ 2 / N) / 2) := by
  have hneg (B : Finset ι) :
      (∑ i ∈ B, -(v i)) - (∑ i ∈ A, p i * -(v i)) =
        -((∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have hUpper := selectionMass_upper_uniform A p v M N hp hM hN hMN hcard hv
  have hLower : selectionMass A p
      (fun B => 1 ≤ -((∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i)) ≤
        Real.exp (-(M ^ 2 / N) / 2) := by
    simpa only [hneg] using selectionMass_upper_uniform A p (fun i => -(v i)) M N
      hp hM hN hMN hcard (fun i hi => by simpa only [abs_neg] using hv i hi)
  have hcontain := selectionMass_mono A p hp
    (fun B => 1 ≤ |(∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i|)
    (fun B => (1 ≤ (∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i) ∨
      (1 ≤ -((∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i))) (by
      intro B hBA hfar
      rcases le_total 0 ((∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i) with hpos | hnonpos
      · exact Or.inl (by rwa [abs_of_nonneg hpos] at hfar)
      · exact Or.inr (by rwa [abs_of_nonpos hnonpos] at hfar))
  calc
    _ ≤ selectionMass A p (fun B => 1 ≤ (∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i) +
        selectionMass A p (fun B => 1 ≤ -((∑ i ∈ B, v i) - ∑ i ∈ A, p i * v i)) :=
      hcontain.trans (selectionMass_union_le A p hp _ _)
    _ ≤ Real.exp (-(M ^ 2 / N) / 2) + Real.exp (-(M ^ 2 / N) / 2) := add_le_add hUpper hLower
    _ = _ := by ring

theorem reciprocal_selection_tail {N Q x : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ) (M : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hMN : M ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (hmin : ∀ n ∈ A, M ≤ (n : ℝ))
    (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1)
    (hExpected : (∑ n ∈ A, p n / n) = (x : ℝ) / Q) :
    selectionMass A p (fun B => 1 ≤ |(reciprocalSum B : ℝ) - (x : ℝ) / Q|) ≤
      2 * Real.exp (-(M ^ 2 / N) / 2) := by
  have hcard : (A.card : ℝ) ≤ N := by
    exact_mod_cast (show A.card ≤ N by simpa using Finset.card_le_card hA)
  have hv : ∀ n ∈ A, |(1 : ℝ) / n| ≤ 1 / M := by
    intro n hn
    have hnpos : (0 : ℝ) < n := hM.trans_le (hmin n hn)
    rw [abs_of_nonneg (div_nonneg zero_le_one hnpos.le)]
    exact (div_le_div_iff₀ hnpos hM).mpr (by simpa using hmin n hn)
  have htail := selectionMass_abs_uniform A p (fun n => (1 : ℝ) / n) M (N : ℝ)
    hp hM (by exact_mod_cast hN) hMN hcard hv
  simpa only [← reciprocalSum_real, mul_one_div, hExpected] using htail

noncomputable def fourierValue {ι : Type*} {Q : ℕ} [NeZero Q]
    (A : Finset ι) (p : ι → ℝ) (w : ι → ZMod Q) (a : ZMod Q) : ℂ :=
  ∑ h : ZMod Q, ZMod.stdAddChar (-(h * a)) *
    ∏ i ∈ A, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * ZMod.stdAddChar (h * w i))

theorem exact_subset_of_fourier_interval {N Q x : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ) (M : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hMN : M ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (hmin : ∀ n ∈ A, M ≤ (n : ℝ))
    (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1) (hdiv : ∀ n ∈ A, n ∣ Q)
    (hExpected : (∑ n ∈ A, p n / n) = (x : ℝ) / Q)
    (hFourier : (1 : ℝ) / 2 ≤
      (fourierValue A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q)).re)
    (hQgrowth : (Q : ℝ) ≤ Real.exp ((M ^ 2 / N) / 4))
    (hlarge : Real.log 4 < (M ^ 2 / N) / 4) :
    ∃ B ⊆ A, reciprocalSum B = (x : ℚ) / Q := by
  let a := M ^ 2 / (N : ℝ)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hsmallExp : Real.exp (-a / 4) < 1 / 4 := by
    calc
      _ < Real.exp (-Real.log 4) := Real.exp_lt_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
  have hTailSmall : 2 * Real.exp (-a / 2) < ((1 : ℝ) / 2) / Q := by
    apply (lt_div_iff₀ hQpos).mpr
    calc
      _ ≤ (2 * Real.exp (-a / 2)) * Real.exp (a / 4) :=
        mul_le_mul_of_nonneg_left hQgrowth (by positivity)
      _ = 2 * Real.exp (-a / 4) := by
        rw [mul_assoc, ← Real.exp_add, show -a / 2 + a / 4 = -a / 4 by ring]
      _ < _ := by linarith
  apply exact_subset_of_fourier_and_tail A p hp hdiv (1 / 2) hFourier
  exact (reciprocal_selection_tail A p M hN hM hMN hA hmin hp hExpected).trans_lt hTailSmall

theorem complex_exp_quadratic_remainder (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ Real.exp 1 * ‖z‖ ^ 3 := by
  have hpoly : (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) = 1 + z + z ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ]
  calc
    _ = ‖Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)‖ := by rw [hpoly]
    _ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
    _ ≤ ‖z‖ ^ 3 * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (by positivity)
    _ = _ := mul_comm _ _

noncomputable def centeredBernoulli (p θ : ℝ) : ℂ :=
  ((1 - p : ℝ) : ℂ) * Complex.exp ((-p * θ : ℝ) * Complex.I) +
    (p : ℂ) * Complex.exp (((1 - p) * θ : ℝ) * Complex.I)

theorem norm_imaginary (u : ℝ) : ‖(u : ℂ) * Complex.I‖ = |u| := by
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem centeredBernoulli_quadratic_remainder (p θ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : |θ| ≤ 1) :
    ‖centeredBernoulli p θ - ((1 - p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      Real.exp 1 * |θ| ^ 3 := by
  let z₁ : ℂ := (-p * θ : ℝ) * Complex.I
  let z₂ : ℂ := ((1 - p) * θ : ℝ) * Complex.I
  have hn₁ : ‖z₁‖ ≤ |θ| := by
    rw [norm_imaginary, abs_mul, abs_neg, abs_of_nonneg hp0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp1 (abs_nonneg θ)
  have hn₂ : ‖z₂‖ ≤ |θ| := by
    rw [norm_imaginary, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show 1 - p ≤ 1 by linarith) (abs_nonneg θ)
  have hr₁ : ‖Complex.exp z₁ - (1 + z₁ + z₁ ^ 2 / 2)‖ ≤ Real.exp 1 * |θ| ^ 3 :=
    (complex_exp_quadratic_remainder z₁ (hn₁.trans hθ)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn₁ 3) (Real.exp_pos 1).le)
  have hr₂ : ‖Complex.exp z₂ - (1 + z₂ + z₂ ^ 2 / 2)‖ ≤ Real.exp 1 * |θ| ^ 3 :=
    (complex_exp_quadratic_remainder z₂ (hn₂.trans hθ)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn₂ 3) (Real.exp_pos 1).le)
  have hpoly : ((1 - p : ℝ) : ℂ) * (1 + z₁ + z₁ ^ 2 / 2) +
      (p : ℂ) * (1 + z₂ + z₂ ^ 2 / 2) = ((1 - p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ) := by
    dsimp [z₁, z₂]
    push_cast
    simp only [mul_pow, Complex.I_sq]
    ring
  have hdec : centeredBernoulli p θ - ((1 - p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ) =
      ((1 - p : ℝ) : ℂ) * (Complex.exp z₁ - (1 + z₁ + z₁ ^ 2 / 2)) +
        (p : ℂ) * (Complex.exp z₂ - (1 + z₂ + z₂ ^ 2 / 2)) := by
    change ((1 - p : ℝ) : ℂ) * Complex.exp z₁ + (p : ℂ) * Complex.exp z₂ - _ = _
    rw [← hpoly]
    ring
  rw [hdec]
  calc
    _ ≤ ‖((1 - p : ℝ) : ℂ) * (Complex.exp z₁ - (1 + z₁ + z₁ ^ 2 / 2))‖ +
        ‖(p : ℂ) * (Complex.exp z₂ - (1 + z₂ + z₂ ^ 2 / 2))‖ := norm_add_le _ _
    _ = (1 - p) * ‖Complex.exp z₁ - (1 + z₁ + z₁ ^ 2 / 2)‖ +
        p * ‖Complex.exp z₂ - (1 + z₂ + z₂ ^ 2 / 2)‖ := by
      rw [norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0,
        abs_of_nonneg (sub_nonneg.mpr hp1)]
    _ ≤ (1 - p) * (Real.exp 1 * |θ| ^ 3) + p * (Real.exp 1 * |θ| ^ 3) := add_le_add (mul_le_mul_of_nonneg_left hr₁ (sub_nonneg.mpr hp1))
        (mul_le_mul_of_nonneg_left hr₂ hp0)
    _ = _ := by ring

theorem centeredBernoulli_base_lower (p θ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : |θ| ≤ 1) :
    1 / 2 ≤ 1 - p * (1 - p) * θ ^ 2 / 2 := by
  have hvar0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hvar1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hθsq : θ ^ 2 ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hθ
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hθsq hvar0
  nlinarith

theorem norm_prod_sub_one_le_exp_sum {ι : Type*} (A : Finset ι) (z : ι → ℂ) (ε : ι → ℝ)
    (hε : ∀ i ∈ A, 0 ≤ ε i) (herror : ∀ i ∈ A, ‖z i - 1‖ ≤ ε i) :
    ‖(∏ i ∈ A, z i) - 1‖ ≤ Real.exp (∑ i ∈ A, ε i) - 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
      have hiε := hε i (Finset.mem_insert_self i A)
      have hir := herror i (Finset.mem_insert_self i A)
      have hAε := fun j hj => hε j (Finset.mem_insert_of_mem hj)
      have hAr := fun j hj => herror j (Finset.mem_insert_of_mem hj)
      have hprod := ih hAε hAr
      have hzi : ‖z i‖ ≤ 1 + ε i := by
        calc
          _ = ‖(z i - 1) + 1‖ := by ring_nf
          _ ≤ ‖z i - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ _ := by simpa only [norm_one, add_comm] using add_le_add_right hir 1
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        _ = ‖z i * ((∏ j ∈ A, z j) - 1) + (z i - 1)‖ := by congr 1; ring
        _ ≤ ‖z i * ((∏ j ∈ A, z j) - 1)‖ + ‖z i - 1‖ := norm_add_le _ _
        _ ≤ (1 + ε i) * ‖(∏ j ∈ A, z j) - 1‖ + ε i := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hzi (norm_nonneg _)) hir
        _ ≤ (1 + ε i) * (Real.exp (∑ j ∈ A, ε j) - 1) + ε i := by
          simpa only [add_comm] using add_le_add_right
            (mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ 1 + ε i)) (ε i)
        _ = (1 + ε i) * Real.exp (∑ j ∈ A, ε j) - 1 := by ring
        _ ≤ Real.exp (ε i) * Real.exp (∑ j ∈ A, ε j) - 1 := by
          have hh : 1 + ε i ≤ Real.exp (ε i) := by simpa only [add_comm] using Real.add_one_le_exp (ε i)
          exact sub_le_sub_right (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le) 1
        _ = _ := by rw [Real.exp_add]

theorem re_prod_nonneg_of_small_errors {ι : Type*} (A : Finset ι) (z : ι → ℂ) (ε : ι → ℝ)
    (hε : ∀ i ∈ A, 0 ≤ ε i) (herror : ∀ i ∈ A, ‖z i - 1‖ ≤ ε i)
    (hsum : (∑ i ∈ A, ε i) ≤ Real.log (3 / 2)) : 0 ≤ (∏ i ∈ A, z i).re := by
  have hn := norm_prod_sub_one_le_exp_sum A z ε hε herror
  have he : Real.exp (∑ i ∈ A, ε i) ≤ 3 / 2 := by
    calc
      _ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr hsum
      _ = _ := Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)
  have hre := Complex.re_le_norm (-((∏ i ∈ A, z i) - 1))
  simp only [Complex.neg_re, Complex.sub_re, Complex.one_re, norm_neg] at hre
  linarith

theorem re_prod_nonneg_of_relative_errors {ι : Type*}
    (A : Finset ι) (f : ι → ℂ) (a ε : ι → ℝ)
    (ha : ∀ i ∈ A, 0 < a i) (hε : ∀ i ∈ A, 0 ≤ ε i)
    (herror : ∀ i ∈ A, ‖f i - (a i : ℂ)‖ ≤ ε i * a i)
    (hsum : (∑ i ∈ A, ε i) ≤ Real.log (3 / 2)) :
    0 ≤ (∏ i ∈ A, f i).re := by
  let z : ι → ℂ := fun i => f i / (a i : ℂ)
  have hz : ∀ i ∈ A, ‖z i - 1‖ ≤ ε i := by
    intro i hi
    have hai := ha i hi
    have hane : (a i : ℂ) ≠ 0 := by exact_mod_cast hai.ne'
    have hdiff : z i - 1 = (f i - (a i : ℂ)) / (a i : ℂ) := by
      dsimp [z]
      field_simp [hane]
    rw [hdiff, norm_div]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hai]
    exact (div_le_iff₀ hai).mpr (herror i hi)
  have hzRe := re_prod_nonneg_of_small_errors A z ε hε hz hsum
  have hscale : (∏ i ∈ A, f i) = ((∏ i ∈ A, a i : ℝ) : ℂ) * ∏ i ∈ A, z i := by
    calc
      _ = ∏ i ∈ A, ((a i : ℂ) * z i) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hane : (a i : ℂ) ≠ 0 := by exact_mod_cast (ha i hi).ne'
        dsimp [z]
        field_simp [hane]
      _ = (∏ i ∈ A, (a i : ℂ)) * ∏ i ∈ A, z i := Finset.prod_mul_distrib
      _ = _ := by simp
  rw [hscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (Finset.prod_nonneg (fun i hi => (ha i hi).le)) hzRe

theorem centered_major_re_nonneg {ι : Type*} (A : Finset ι) (p θ : ι → ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) (hθ : ∀ i ∈ A, |θ i| ≤ 1)
    (hbudget : (2 * Real.exp 1) * (∑ i ∈ A, |θ i| ^ 3) ≤ Real.log (3 / 2)) :
    0 ≤ (∏ i ∈ A, centeredBernoulli (p i) (θ i)).re := by
  let a := fun i => 1 - p i * (1 - p i) * (θ i) ^ 2 / 2
  let ε := fun i => (2 * Real.exp 1) * |θ i| ^ 3
  have ha : ∀ i ∈ A, 1 / 2 ≤ a i := by
    intro i hi
    exact centeredBernoulli_base_lower (p i) (θ i) (hp i hi).1 (hp i hi).2 (hθ i hi)
  apply re_prod_nonneg_of_relative_errors A (fun i => centeredBernoulli (p i) (θ i)) a ε
  · intro i hi
    have := ha i hi
    linarith
  · intro i hi
    dsimp [ε]
    positivity
  · intro i hi
    have hr := centeredBernoulli_quadratic_remainder (p i) (θ i) (hp i hi).1 (hp i hi).2 (hθ i hi)
    have heps : 0 ≤ ε i := by dsimp [ε]; positivity
    have hh := mul_le_mul_of_nonneg_left (ha i hi) heps
    have hbound : Real.exp 1 * |θ i| ^ 3 ≤ ε i * a i := by
      dsimp [ε] at hh ⊢
      nlinarith only [hh]
    exact hr.trans hbound
  · simpa only [ε, ← Finset.mul_sum] using hbudget

theorem centered_frequency_re_nonneg {ι : Type*}
    (A : Finset ι) (p v : ι → ℝ) (h H M N : ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1) (hM : 0 < M) (hH : 0 ≤ H)
    (hcard : (A.card : ℝ) ≤ N) (hv : ∀ i ∈ A, |v i| ≤ 1 / M) (hh : |h| ≤ H)
    (hsmall : 2 * Real.pi * H / M ≤ 1)
    (hbudget : (2 * Real.exp 1) * (N * (2 * Real.pi * H / M) ^ 3) ≤ Real.log (3 / 2)) :
    0 ≤ (∏ i ∈ A, centeredBernoulli (p i) (2 * Real.pi * h * v i)).re := by
  let b := 2 * Real.pi * H / M
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hθbound : ∀ i ∈ A, |2 * Real.pi * h * v i| ≤ b := by
    intro i hi
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    calc
      _ ≤ (2 * Real.pi * H) * (1 / M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) (hv i hi)
          (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [b]; ring
  apply centered_major_re_nonneg A p (fun i => 2 * Real.pi * h * v i) hp
  · intro i hi
    exact (hθbound i hi).trans hsmall
  · have hsum : (∑ i ∈ A, |2 * Real.pi * h * v i| ^ 3) ≤ N * b ^ 3 := by
      calc
        _ ≤ ∑ i ∈ A, b ^ 3 := Finset.sum_le_sum
          (fun i hi => pow_le_pow_left₀ (abs_nonneg _) (hθbound i hi) 3)
        _ = (A.card : ℝ) * b ^ 3 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (pow_nonneg hb 3)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hbudget

theorem centeredBernoulli_factorization (p θ : ℝ) :
    centeredBernoulli p θ = Complex.exp ((-p * θ : ℝ) * Complex.I) *
      (((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have he : Complex.exp ((-p * θ : ℝ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((1 - p) * θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  symm
  calc
    _ = ((1 - p : ℝ) : ℂ) * Complex.exp ((-p * θ : ℝ) * Complex.I) +
        (p : ℂ) * (Complex.exp ((-p * θ : ℝ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
    _ = _ := by rw [he]; rfl

theorem centeredBernoulli_product_factorization {ι : Type*}
    (A : Finset ι) (p θ : ι → ℝ) :
    (∏ i ∈ A, centeredBernoulli (p i) (θ i)) =
      Complex.exp ((-(∑ i ∈ A, p i * θ i) : ℝ) * Complex.I) *
        ∏ i ∈ A, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)) := by
  simp_rw [centeredBernoulli_factorization]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]

theorem character_reciprocal {Q n : ℕ} [NeZero Q]
    (h : ℤ) (hn : 0 < n) (hdiv : n ∣ Q) :
    ZMod.stdAddChar ((h : ZMod Q) * ((Q / n : ℕ) : ZMod Q)) =
      Complex.exp ((2 * Real.pi * (h : ℝ) / n : ℝ) * Complex.I) := by
  have hcast : (h : ZMod Q) * ((Q / n : ℕ) : ZMod Q) =
      ((h * Int.ofNat (Q / n) : ℤ) : ZMod Q) := by
    rw [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
  rw [hcast, ZMod.stdAddChar_coe]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hmul : ((Q / n : ℕ) : ℂ) * (n : ℂ) = (Q : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  have hquot : ((Q / n : ℕ) : ℂ) = (Q : ℂ) / (n : ℂ) := (eq_div_iff hnC).mpr hmul
  congr 1
  simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    Complex.ofReal_natCast]
  rw [hquot]
  field_simp [hQC, hnC]

theorem character_target_phase {Q x : ℕ} [NeZero Q] (h : ℤ) :
    ZMod.stdAddChar (-((h : ZMod Q) * (x : ZMod Q))) =
      Complex.exp ((-(2 * Real.pi * (h : ℝ) * x / Q) : ℝ) * Complex.I) := by
  have hcast : -((h : ZMod Q) * (x : ZMod Q)) = ((-h * (x : ℤ) : ℤ) : ZMod Q) := by
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

noncomputable def fourierTerm {ι : Type*} {Q : ℕ} [NeZero Q]
    (A : Finset ι) (p : ι → ℝ) (w : ι → ZMod Q) (a h : ZMod Q) : ℂ :=
  ZMod.stdAddChar (-(h * a)) *
    ∏ i ∈ A, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * ZMod.stdAddChar (h * w i))

theorem fourierTerm_eq_centered {Q x : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ) (h : ℤ)
    (hpos : ∀ n ∈ A, 0 < n) (hdiv : ∀ n ∈ A, n ∣ Q)
    (hExpected : (∑ n ∈ A, p n / n) = (x : ℝ) / Q) :
    fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) (h : ZMod Q) =
      ∏ n ∈ A, centeredBernoulli (p n) (2 * Real.pi * (h : ℝ) / n) := by
  have hsum : (∑ n ∈ A, p n * (2 * Real.pi * (h : ℝ) / n)) =
      2 * Real.pi * (h : ℝ) * x / Q := by
    calc
      _ = (2 * Real.pi * (h : ℝ)) * ∑ n ∈ A, p n / n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        ring
      _ = _ := by rw [hExpected]; ring
  unfold fourierTerm
  rw [centeredBernoulli_product_factorization, hsum, character_target_phase]
  refine congrArg (Complex.exp ((-(2 * Real.pi * (h : ℝ) * x / Q) : ℝ) * Complex.I) * ·) ?_
  apply Finset.prod_congr rfl
  intro n hn
  rw [character_reciprocal h (hpos n hn) (hdiv n hn)]

theorem fourierTerm_re_nonneg_of_small_frequency {Q x : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ) (h : ℤ) (H M N : ℝ)
    (hpos : ∀ n ∈ A, 0 < n) (hdiv : ∀ n ∈ A, n ∣ Q)
    (hExpected : (∑ n ∈ A, p n / n) = (x : ℝ) / Q)
    (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1) (hM : 0 < M) (hH : 0 ≤ H)
    (hcard : (A.card : ℝ) ≤ N) (hmin : ∀ n ∈ A, M ≤ (n : ℝ)) (hh : |(h : ℝ)| ≤ H)
    (hsmall : 2 * Real.pi * H / M ≤ 1)
    (hbudget : (2 * Real.exp 1) * (N * (2 * Real.pi * H / M) ^ 3) ≤ Real.log (3 / 2)) :
    0 ≤ (fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) (h : ZMod Q)).re := by
  rw [fourierTerm_eq_centered A p h hpos hdiv hExpected]
  have hv : ∀ n ∈ A, |(1 : ℝ) / n| ≤ 1 / M := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hpos n hn
    rw [abs_of_nonneg (div_nonneg zero_le_one hnR.le)]
    exact (div_le_div_iff₀ hnR hM).mpr (by simpa using hmin n hn)
  simpa only [mul_one_div] using centered_frequency_re_nonneg A p (fun n => (1 : ℝ) / n)
    (h : ℝ) H M N hp hM hH hcard hv hh hsmall hbudget

theorem fourierTerm_norm_small_frequency {Q x N : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ) (h : ℤ) (M τ : ℝ)
    (hN : 0 < N) (_hM : 0 < M)
    (hA : A ⊆ Finset.Icc 1 N) (hmin : ∀ n ∈ A, M ≤ (n : ℝ))
    (hdiv : ∀ n ∈ A, n ∣ Q) (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1)
    (hτ : 0 ≤ τ) (hvar : ∀ n ∈ A, τ ≤ p n * (1 - p n))
    (hh : |(h : ℝ)| ≤ M / 2) :
    ‖fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) (h : ZMod Q)‖ ≤
      Real.exp (-(8 * τ * A.card * (h : ℝ) ^ 2 / (N : ℝ) ^ 2)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => (Finset.mem_Icc.mp (hA hn)).1
  have hphase : ∀ n ∈ A, |(h : ℝ) / n| ≤ 1 / 2 := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hpos n hn
    rw [abs_div, abs_of_pos hnR]
    apply (div_le_iff₀ hnR).mpr
    linarith [hmin n hn]
  have hlocal : ∀ n ∈ A,
      ‖((1 - p n : ℝ) : ℂ) + (p n : ℂ) *
        ZMod.stdAddChar ((h : ZMod Q) * ((Q / n : ℕ) : ZMod Q))‖ ≤
      Real.exp (-(8 * τ * (h : ℝ) ^ 2 / (N : ℝ) ^ 2)) := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hpos n hn
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp (hA hn)).2
    have hratio : (h : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ ((h : ℝ) / n) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hnR)
        (pow_le_pow_left₀ hnR.le hnN 2)
    have hdecay : 8 * τ * (h : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤
        8 * p n * (1 - p n) * ((h : ℝ) / n) ^ 2 := by
      calc
        _ = (8 * τ) * ((h : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
        _ ≤ (8 * τ) * ((h : ℝ) / n) ^ 2 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (hvar n hn) (sq_nonneg ((h : ℝ) / n))]
    rw [character_reciprocal h (hpos n hn) (hdiv n hn)]
    have he : (2 * Real.pi * (h : ℝ) / n : ℝ) = 2 * Real.pi * ((h : ℝ) / n) := by ring
    rw [he]
    exact (bernoulli_phase_norm_le_exp (p n) ((h : ℝ) / n)
      (hp n hn).1 (hp n hn).2 (hphase n hn)).trans (Real.exp_le_exp.mpr (neg_le_neg hdecay))
  unfold fourierTerm
  rw [norm_mul, AddChar.norm_apply, one_mul]
  calc
    _ = ∏ n ∈ A, ‖((1 - p n : ℝ) : ℂ) + (p n : ℂ) *
        ZMod.stdAddChar ((h : ZMod Q) * ((Q / n : ℕ) : ZMod Q))‖ := norm_prod _ _
    _ ≤ ∏ _n ∈ A, Real.exp (-(8 * τ * (h : ℝ) ^ 2 / (N : ℝ) ^ 2)) :=
      Finset.prod_le_prod₀ (fun n hn => norm_nonneg _) hlocal
    _ = _ := by
      rw [← Real.exp_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      congr 1
      ring

theorem bounded_frequency_card {Q N : ℕ} [NeZero Q] (S : Finset (ZMod Q))
    (hbound : ∀ h ∈ S, |(h.valMinAbs : ℝ)| ≤ N) : S.card ≤ 2 * N + 1 := by
  classical
  have hsub : S.image ZMod.valMinAbs ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro a ha
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ha
    have habs : |h.valMinAbs| ≤ (N : ℤ) := by exact_mod_cast hbound h hh
    exact Finset.mem_Icc.mpr (abs_le.mp habs)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective S ZMod.injective_valMinAbs] at hc
  have heq : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  rwa [heq] at hc

theorem fourier_middle_sum_norm {Q x N : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ) (S : Finset (ZMod Q)) (H M τ : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hMN : M ≤ N) (hH : 0 ≤ H)
    (hA : A ⊆ Finset.Icc 1 N) (hmin : ∀ n ∈ A, M ≤ (n : ℝ))
    (hdiv : ∀ n ∈ A, n ∣ Q) (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1)
    (hτ : 0 ≤ τ) (hvar : ∀ n ∈ A, τ ≤ p n * (1 - p n))
    (hfreq : ∀ h ∈ S, H ≤ |(h.valMinAbs : ℝ)| ∧ |(h.valMinAbs : ℝ)| ≤ M / 2) :
    ‖∑ h ∈ S, fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) h‖ ≤
      (2 * N + 1 : ℝ) * Real.exp (-(8 * τ * A.card * H ^ 2 / (N : ℝ) ^ 2)) := by
  have hterm : ∀ h ∈ S,
      ‖fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) h‖ ≤
        Real.exp (-(8 * τ * A.card * H ^ 2 / (N : ℝ) ^ 2)) := by
    intro h hh
    have hb := fourierTerm_norm_small_frequency (x := x) A p h.valMinAbs M τ
      hN hM hA hmin hdiv hp hτ hvar (hfreq h hh).2
    rw [ZMod.coe_valMinAbs] at hb
    have hsq : H ^ 2 ≤ (h.valMinAbs : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hH (hfreq h hh).1 2
    have hscale : 0 ≤ 8 * τ * (A.card : ℝ) / (N : ℝ) ^ 2 := by positivity
    apply hb.trans
    apply Real.exp_le_exp.mpr
    have hc := mul_le_mul_of_nonneg_left hsq hscale
    convert neg_le_neg hc using 1 <;> ring
  have hcard : (S.card : ℝ) ≤ 2 * N + 1 := by
    exact_mod_cast bounded_frequency_card S (fun h hh => by linarith [(hfreq h hh).2])
  calc
    _ ≤ ∑ h ∈ S, ‖fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) h‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ S, Real.exp (-(8 * τ * A.card * H ^ 2 / (N : ℝ) ^ 2)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.exp (-(8 * τ * A.card * H ^ 2 / (N : ℝ) ^ 2)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

theorem finite_three_arc_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (zero : ι) (L T U : Finset ι) (a b : ℝ)
    (hz : zero ∈ L) (hf : f zero = 1)
    (hcover : ∀ i, (if i ∈ L then f i else 0) +
      (if i ∈ T then f i else 0) + (if i ∈ U then f i else 0) = f i)
    (hL : ∀ i ∈ L, 0 ≤ (f i).re)
    (hT : ‖∑ i ∈ T, f i‖ ≤ a) (hU : ‖∑ i ∈ U, f i‖ ≤ b) :
    1 - a - b ≤ (∑ i, f i).re := by
  classical
  have hsplit : (∑ i, f i) = (∑ i ∈ L, f i) + (∑ i ∈ T, f i) + ∑ i ∈ U, f i := by
    have hsum (V : Finset ι) : (∑ i ∈ V, f i) = ∑ i, if i ∈ V then f i else 0 := by
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum L, hsum T, hsum U, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => (hcover i).symm)
  have hlo : (1 : ℝ) ≤ (∑ i ∈ L, f i).re := by
    rw [Complex.re_sum]
    have hh := Finset.single_le_sum hL hz
    simpa only [hf, Complex.one_re] using hh
  have htre : -a ≤ (∑ i ∈ T, f i).re := by
    have hh := (abs_le.mp (Complex.abs_re_le_norm (∑ i ∈ T, f i))).1
    linarith
  have hure : -b ≤ (∑ i ∈ U, f i).re := by
    have hh := (abs_le.mp (Complex.abs_re_le_norm (∑ i ∈ U, f i))).1
    linarith
  rw [hsplit, Complex.add_re, Complex.add_re]
  linarith

theorem fourier_lower_bound_of_large_frequency_bound {Q x N : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ) (H M τ : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hMN : M ≤ N) (hH : 0 ≤ H) (hHM : H ≤ M / 2)
    (hA : A ⊆ Finset.Icc 1 N) (hmin : ∀ n ∈ A, M ≤ (n : ℝ))
    (hdiv : ∀ n ∈ A, n ∣ Q) (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1)
    (hτ : 0 ≤ τ) (hvar : ∀ n ∈ A, τ ≤ p n * (1 - p n))
    (hExpected : (∑ n ∈ A, p n / n) = (x : ℝ) / Q)
    (hsmall : 2 * Real.pi * H / M ≤ 1)
    (hbudget : (2 * Real.exp 1) * (N * (2 * Real.pi * H / M) ^ 3) ≤ Real.log (3 / 2))
    (hdecay : (2 * N + 1 : ℝ) * Real.exp (-(8 * τ * A.card * H ^ 2 / (N : ℝ) ^ 2)) ≤ 1 / 4)
    (hlarge : ‖∑ h ∈ Finset.univ.filter (fun h : ZMod Q => M / 2 < |(h.valMinAbs : ℝ)|),
      fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) h‖ ≤ 1 / 4) :
    (1 : ℝ) / 2 ≤ (fourierValue A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q)).re := by
  classical
  let f := fun h : ZMod Q => fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) h
  let L := Finset.univ.filter (fun h : ZMod Q => |(h.valMinAbs : ℝ)| ≤ H)
  let T := Finset.univ.filter (fun h : ZMod Q => H < |(h.valMinAbs : ℝ)| ∧ |(h.valMinAbs : ℝ)| ≤ M / 2)
  let U := Finset.univ.filter (fun h : ZMod Q => M / 2 < |(h.valMinAbs : ℝ)|)
  have hz : (0 : ZMod Q) ∈ L := by simp [L, hH]
  have hf : f 0 = 1 := by
    dsimp [f, fourierTerm]
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]
    have hprod : (∏ n ∈ A, (((1 - p n : ℝ) : ℂ) + (p n : ℂ))) = 1 := by
      apply Finset.prod_eq_one
      intro n hn
      push_cast
      ring
    simpa only [one_mul] using hprod
  have hcover : ∀ h, (if h ∈ L then f h else 0) +
      (if h ∈ T then f h else 0) + (if h ∈ U then f h else 0) = f h := by
    intro h
    by_cases hlo : |(h.valMinAbs : ℝ)| ≤ H
    · have hmid : |(h.valMinAbs : ℝ)| ≤ M / 2 := hlo.trans hHM
      simp [L, T, U, hlo, hmid, not_lt.mpr hlo, not_lt.mpr hmid]
    · have hhlo := lt_of_not_ge hlo
      by_cases hmid : |(h.valMinAbs : ℝ)| ≤ M / 2
      · simp [L, T, U, hlo, hmid, hhlo, not_lt.mpr hmid]
      · simp [L, T, U, hlo, hmid, lt_of_not_ge hmid]
  have hlow : ∀ h ∈ L, 0 ≤ (f h).re := by
    intro h hh
    have hb : |(h.valMinAbs : ℝ)| ≤ H := (Finset.mem_filter.mp hh).2
    have hc := fourierTerm_re_nonneg_of_small_frequency A p h.valMinAbs H M N
      (fun n hn => (Finset.mem_Icc.mp (hA hn)).1) hdiv hExpected hp hM hH
      (by exact_mod_cast (show A.card ≤ N by simpa using Finset.card_le_card hA))
      hmin hb hsmall hbudget
    simpa only [ZMod.coe_valMinAbs] using hc
  have hmiddle : ‖∑ h ∈ T, f h‖ ≤ 1 / 4 := by
    apply (fourier_middle_sum_norm A p T H M τ hN hM hMN hH hA hmin hdiv hp hτ hvar ?_).trans hdecay
    intro h hh
    have ht := (Finset.mem_filter.mp hh).2
    exact ⟨ht.1.le, ht.2⟩
  have hresult := finite_three_arc_lower_bound f 0 L T U (1 / 4) (1 / 4)
    hz hf hcover hlow hmiddle hlarge
  norm_num only [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num] at hresult
  exact hresult

theorem exact_subset_of_large_frequency_bound {Q x N : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ) (H M τ : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hMN : M ≤ N) (hH : 0 ≤ H) (hHM : H ≤ M / 2)
    (hA : A ⊆ Finset.Icc 1 N) (hmin : ∀ n ∈ A, M ≤ (n : ℝ))
    (hdiv : ∀ n ∈ A, n ∣ Q) (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1)
    (hτ : 0 ≤ τ) (hvar : ∀ n ∈ A, τ ≤ p n * (1 - p n))
    (hExpected : (∑ n ∈ A, p n / n) = (x : ℝ) / Q)
    (hsmall : 2 * Real.pi * H / M ≤ 1)
    (hbudget : (2 * Real.exp 1) * (N * (2 * Real.pi * H / M) ^ 3) ≤ Real.log (3 / 2))
    (hdecay : (2 * N + 1 : ℝ) * Real.exp (-(8 * τ * A.card * H ^ 2 / (N : ℝ) ^ 2)) ≤ 1 / 4)
    (hlarge : ‖∑ h ∈ Finset.univ.filter (fun h : ZMod Q => M / 2 < |(h.valMinAbs : ℝ)|),
      fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) h‖ ≤ 1 / 4)
    (hQgrowth : (Q : ℝ) ≤ Real.exp ((M ^ 2 / N) / 4))
    (hsize : Real.log 4 < (M ^ 2 / N) / 4) :
    ∃ B ⊆ A, reciprocalSum B = (x : ℚ) / Q := by
  apply exact_subset_of_fourier_interval A p M hN hM hMN hA hmin hp hdiv hExpected
    (fourier_lower_bound_of_large_frequency_bound A p H M τ hN hM hMN hH hHM
      hA hmin hdiv hp hτ hvar hExpected hsmall hbudget hdecay hlarge) hQgrowth hsize

noncomputable def balancedPhase (h : ℤ) (n : ℕ) : ℝ :=
  (((h : ZMod n).valMinAbs : ℤ) : ℝ) / n

theorem balancedPhase_abs_le (h : ℤ) {n : ℕ} (hn : 0 < n) :
    |balancedPhase h n| ≤ 1 / 2 := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hupper : (((h : ZMod n).valMinAbs : ℤ) : ℝ) * 2 ≤ n := by
    exact_mod_cast (h : ZMod n).valMinAbs_mem_Ioc.2
  have hlower : -(n : ℝ) < (((h : ZMod n).valMinAbs : ℤ) : ℝ) * 2 := by
    exact_mod_cast (h : ZMod n).valMinAbs_mem_Ioc.1
  unfold balancedPhase
  rw [abs_div, abs_of_pos hnR]
  apply (div_le_iff₀ hnR).mpr
  rw [abs_le]
  constructor <;> linarith

theorem character_reciprocal_eq_balanced {Q n : ℕ} [NeZero Q]
    (h : ℤ) (hn : 0 < n) (hdiv : n ∣ Q) :
    ZMod.stdAddChar ((h : ZMod Q) * ((Q / n : ℕ) : ZMod Q)) =
      Complex.exp ((2 * Real.pi * balancedPhase h n : ℝ) * Complex.I) := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hlocal : ZMod.stdAddChar (h : ZMod n) =
      Complex.exp ((2 * Real.pi * (h : ℝ) / n : ℝ) * Complex.I) := by
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [character_reciprocal h hn hdiv, ← hlocal]
  conv_lhs => rw [← ZMod.coe_valMinAbs (h : ZMod n)]
  rw [ZMod.stdAddChar_coe]
  congr 1
  unfold balancedPhase
  push_cast
  ring

theorem fourierTerm_norm_le_balanced_energy {Q x : ℕ} [NeZero Q]
    (A : Finset ℕ) (p : ℕ → ℝ) (h : ℤ)
    (hpos : ∀ n ∈ A, 0 < n) (hdiv : ∀ n ∈ A, n ∣ Q)
    (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1) :
    ‖fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) (h : ZMod Q)‖ ≤
      Real.exp (-8 * ∑ n ∈ A, p n * (1 - p n) * balancedPhase h n ^ 2) := by
  unfold fourierTerm
  rw [norm_mul, AddChar.norm_apply, one_mul]
  have hbound : ∀ n ∈ A,
      ‖((1 - p n : ℝ) : ℂ) + (p n : ℂ) *
        ZMod.stdAddChar ((h : ZMod Q) * ((Q / n : ℕ) : ZMod Q))‖ ≤
        Real.exp (-(8 * p n * (1 - p n) * balancedPhase h n ^ 2)) := by
    intro n hn
    rw [character_reciprocal_eq_balanced h (hpos n hn) (hdiv n hn)]
    exact bernoulli_phase_norm_le_exp (p n) (balancedPhase h n)
      (hp n hn).1 (hp n hn).2 (balancedPhase_abs_le h (hpos n hn))
  have hb := norm_prod_le_exp_neg_sum A
    (fun n => ((1 - p n : ℝ) : ℂ) + (p n : ℂ) *
      ZMod.stdAddChar ((h : ZMod Q) * ((Q / n : ℕ) : ZMod Q)))
    (fun n => 8 * p n * (1 - p n) * balancedPhase h n ^ 2) hbound
  convert hb using 1
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem group_energy_double_count {ι κ : Type*} [DecidableEq ι]
    (A : Finset ι) (B : Finset κ) (G : κ → Finset ι) (w : ι → ℝ) (E L : ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hG : ∀ q ∈ B, G q ⊆ A)
    (hmult : ∀ i ∈ A, ((B.filter (fun q => i ∈ G q)).card : ℝ) ≤ L)
    (henergy : ∀ q ∈ B, E ≤ ∑ i ∈ G q, w i) :
    E * B.card ≤ L * ∑ i ∈ A, w i := by
  classical
  have hsum : (∑ q ∈ B, ∑ i ∈ G q, w i) =
      ∑ i ∈ A, ((B.filter (fun q => i ∈ G q)).card : ℝ) * w i := by
    calc
      _ = ∑ q ∈ B, ∑ i ∈ A, if i ∈ G q then w i else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [← Finset.sum_filter]
        congr 1
        exact (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (hG q hq))).symm
      _ = ∑ i ∈ A, ∑ q ∈ B, if i ∈ G q then w i else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_filter]
        simp
  calc
    _ = ∑ _q ∈ B, E := by simp [mul_comm]
    _ ≤ ∑ q ∈ B, ∑ i ∈ G q, w i := Finset.sum_le_sum henergy
    _ = _ := hsum
    _ ≤ ∑ i ∈ A, L * w i := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (hmult i hi) (hw i hi))
    _ = _ := (Finset.mul_sum A w L).symm

theorem fourierTerm_norm_le_group_energy {Q x : ℕ} [NeZero Q] {κ : Type*}
    (A : Finset ℕ) (B : Finset κ) (G : κ → Finset ℕ) (p : ℕ → ℝ) (h : ℤ) (E L : ℝ)
    (hpos : ∀ n ∈ A, 0 < n) (hdiv : ∀ n ∈ A, n ∣ Q)
    (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1) (hL : 0 < L)
    (hG : ∀ q ∈ B, G q ⊆ A)
    (hmult : ∀ n ∈ A, ((B.filter (fun q => n ∈ G q)).card : ℝ) ≤ L)
    (henergy : ∀ q ∈ B, E ≤ ∑ n ∈ G q, p n * (1 - p n) * balancedPhase h n ^ 2) :
    ‖fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) (h : ZMod Q)‖ ≤
      Real.exp (-(8 * E * B.card / L)) := by
  have hcount := group_energy_double_count A B G
    (fun n => p n * (1 - p n) * balancedPhase h n ^ 2) E L
    (fun n hn => mul_nonneg (mul_nonneg (hp n hn).1 (sub_nonneg.mpr (hp n hn).2)) (sq_nonneg _))
    hG hmult henergy
  apply (fourierTerm_norm_le_balanced_energy A p h hpos hdiv hp).trans
  apply Real.exp_le_exp.mpr
  have hh : E * B.card / L ≤ ∑ n ∈ A, p n * (1 - p n) * balancedPhase h n ^ 2 :=
    (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hcount)
  convert neg_le_neg (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 8)) using 1 <;> ring

theorem clean_divisor_groups (η : ℝ) (hη : 0 ≤ η) :
    ∀ S : Finset ℕ, (∀ q ∈ S, 0 < q) → ∀ A : Finset ℕ,
      ∃ F ⊆ A,
        (∀ q ∈ S, F.filter (fun n => q ∣ n) = ∅ ∨
          η ≤ (q : ℝ) * ∑ n ∈ F.filter (fun n => q ∣ n), (1 : ℝ) / n) ∧
        (∑ n ∈ A, (1 : ℝ) / n) - (∑ n ∈ F, (1 : ℝ) / n) ≤
          η * ∑ q ∈ S, (1 : ℝ) / q := by
  classical
  intro S
  refine Finset.strongInductionOn S (fun S ih => ?_)
  · intro hS A
    let R := fun B : Finset ℕ => ∑ n ∈ B, (1 : ℝ) / n
    by_cases hrich : ∀ q ∈ S, A.filter (fun n => q ∣ n) = ∅ ∨
        η ≤ (q : ℝ) * R (A.filter (fun n => q ∣ n))
    · refine ⟨A, Finset.Subset.refl _, hrich, ?_⟩
      rw [sub_self]
      exact mul_nonneg hη (Finset.sum_nonneg (fun q hq => by positivity))
    · have hbad : ∃ q ∈ S, A.filter (fun n => q ∣ n) ≠ ∅ ∧
          (q : ℝ) * R (A.filter (fun n => q ∣ n)) < η := by
        by_contra hnone
        apply hrich
        intro q hq
        by_cases he : A.filter (fun n => q ∣ n) = ∅
        · exact Or.inl he
        · exact Or.inr (le_of_not_gt (fun hh => hnone ⟨q, hq, he, hh⟩))
      obtain ⟨q, hq, _hne, hqbad⟩ := hbad
      let G := A.filter (fun n => q ∣ n)
      have hGA : G ⊆ A := Finset.filter_subset _ _
      obtain ⟨F, hFB, hFgood, hLoss⟩ := ih (S.erase q) (Finset.erase_ssubset hq)
        (fun t ht => hS t (Finset.mem_of_mem_erase ht)) (A \ G)
      refine ⟨F, hFB.trans Finset.sdiff_subset, ?_, ?_⟩
      · intro t ht
        by_cases htq : t = q
        · left
          subst t
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro n hn
          have hnF := (Finset.mem_filter.mp hn).1
          have hnB := Finset.mem_sdiff.mp (hFB hnF)
          exact hnB.2 (Finset.mem_filter.mpr ⟨hnB.1, (Finset.mem_filter.mp hn).2⟩)
        · exact hFgood t (Finset.mem_erase.mpr ⟨htq, ht⟩)
      · have hqpos : (0 : ℝ) < q := by exact_mod_cast hS q hq
        have hqmass : R G ≤ η / q := (le_div_iff₀ hqpos).mpr (by
          simpa only [mul_comm] using hqbad.le)
        have hsplit : R (A \ G) + R G = R A := Finset.sum_sdiff hGA
        have hbudget : (∑ t ∈ S.erase q, (1 : ℝ) / t) + 1 / q =
            ∑ t ∈ S, (1 : ℝ) / t := Finset.sum_erase_add _ _ hq
        change R A - R F ≤ _
        change R (A \ G) - R F ≤ _ at hLoss
        calc
          _ = R G + (R (A \ G) - R F) := by linarith only [hsplit]
          _ ≤ η / q + η * ∑ t ∈ S.erase q, (1 : ℝ) / t := add_le_add hqmass hLoss
          _ = _ := by rw [← hbudget]; ring

theorem reciprocalSum_den_dvd_common {Q : ℕ} [NeZero Q] (A : Finset ℕ)
    (hdiv : ∀ n ∈ A, n ∣ Q) : (reciprocalSum A).den ∣ Q := by
  let U := ∑ n ∈ A, Q / n
  have hQ : (Q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hr : reciprocalSum A = (U : ℚ) / Q :=
    (eq_div_iff hQ).mpr (by simpa only [U, mul_comm] using clear_reciprocalSum hdiv)
  rw [hr]
  have hd := Rat.den_dvd (U : ℤ) (Q : ℤ)
  simp only [Rat.divInt_eq_div, Int.cast_natCast] at hd
  exact Int.natCast_dvd_natCast.mp hd

theorem exists_numerator_over_common {Q : ℕ} [NeZero Q] (r : ℚ)
    (hr : 0 ≤ r) (hdiv : r.den ∣ Q) : ∃ x : ℕ, r = (x : ℚ) / Q := by
  have hnum : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
  have hnumQ : (r.num.toNat : ℚ) = r.num := by exact_mod_cast hnum
  have hQ : (Q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  refine ⟨r.num.toNat * (Q / r.den), ?_⟩
  calc
    r = (r.num : ℚ) / r.den := r.num_div_den.symm
    _ = _ := by
      rw [Nat.cast_mul, hnumQ, Rat.natCast_div Q r.den hdiv]
      field_simp [hQ, hden]

theorem constant_probability_mean (A : Finset ℕ) (y : ℝ)
    (hR : 0 < (reciprocalSum A : ℝ)) :
    (∑ n ∈ A, (y / (reciprocalSum A : ℝ)) / n) = y := by
  calc
    _ = (y / (reciprocalSum A : ℝ)) * ∑ n ∈ A, (1 : ℝ) / n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = _ := by rw [← reciprocalSum_real]; field_simp [hR.ne']

theorem constant_probability_bounds (A : Finset ℕ) (y : ℝ)
    (hy : 0 < y) (hupper : y < (reciprocalSum A : ℝ)) :
    0 < y / (reciprocalSum A : ℝ) ∧ y / (reciprocalSum A : ℝ) < 1 := by
  have hR := hy.trans hupper
  exact ⟨div_pos hy hR, (div_lt_one hR).mpr hupper⟩

theorem major_angle_identity (m x : ℝ) (hx : 0 < x) :
    2 * Real.pi * x ^ (3 / 5 : ℝ) / (m * x) =
      (2 * Real.pi / m) * x ^ (-(2 / 5 : ℝ)) := by
  have hp : x ^ (3 / 5 : ℝ) / x = x ^ (-(2 / 5 : ℝ)) := by
    rw [show (-(2 / 5 : ℝ)) = (3 / 5 : ℝ) - 1 by norm_num,
      Real.rpow_sub hx, Real.rpow_one]
  calc
    _ = (2 * Real.pi / m) * (x ^ (3 / 5 : ℝ) / x) := by ring
    _ = _ := by rw [hp]

theorem major_cubic_identity (m x : ℝ) (hx : 0 < x) :
    (2 * Real.exp 1) * (x * (2 * Real.pi * x ^ (3 / 5 : ℝ) / (m * x)) ^ 3) =
      ((2 * Real.exp 1) * (2 * Real.pi / m) ^ 3) * x ^ (-(1 / 5 : ℝ)) := by
  have hp : x * (x ^ (-(2 / 5 : ℝ))) ^ 3 = x ^ (-(1 / 5 : ℝ)) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ ((-(2 / 5 : ℝ)) * 3) := by
        rw [Real.rpow_one, Real.rpow_mul hx.le]
        simp only [Real.rpow_ofNat]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  rw [major_angle_identity m x hx, mul_pow]
  calc
    _ = ((2 * Real.exp 1) * (2 * Real.pi / m) ^ 3) *
        (x * (x ^ (-(2 / 5 : ℝ))) ^ 3) := by ring
    _ = _ := by rw [hp]

theorem tendsto_major_angle (m : ℝ) :
    Tendsto (fun x : ℝ => 2 * Real.pi * x ^ (3 / 5 : ℝ) / (m * x)) atTop (𝓝 0) := by
  have hpow := tendsto_rpow_neg_atTop (by norm_num : 0 < (2 / 5 : ℝ))
  have hlim : Tendsto (fun x : ℝ => (2 * Real.pi / m) * x ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (major_angle_identity m x hx).symm

theorem tendsto_major_cubic_budget (m : ℝ) :
    Tendsto (fun x : ℝ =>
      (2 * Real.exp 1) * (x * (2 * Real.pi * x ^ (3 / 5 : ℝ) / (m * x)) ^ 3)) atTop (𝓝 0) := by
  have hpow := tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 5 : ℝ))
  have hlim : Tendsto (fun x : ℝ =>
      ((2 * Real.exp 1) * (2 * Real.pi / m) ^ 3) * x ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (major_cubic_identity m x hx).symm

theorem eventually_major_parameters (m : ℝ) (hm : 0 < m) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (3 / 5 : ℝ) ≤ m * N / 2 ∧
      2 * Real.pi * (N : ℝ) ^ (3 / 5 : ℝ) / (m * N) ≤ 1 ∧
      (2 * Real.exp 1) * (N * (2 * Real.pi * (N : ℝ) ^ (3 / 5 : ℝ) / (m * N)) ^ 3) ≤
        Real.log (3 / 2) := by
  have hangle : ∀ᶠ N : ℕ in atTop,
      2 * Real.pi * (N : ℝ) ^ (3 / 5 : ℝ) / (m * N) < 1 := by
    exact ((tendsto_major_angle m).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hbudget : ∀ᶠ N : ℕ in atTop,
      (2 * Real.exp 1) * (N * (2 * Real.pi * (N : ℝ) ^ (3 / 5 : ℝ) / (m * N)) ^ 3) <
        Real.log (3 / 2) := by
    exact ((tendsto_major_cubic_budget m).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)))
  filter_upwards [hangle, hbudget, eventually_gt_atTop (0 : ℕ)] with N ha hb hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hmult : 2 * Real.pi * (N : ℝ) ^ (3 / 5 : ℝ) < m * N := by
    simpa only [one_mul] using (div_lt_iff₀ (mul_pos hm hNR)).mp ha
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hpow : 0 ≤ (N : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_nonneg hNR.le _
  refine ⟨?_, ha.le, hb.le⟩
  nlinarith [mul_le_mul_of_nonneg_right hpi hpow]

theorem middle_exponent_identity (x : ℝ) (hx : 0 < x) :
    x * (x ^ (3 / 5 : ℝ)) ^ 2 / x ^ 2 = x ^ (1 / 5 : ℝ) := by
  have hp : x * (x ^ (3 / 5 : ℝ)) ^ 2 = x ^ (11 / 5 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ ((3 / 5 : ℝ) * 2) := by
        rw [Real.rpow_one, Real.rpow_mul hx.le]
        simp only [Real.rpow_ofNat]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  rw [hp, ← Real.rpow_natCast x 2, ← Real.rpow_sub hx]
  norm_num

theorem tendsto_middle_decay (b : ℝ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => (2 * x + 1) * Real.exp (-b * x ^ (1 / 5 : ℝ))) atTop (𝓝 0) := by
  have hroot := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)
  have hp (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 5 : ℝ)) ^ (5 : ℝ) = x := by
    rw [← Real.rpow_mul hx]
    norm_num
  have hweighted : Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ (1 / 5 : ℝ))) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 b hb).comp hroot
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_def, hp x hx]
  have hbare : Tendsto (fun x : ℝ => Real.exp (-b * x ^ (1 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_zero, one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 b hb).comp hroot
  have hsum := (hweighted.const_mul 2).add hbare
  simp only [mul_zero, zero_add] at hsum
  apply hsum.congr'
  filter_upwards with x using by ring

theorem eventually_middle_parameters (α τ : ℝ) (hα : 0 < α) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ C : ℝ, α * N ≤ C →
      (2 * N + 1 : ℝ) *
        Real.exp (-(8 * τ * C * ((N : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ) ^ 2)) ≤ 1 / 4 := by
  have hlim := (tendsto_middle_decay (8 * τ * α) (by positivity)).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (2 * N + 1 : ℝ) * Real.exp (-(8 * τ * α) * (N : ℝ) ^ (1 / 5 : ℝ)) < 1 / 4 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with N hNlarge hN C hC
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpower := Real.rpow_nonneg hNR.le (3 / 5 : ℝ)
  have hexponent : (8 * τ * α) * (N : ℝ) ^ (1 / 5 : ℝ) ≤
      8 * τ * C * ((N : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ) ^ 2 := by
    calc
      _ = 8 * τ * (α * N) * ((N : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ) ^ 2 := by
        rw [← middle_exponent_identity (N : ℝ) hNR]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) (sq_nonneg _))
        (sq_nonneg _)
  have he := Real.exp_le_exp.mpr (neg_le_neg hexponent)
  have hbound := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * N + 1)
  exact hbound.trans (by simpa only [neg_mul] using hNlarge.le)

theorem prime_power_cleanup {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ F ⊆ A,
      (∀ q : ℕ, IsPrimePow q → (∃ n ∈ F, q ∣ n) →
        η ≤ (q : ℝ) * (reciprocalSum (F.filter (fun n => q ∣ n)) : ℝ)) ∧
      (reciprocalSum A : ℝ) - (reciprocalSum F : ℝ) ≤
        η * ∑ q ∈ (Finset.Icc 1 N).filter IsPrimePow, (1 : ℝ) / q := by
  classical
  let S := (Finset.Icc 1 N).filter IsPrimePow
  obtain ⟨F, hFA, hrich, hloss⟩ := clean_divisor_groups η hη S
    (fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1) A
  refine ⟨F, hFA, ?_, ?_⟩
  · intro q hqpp hqF
    obtain ⟨n, hnF, hqn⟩ := hqF
    have hnN := Finset.mem_Icc.mp (hA (hFA hnF))
    have hqS : q ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hqpp.pos, (Nat.le_of_dvd hnN.1 hqn).trans hnN.2⟩, hqpp⟩
    rcases hrich q hqS with he | hg
    · have hnlocal : n ∈ F.filter (fun n => q ∣ n) := Finset.mem_filter.mpr ⟨hnF, hqn⟩
      rw [he] at hnlocal
      exact False.elim (Finset.notMem_empty n hnlocal)
    · simpa only [reciprocalSum_real] using hg
  · simpa only [reciprocalSum_real] using hloss

theorem divisor_class_survives_small_loss (A F : Finset ℕ) (q : ℕ) (hFA : F ⊆ A)
    (hloss : (reciprocalSum A : ℝ) - (reciprocalSum F : ℝ) <
      (reciprocalSum (A.filter (fun n => q ∣ n)) : ℝ)) :
    ∃ n ∈ F, q ∣ n := by
  classical
  by_contra hnone
  have hsub : A.filter (fun n => q ∣ n) ⊆ A \ F := by
    intro n hn
    have hh := Finset.mem_filter.mp hn
    exact Finset.mem_sdiff.mpr ⟨hh.1, fun hnF => hnone ⟨n, hnF, hh.2⟩⟩
  have hm : (reciprocalSum (A.filter (fun n => q ∣ n)) : ℝ) ≤ (reciprocalSum (A \ F) : ℝ) := by
    rw [reciprocalSum_real, reciprocalSum_real]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn hnnot
    positivity
  have hsplit : (reciprocalSum (A \ F) : ℝ) + (reciprocalSum F : ℝ) = (reciprocalSum A : ℝ) := by
    simp only [reciprocalSum_real]
    exact Finset.sum_sdiff hFA
  linarith

theorem divisor_dvd_lcm_of_primePower_classes (b : ℕ) (F : Finset ℕ)
    (hclasses : ∀ q : ℕ, IsPrimePow q → q ∣ b → ∃ n ∈ F, q ∣ n) :
    b ∣ F.lcm id := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hk : k = 0
  · simp [hk]
  · have hpp : IsPrimePow (p ^ k) := IsPrimePow.pow hp.isPrimePow hk
    obtain ⟨n, hn, hpn⟩ := hclasses (p ^ k) hpp hpk
    exact hpn.trans (Finset.dvd_lcm hn)

theorem eventually_primePower_reciprocal_bound :
    ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ (Finset.Icc 1 N).filter IsPrimePow, (1 : ℝ) / q) ≤
        2 * Real.log (Real.log N) := by
  obtain ⟨b, hb⟩ := prime_power_reciprocal
  obtain ⟨C, hC, hbound⟩ := hb.exists_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hbound.bound,
    tendsto_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_coe_at_top.eventually (eventually_ge_atTop (|b| + C))]
      with N hest hlog hloglog
  have hlogpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog
  have hh : |(∑ q ∈ (Finset.Icc 1 N).filter IsPrimePow, (q : ℝ)⁻¹) -
      (Real.log (Real.log N) + b)| ≤ C * (Real.log N)⁻¹ := by
    simpa only [Nat.floor_natCast, Real.norm_eq_abs, abs_inv, abs_of_pos hlogpos] using hest
  have hinv : (Real.log N)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one hlog
  have hupper := (abs_le.mp hh).2
  have hscale := mul_le_mul_of_nonneg_left hinv hC.le
  have hbabs := le_abs_self b
  simp only [one_div]
  linarith

theorem tendsto_primePower_cleanup_budget :
    Tendsto (fun N : ℕ =>
      (∑ q ∈ (Finset.Icc 1 N).filter IsPrimePow, (1 : ℝ) / q) /
        (Real.log (Real.log N)) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => 2 / Real.log (Real.log N)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      (tendsto_log_log_coe_at_top.inv_tendsto_atTop.const_mul 2)
  apply squeeze_zero' ?_ ?_ hlim
  · exact Filter.Eventually.of_forall (fun N => by
      apply div_nonneg
      · exact Finset.sum_nonneg (fun q hq => by positivity)
      · positivity)
  · filter_upwards [eventually_primePower_reciprocal_bound,
      tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hS hL
    apply (div_le_div_iff₀ (sq_pos_of_pos hL) hL).mpr
    nlinarith [mul_le_mul_of_nonneg_right hS hL.le]

theorem exists_prime_power_cleaning_sequence (A : ℕ → Finset ℕ)
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N) :
    ∃ F : ℕ → Finset ℕ,
      (∀ N, F N ⊆ A N) ∧
      (∀ N q, IsPrimePow q → (∃ n ∈ F N, q ∣ n) →
        ((Real.log (Real.log N)) ^ 2)⁻¹ ≤
          (q : ℝ) * (reciprocalSum ((F N).filter (fun n => q ∣ n)) : ℝ)) ∧
      Tendsto (fun N => (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ)) atTop (𝓝 0) := by
  classical
  choose F hSub hRich hLoss using fun N => prime_power_cleanup (A N) (hA N)
    (((Real.log (Real.log N)) ^ 2)⁻¹) (by positivity)
  refine ⟨F, hSub, hRich, ?_⟩
  apply squeeze_zero ?_ ?_ tendsto_primePower_cleanup_budget
  · intro N
    rw [sub_nonneg, reciprocalSum_real, reciprocalSum_real]
    apply Finset.sum_le_sum_of_subset_of_nonneg (hSub N)
    intro n hn hnnot
    positivity
  · intro N
    simpa only [div_eq_mul_inv, mul_comm] using hLoss N

theorem cleaning_preserves_reciprocal_limit (A F : ℕ → Finset ℕ) (r : ℝ)
    (hA : Tendsto (fun N => (reciprocalSum (A N) : ℝ)) atTop (𝓝 r))
    (hLoss : Tendsto (fun N =>
      (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => (reciprocalSum (F N) : ℝ)) atTop (𝓝 r) := by
  have hh := hA.sub hLoss
  simpa only [sub_zero, sub_sub_cancel] using hh

theorem eventually_divisor_class_survives (A F : ℕ → Finset ℕ) (q : ℕ) (c : ℝ)
    (hSub : ∀ N, F N ⊆ A N) (hc : 0 < c)
    (hLocal : Tendsto (fun N =>
      (reciprocalSum ((A N).filter (fun n => q ∣ n)) : ℝ)) atTop (𝓝 c))
    (hLoss : Tendsto (fun N =>
      (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, ∃ n ∈ F N, q ∣ n := by
  have hLow := hLocal.eventually (Ioi_mem_nhds (by linarith : c / 2 < c))
  have hSmall := hLoss.eventually (Iio_mem_nhds (half_pos hc))
  filter_upwards [hLow, hSmall] with N hNlocal hNloss
  exact divisor_class_survives_small_loss (A N) (F N) q (hSub N) (hNloss.trans hNlocal)

theorem eventually_denominator_dvd_cleaned_lcm (A F : ℕ → Finset ℕ) (b : ℕ)
    (hb : 0 < b) (hSub : ∀ N, F N ⊆ A N)
    (hLocal : ∀ q : ℕ, IsPrimePow q → q ∣ b → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun N => (reciprocalSum ((A N).filter (fun n => q ∣ n)) : ℝ)) atTop (𝓝 c))
    (hLoss : Tendsto (fun N =>
      (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, b ∣ (F N).lcm id := by
  classical
  let S := b.divisors.filter IsPrimePow
  have hClasses : ∀ q ∈ S, ∀ᶠ N : ℕ in atTop, ∃ n ∈ F N, q ∣ n := by
    intro q hq
    have hh := Finset.mem_filter.mp hq
    have hqb := (Nat.mem_divisors.mp hh.1).1
    obtain ⟨c, hc, hlimit⟩ := hLocal q hh.2 hqb
    exact eventually_divisor_class_survives A F q c hSub hc hlimit hLoss
  have hAll := (Filter.eventually_all_finset S).mpr hClasses
  filter_upwards [hAll] with N hN
  apply divisor_dvd_lcm_of_primePower_classes b (F N)
  intro q hqpp hqb
  exact hN q (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqb, hb.ne'⟩, hqpp⟩)

theorem cleaning_preserves_card_density (A F : ℕ → Finset ℕ) (α : ℝ)
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N) (hSub : ∀ N, F N ⊆ A N)
    (hDensity : Tendsto (fun N => (A N).card / (N : ℝ)) atTop (𝓝 α))
    (hLoss : Tendsto (fun N =>
      (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => (F N).card / (N : ℝ)) atTop (𝓝 α) := by
  have hDifference : Tendsto (fun N => ((A N).card - (F N).card : ℝ) / N) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hLoss
    · exact Filter.Eventually.of_forall (fun N => div_nonneg
        (sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card (hSub N))) (Nat.cast_nonneg N))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      have hcard := card_le_N_mul_reciprocalSum ((Finset.sdiff_subset : A N \ F N ⊆ A N).trans (hA N))
      have hcardsNat : (A N \ F N).card + (F N).card = (A N).card := by
        simpa using (Finset.sum_sdiff (hSub N) (f := fun _ : ℕ => (1 : ℕ)))
      have hcards : ((A N \ F N).card : ℝ) + (F N).card = (A N).card := by exact_mod_cast hcardsNat
      have hsplit : (reciprocalSum (A N \ F N) : ℝ) + (reciprocalSum (F N) : ℝ) =
          (reciprocalSum (A N) : ℝ) := by
        simp only [reciprocalSum_real]
        exact Finset.sum_sdiff (hSub N)
      have hsumdiff : (reciprocalSum (A N \ F N) : ℝ) =
          (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ) := by linarith
      have hcarddiff : ((A N \ F N).card : ℝ) = (A N).card - (F N).card := by linarith
      rw [hsumdiff, hcarddiff] at hcard
      exact (div_le_iff₀ hNR).mpr (by simpa only [mul_comm] using hcard)
  simpa only [sub_zero, sub_div, sub_sub_cancel] using hDensity.sub hDifference

open scoped Classical

noncomputable def primePowerRecipSum (x : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, (1 : ℝ) / q

noncomputable def primePowerTail (N : ℕ) (S : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 N).filter (fun q : ℕ => IsPrimePow q ∧ S < (q : ℝ)), (1 : ℝ) / q

def PrimePowerSmooth (S : ℝ) (n : ℕ) : Prop :=
  ∀ q : ℕ, IsPrimePow q → q ∣ n → (q : ℝ) ≤ S

theorem exists_primePower_mertens_limit :
    ∃ b : ℝ, Tendsto (fun x : ℝ => primePowerRecipSum x - (Real.log (Real.log x) + b))
      atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := prime_power_reciprocal
  refine ⟨b, ?_⟩
  have hlim : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  simpa only [primePowerRecipSum, one_div] using hb.trans_tendsto hlim

theorem primePowerTail_eq_difference {N : ℕ} {S : ℝ} (hS : 0 ≤ S) (hSN : S ≤ N) :
    primePowerTail N S = primePowerRecipSum (N : ℝ) - primePowerRecipSum S := by
  classical
  let P := (Finset.Icc 1 N).filter IsPrimePow
  have hlow : P.filter (fun q : ℕ => (q : ℝ) ≤ S) = (Finset.Icc 1 ⌊S⌋₊).filter IsPrimePow := by
    ext q
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hq1, hqN⟩, hqpp⟩, hqS⟩
      exact ⟨⟨hq1, (Nat.le_floor_iff hS).mpr hqS⟩, hqpp⟩
    · rintro ⟨⟨hq1, hqS⟩, hqpp⟩
      have hqSR := (Nat.le_floor_iff hS).mp hqS
      exact ⟨⟨⟨hq1, by exact_mod_cast hqSR.trans hSN⟩, hqpp⟩, hqSR⟩
  have hhigh : P.filter (fun q : ℕ => ¬ (q : ℝ) ≤ S) =
      (Finset.Icc 1 N).filter (fun q : ℕ => IsPrimePow q ∧ S < (q : ℝ)) := by
    ext q
    simp only [P, Finset.mem_filter, not_le, and_assoc]
  have hsum := Finset.sum_filter_add_sum_filter_not P (fun q => (q : ℝ) ≤ S) (fun q => (1 : ℝ) / q)
  rw [hlow, hhigh] at hsum
  unfold primePowerTail primePowerRecipSum
  rw [Nat.floor_natCast]
  linarith only [hsum]

theorem tendsto_primePowerTail (S : ℕ → ℝ)
    (hS : Tendsto S atTop atTop) (hSN : ∀ᶠ N : ℕ in atTop, S N ≤ N)
    (hLogs : Tendsto (fun N : ℕ => Real.log (Real.log N) - Real.log (Real.log (S N))) atTop (𝓝 0)) :
    Tendsto (fun N => primePowerTail N (S N)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_primePower_mertens_limit
  have hNerr := hb.comp tendsto_natCast_atTop_atTop
  have hSerr := hb.comp hS
  have hlim := (hNerr.sub hSerr).add hLogs
  simp only [sub_zero, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [hSN, hS.eventually (eventually_ge_atTop (0 : ℝ))] with N hNS hS0
  rw [primePowerTail_eq_difference hS0 hNS]
  dsimp [Function.comp_def]
  ring

theorem card_divisible_interval (N q : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 N).filter (fun n => q ∣ n)).card = N / q := by
  have hcard : (Finset.Icc 1 (N / q)).card = N / q := by simp
  rw [← hcard]
  refine (Finset.card_bij (fun n _ => n * q) ?_ ?_ ?_).symm
  · intro n hn
    have hi := Finset.mem_Icc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨one_le_mul hi.1 hq, (Nat.le_div_iff_mul_le hq).mp hi.2⟩, dvd_mul_left _ _⟩
  · intro n hn m hm heq
    exact Nat.eq_of_mul_eq_mul_right hq (by simpa only [mul_comm] using heq)
  · intro n hn
    obtain ⟨hnI, hqn⟩ := Finset.mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hqn
    have hi := Finset.mem_Icc.mp hnI
    refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by simp only [mul_comm]⟩
    · exact Nat.succ_le_of_lt (Nat.pos_of_mul_pos_left hi.1)
    · exact (Nat.le_div_iff_mul_le hq).mpr (by simpa only [mul_comm] using hi.2)

theorem nonsmooth_card_bound {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (S : ℝ) :
    ((A.filter (fun n => ¬ PrimePowerSmooth S n)).card : ℝ) ≤ N * primePowerTail N S := by
  classical
  let T := (Finset.Icc 1 N).filter (fun q : ℕ => IsPrimePow q ∧ S < (q : ℝ))
  have hcover : A.filter (fun n => ¬ PrimePowerSmooth S n) ⊆
      T.biUnion (fun q => (Finset.Icc 1 N).filter (fun n => q ∣ n)) := by
    intro n hn
    obtain ⟨hnA, hbad⟩ := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp (hA hnA)
    have hex : ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧ S < (q : ℝ) := by
      simpa only [PrimePowerSmooth, not_forall, not_imp, not_le, exists_prop] using hbad
    obtain ⟨q, hqpp, hqn, hqS⟩ := hex
    apply Finset.mem_biUnion.mpr
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hqpp.pos, (Nat.le_of_dvd hnI.1 hqn).trans hnI.2⟩, hqpp, hqS⟩,
      Finset.mem_filter.mpr ⟨hA hnA, hqn⟩⟩
  have hcard : (A.filter (fun n => ¬ PrimePowerSmooth S n)).card ≤
      ∑ q ∈ T, ((Finset.Icc 1 N).filter (fun n => q ∣ n)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ q ∈ T, (((Finset.Icc 1 N).filter (fun n => q ∣ n)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ q ∈ T, (N : ℝ) / q := by
      apply Finset.sum_le_sum
      intro q hq
      rw [card_divisible_interval N q (Finset.mem_filter.mp hq).2.1.pos]
      exact Nat.cast_div_le
    _ = _ := by
      rw [primePowerTail, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring

noncomputable def smoothCutoff (a : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * Real.exp (-a * (Real.log N) ^ (4 / 5 : ℝ))

theorem smoothCutoff_pos (a : ℝ) {N : ℕ} (hN : 0 < N) : 0 < smoothCutoff a N := by
  unfold smoothCutoff
  exact mul_pos (by exact_mod_cast hN) (Real.exp_pos _)

theorem smoothCutoff_le (a : ℝ) (ha : 0 ≤ a) (N : ℕ) : smoothCutoff a N ≤ N := by
  have hpower : 0 ≤ (Real.log N) ^ (4 / 5 : ℝ) := Real.rpow_nonneg (log_nat_nonneg N) _
  have he : Real.exp (-a * (Real.log N) ^ (4 / 5 : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha hpower])
  simpa only [smoothCutoff, mul_one] using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)

theorem log_smoothCutoff (a : ℝ) {N : ℕ} (hN : 0 < N) :
    Real.log (smoothCutoff a N) = Real.log N - a * (Real.log N) ^ (4 / 5 : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [smoothCutoff, Real.log_mul hNR.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

theorem tendsto_log_smoothCutoff_ratio (a : ℝ) :
    Tendsto (fun N : ℕ => Real.log (smoothCutoff a N) / Real.log N) atTop (𝓝 1) := by
  have hpower : Tendsto (fun N : ℕ => (Real.log N) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_log_coe_at_top
  have hlim : Tendsto (fun N : ℕ => 1 - a * (Real.log N) ^ (-(1 / 5 : ℝ))) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hpower.const_mul a)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hlog := Real.log_pos hNR
  have hp : (Real.log N) ^ (4 / 5 : ℝ) / Real.log N =
      (Real.log N) ^ (-(1 / 5 : ℝ)) := by
    rw [show (-(1 / 5 : ℝ)) = (4 / 5 : ℝ) - 1 by norm_num,
      Real.rpow_sub hlog, Real.rpow_one]
  rw [log_smoothCutoff a (Nat.zero_lt_of_lt hN), sub_div, div_self hlog.ne', mul_div_assoc, hp]

theorem tendsto_log_smoothCutoff (a : ℝ) :
    Tendsto (fun N : ℕ => Real.log (smoothCutoff a N)) atTop atTop := by
  have hratio := (tendsto_log_smoothCutoff_ratio a).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hLower : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) * Real.log N ≤ Real.log (smoothCutoff a N) := by
    filter_upwards [hratio, eventually_gt_atTop (1 : ℕ)] with N hNratio hN
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    exact ((lt_div_iff₀ hlog).mp hNratio).le
  exact tendsto_atTop_mono' atTop hLower
    ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr tendsto_log_coe_at_top)

theorem tendsto_smoothCutoff (a : ℝ) : Tendsto (smoothCutoff a) atTop atTop := by
  have hlim := Real.tendsto_exp_atTop.comp (tendsto_log_smoothCutoff a)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact Real.exp_log (smoothCutoff_pos a hN)

theorem tendsto_smoothCutoff_loglog_difference (a : ℝ) :
    Tendsto (fun N : ℕ => Real.log (Real.log N) - Real.log (Real.log (smoothCutoff a N)))
      atTop (𝓝 0) := by
  have hlim := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
    (tendsto_log_smoothCutoff_ratio a)).neg
  simp only [Real.log_one, neg_zero] at hlim
  apply hlim.congr'
  filter_upwards [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
    (tendsto_log_smoothCutoff a).eventually (eventually_gt_atTop (0 : ℝ))] with N hN hS
  dsimp only [Function.comp_def]
  rw [Real.log_div hS.ne' hN.ne']
  ring

theorem tendsto_primePowerTail_smoothCutoff (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun N => primePowerTail N (smoothCutoff a N)) atTop (𝓝 0) := by
  exact tendsto_primePowerTail (smoothCutoff a) (tendsto_smoothCutoff a)
    (Filter.Eventually.of_forall (smoothCutoff_le a ha)) (tendsto_smoothCutoff_loglog_difference a)

theorem reciprocalSum_le_card_div_min (A : Finset ℕ) (M : ℝ) (hM : 0 < M)
    (hmin : ∀ n ∈ A, M ≤ (n : ℝ)) : (reciprocalSum A : ℝ) ≤ A.card / M := by
  rw [reciprocalSum_real]
  calc
    _ ≤ ∑ _n ∈ A, (1 : ℝ) / M := Finset.sum_le_sum
      (fun n hn => one_div_le_one_div_of_le hM (hmin n hn))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem tendsto_nonsmooth_density (A : ℕ → Finset ℕ)
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun N => ((A N).filter (fun n => ¬ PrimePowerSmooth (smoothCutoff a N) n)).card / (N : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (tendsto_primePowerTail_smoothCutoff a ha)
  · exact Filter.Eventually.of_forall (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hh := nonsmooth_card_bound (A N) (hA N) (smoothCutoff a N)
    exact (div_le_iff₀ hNR).mpr (by simpa only [mul_comm] using hh)

theorem tendsto_nonsmooth_reciprocal (A : ℕ → Finset ℕ)
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N) (m : ℝ) (hm : 0 < m)
    (hmin : ∀ᶠ N : ℕ in atTop, ∀ n ∈ A N, m * N ≤ (n : ℝ)) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun N => (reciprocalSum ((A N).filter (fun n =>
      ¬ PrimePowerSmooth (smoothCutoff a N) n)) : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N =>
      (((A N).filter (fun n => ¬ PrimePowerSmooth (smoothCutoff a N) n)).card / (N : ℝ)) / m)
      atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_nonsmooth_density A hA a ha).div_const m
  apply squeeze_zero' ?_ ?_ hlim
  · apply Filter.Eventually.of_forall
    intro N
    exact_mod_cast reciprocalSum_nonneg
      ((A N).filter (fun n => ¬ PrimePowerSmooth (smoothCutoff a N) n))
  · filter_upwards [hmin, eventually_gt_atTop (0 : ℕ)] with N hNmin hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hh := reciprocalSum_le_card_div_min
      ((A N).filter (fun n => ¬ PrimePowerSmooth (smoothCutoff a N) n)) (m * N) (mul_pos hm hNR)
      (fun n hn => hNmin n (Finset.mem_filter.mp hn).1)
    rw [mul_comm m (N : ℝ), div_mul_eq_div_div] at hh
    exact hh

theorem exists_smooth_cleaning_sequence (A : ℕ → Finset ℕ)
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N) (m : ℝ) (hm : 0 < m)
    (hmin : ∀ᶠ N : ℕ in atTop, ∀ n ∈ A N, m * N ≤ (n : ℝ)) (a : ℝ) (ha : 0 ≤ a) :
    ∃ F : ℕ → Finset ℕ, (∀ N, F N ⊆ A N) ∧
      (∀ N n, n ∈ F N → PrimePowerSmooth (smoothCutoff a N) n) ∧
      Tendsto (fun N => (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ)) atTop (𝓝 0) := by
  classical
  let F := fun N => (A N).filter (PrimePowerSmooth (smoothCutoff a N))
  refine ⟨F, fun N => Finset.filter_subset _ _, fun N n hn => (Finset.mem_filter.mp hn).2, ?_⟩
  have hlim := tendsto_nonsmooth_reciprocal A hA m hm hmin a ha
  have heq (N : ℕ) : (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ) =
      (reciprocalSum ((A N).filter (fun n => ¬ PrimePowerSmooth (smoothCutoff a N) n)) : ℝ) := by
    have hh := Finset.sum_filter_add_sum_filter_not (A N) (PrimePowerSmooth (smoothCutoff a N))
      (fun n => (1 : ℝ) / n)
    simp only [reciprocalSum_real]
    dsimp [F]
    linarith only [hh]
  simpa only [heq] using hlim

noncomputable def primePowerMultiplicity (N n : ℕ) : ℕ :=
  (((Finset.Icc 1 N).filter IsPrimePow).filter (fun q => q ∣ n)).card

theorem primePowerMultiplicity_sum (N : ℕ) (A : Finset ℕ) :
    (∑ n ∈ A, (primePowerMultiplicity N n : ℝ)) =
      ∑ q ∈ (Finset.Icc 1 N).filter IsPrimePow, ((A.filter (fun n => q ∣ n)).card : ℝ) := by
  simp only [primePowerMultiplicity, Finset.natCast_card_filter]
  exact Finset.sum_comm

theorem primePowerMultiplicity_first_moment {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    (∑ n ∈ A, (primePowerMultiplicity N n : ℝ)) ≤ N * primePowerRecipSum (N : ℝ) := by
  rw [primePowerMultiplicity_sum]
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 N).filter IsPrimePow, (N : ℝ) / q := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hsub : A.filter (fun n => q ∣ n) ⊆ (Finset.Icc 1 N).filter (fun n => q ∣ n) :=
        Finset.filter_subset_filter _ hA
      have hh : ((A.filter (fun n => q ∣ n)).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun n => q ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      rw [card_divisible_interval N q hqpos] at hh
      exact hh.trans Nat.cast_div_le
    _ = _ := by
      rw [primePowerRecipSum, Nat.floor_natCast, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring

theorem many_primePowers_card_bound {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (T : ℝ) (hT : 0 < T) :
    ((A.filter (fun n => T < (primePowerMultiplicity N n : ℝ))).card : ℝ) ≤
      N * primePowerRecipSum (N : ℝ) / T := by
  have hsum : T * ((A.filter (fun n => T < (primePowerMultiplicity N n : ℝ))).card : ℝ) ≤
      ∑ n ∈ A, (primePowerMultiplicity N n : ℝ) := by
    calc
      _ = ∑ _n ∈ A.filter (fun n => T < (primePowerMultiplicity N n : ℝ)), T := by simp [mul_comm]
      _ ≤ ∑ n ∈ A.filter (fun n => T < (primePowerMultiplicity N n : ℝ)),
          (primePowerMultiplicity N n : ℝ) :=
        Finset.sum_le_sum (fun n hn => (Finset.mem_filter.mp hn).2.le)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n hn hnnot => Nat.cast_nonneg _)
  apply (le_div_iff₀ hT).mpr
  calc
    _ = T * ((A.filter (fun n => T < (primePowerMultiplicity N n : ℝ))).card : ℝ) := mul_comm _ _
    _ ≤ _ := hsum
    _ ≤ _ := primePowerMultiplicity_first_moment A hA

theorem tendsto_many_primePowers_density (A : ℕ → Finset ℕ)
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N) :
    Tendsto (fun N => ((A N).filter (fun n =>
      (Real.log (Real.log N)) ^ 2 < (primePowerMultiplicity N n : ℝ))).card / (N : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ tendsto_primePower_cleanup_budget
  · exact Filter.Eventually.of_forall (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hN hL
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hh := many_primePowers_card_bound (A N) (hA N)
      ((Real.log (Real.log N)) ^ 2) (sq_pos_of_pos hL)
    apply (div_le_iff₀ hNR).mpr
    rw [primePowerRecipSum, Nat.floor_natCast] at hh
    convert hh using 1
    ring

theorem reciprocal_limit_zero_of_card_density (B : ℕ → Finset ℕ) (m : ℝ) (hm : 0 < m)
    (hmin : ∀ᶠ N : ℕ in atTop, ∀ n ∈ B N, m * N ≤ (n : ℝ))
    (hCard : Tendsto (fun N => (B N).card / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => (reciprocalSum (B N) : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N => ((B N).card / (N : ℝ)) / m) atTop (𝓝 0) := by
    simpa only [zero_div] using hCard.div_const m
  apply squeeze_zero' ?_ ?_ hlim
  · exact Filter.Eventually.of_forall (fun N => by exact_mod_cast reciprocalSum_nonneg (B N))
  · filter_upwards [hmin, eventually_gt_atTop (0 : ℕ)] with N hNmin hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hh := reciprocalSum_le_card_div_min (B N) (m * N) (mul_pos hm hNR) hNmin
    rw [mul_comm m (N : ℝ), div_mul_eq_div_div] at hh
    exact hh

theorem exists_multiplicity_cleaning_sequence (A : ℕ → Finset ℕ)
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N) (m : ℝ) (hm : 0 < m)
    (hmin : ∀ᶠ N : ℕ in atTop, ∀ n ∈ A N, m * N ≤ (n : ℝ)) :
    ∃ F : ℕ → Finset ℕ, (∀ N, F N ⊆ A N) ∧
      (∀ N n, n ∈ F N → (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2) ∧
      Tendsto (fun N => (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ)) atTop (𝓝 0) := by
  classical
  let F := fun N => (A N).filter (fun n =>
    (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2)
  let B := fun N => (A N).filter (fun n =>
    (Real.log (Real.log N)) ^ 2 < (primePowerMultiplicity N n : ℝ))
  have hBmin : ∀ᶠ N : ℕ in atTop, ∀ n ∈ B N, m * N ≤ (n : ℝ) := by
    filter_upwards [hmin] with N hN n hn
    exact hN n (Finset.mem_filter.mp hn).1
  have hlim := reciprocal_limit_zero_of_card_density B m hm hBmin (tendsto_many_primePowers_density A hA)
  refine ⟨F, fun N => Finset.filter_subset _ _, fun N n hn => (Finset.mem_filter.mp hn).2, ?_⟩
  have heq (N : ℕ) : (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ) =
      (reciprocalSum (B N) : ℝ) := by
    have hh := Finset.sum_filter_add_sum_filter_not (A N)
      (fun n => (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2) (fun n => (1 : ℝ) / n)
    simp only [not_le] at hh
    simp only [reciprocalSum_real]
    dsimp [F, B]
    linarith only [hh]
  simpa only [heq] using hlim

theorem exists_regular_cleaning_sequence (A : ℕ → Finset ℕ)
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N) (m : ℝ) (hm : 0 < m)
    (hmin : ∀ᶠ N : ℕ in atTop, ∀ n ∈ A N, m * N ≤ (n : ℝ)) (a : ℝ) (ha : 0 ≤ a) :
    ∃ F : ℕ → Finset ℕ, (∀ N, F N ⊆ A N) ∧
      (∀ N n, n ∈ F N → PrimePowerSmooth (smoothCutoff a N) n) ∧
      (∀ N n, n ∈ F N → (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2) ∧
      (∀ N q, IsPrimePow q → (∃ n ∈ F N, q ∣ n) →
        ((Real.log (Real.log N)) ^ 2)⁻¹ ≤
          (q : ℝ) * (reciprocalSum ((F N).filter (fun n => q ∣ n)) : ℝ)) ∧
      Tendsto (fun N => (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨S, hSA, hSmooth, hLossAS⟩ := exists_smooth_cleaning_sequence A hA m hm hmin a ha
  have hS : ∀ N, S N ⊆ Finset.Icc 1 N := fun N => (hSA N).trans (hA N)
  have hSmin : ∀ᶠ N : ℕ in atTop, ∀ n ∈ S N, m * N ≤ (n : ℝ) := by
    filter_upwards [hmin] with N hN n hn
    exact hN n (hSA N hn)
  obtain ⟨B, hBS, hMultiplicity, hLossSB⟩ := exists_multiplicity_cleaning_sequence S hS m hm hSmin
  have hB : ∀ N, B N ⊆ Finset.Icc 1 N := fun N => (hBS N).trans (hS N)
  obtain ⟨F, hFB, hRich, hLossBF⟩ := exists_prime_power_cleaning_sequence B hB
  refine ⟨F, fun N => (hFB N).trans ((hBS N).trans (hSA N)),
    fun N n hn => hSmooth N n (hBS N (hFB N hn)),
    fun N n hn => hMultiplicity N n (hFB N hn), hRich, ?_⟩
  have hlim := (hLossAS.add hLossSB).add hLossBF
  simp only [zero_add] at hlim
  apply hlim.congr'
  filter_upwards with N using by ring

end Erdos319Formal
