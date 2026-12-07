import Conjectures.Erdos.P501V2.Flypitch4.RandomAlgebra
import Conjectures.Erdos.P501V2.Flypitch4.Zfc

open scoped Cardinal
open Flypitch

universe u

namespace bSet







section cardinal_inequalities

variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹] (H_ccc : CCC 𝔹)

include H_ccc in
lemma cardinal_inequality_of_regular_of_CCC (κ₁ κ₂ : Cardinal)
    (_H_reg₁ : Cardinal.IsRegular κ₁) (H_reg₂ : Cardinal.IsRegular κ₂)
    (H_inf : Cardinal.aleph0 ≤ κ₁) (H_lt : κ₁ < κ₂) {Γ : 𝔹} :
    Γ ≤ (larger_than (check (PSet.card_ex κ₁)) (check (PSet.card_ex κ₂)))ᶜ := by
  apply le_neg_of_inf_eq_bot
  rw [inf_comm]
  rw [eq_bot_iff]
  by_contra H_nonzero
  rw [← bot_lt_iff_not_le_bot] at H_nonzero
  have H_larger : Γ ⊓ larger_than (check (PSet.card_ex κ₁)) (check (PSet.card_ex κ₂)) ≤
      larger_than (check (PSet.card_ex κ₁)) (check (PSet.card_ex κ₂)) := inf_le_right
  rcases AE_of_check_larger_than_check H_nonzero H_larger
    (PSet.exists_mem_of_regular H_reg₂) with ⟨f, Hf⟩
  obtain ⟨g, g_spec⟩ := Classical.axiomOfChoice Hf
  have H_inf₁ : Cardinal.aleph0 ≤ #((PSet.card_ex κ₁).Type) := by simp [H_inf]
  have H_lt₁ : #((PSet.card_ex κ₁).Type) < #((PSet.card_ex κ₂).Type) := by
    rw [@PSet.mk_type_mk_eq'' κ₁ H_inf, @PSet.mk_type_mk_eq'' κ₂ (le_of_lt (H_inf.trans_lt H_lt))]
    exact H_lt
  have H_inj₂₁ : ∀ i j, i ≠ j →
      ¬ PSet.Equiv ((PSet.card_ex κ₂).Func i) ((PSet.card_ex κ₂).Func j) :=
    fun i j h => PSet.ordinalMk_inj _ _ _ h
  have H_ex : ∃ ξ : (PSet.card_ex κ₁).Type, Cardinal.aleph0 < #↥(g⁻¹' {ξ}) := by
    apply uncountable_fiber_of_regular' κ₁ κ₂ H_inf H_lt H_reg₂.cof_ord
    · exact @PSet.mk_type_mk_eq'' κ₁ H_inf
    · exact @PSet.mk_type_mk_eq'' κ₂ (le_of_lt (H_inf.trans_lt H_lt))
  exact absurd H_ccc (not_CCC_of_uncountable_fiber (PSet.card_ex κ₁) (PSet.card_ex κ₂)
    H_inf₁ H_lt₁ H_inj₂₁ f g g_spec H_ex)

include H_ccc in
lemma aleph0_lt_aleph1_bSet_of_CCC : (⊤ : 𝔹) ≤
    (larger_than omega (check (PSet.card_ex (Cardinal.aleph 1))))ᶜ := by
  apply le_neg_of_inf_eq_bot
  rw [inf_comm, eq_bot_iff]
  by_contra H_nonzero
  rw [← bot_lt_iff_not_le_bot] at H_nonzero
  rcases AE_of_check_larger_than_check H_nonzero (le_trans inf_le_right (le_refl _))
    (PSet.exists_mem_of_regular PSet.is_regular_aleph_one) with ⟨f, Hf⟩
  obtain ⟨g, g_spec⟩ := Classical.axiomOfChoice Hf
  suffices h : ¬ CCC 𝔹 from absurd H_ccc h
  have H_omega_card : #(PSet.omega.Type) = Cardinal.aleph0 := PSet.mk_omega_eq_mk_omega
  have H_aleph1_card : #((PSet.card_ex (Cardinal.aleph 1)).Type) = Cardinal.aleph 1 :=
    @PSet.mk_type_mk_eq'' (Cardinal.aleph 1) (Cardinal.aleph0_le_aleph 1)
  have H_inf₁ : Cardinal.aleph0 ≤ #(PSet.omega.Type) := H_omega_card.symm ▸ le_refl _
  have H_lt₁ : #(PSet.omega.Type) < #((PSet.card_ex (Cardinal.aleph 1)).Type) := by
    rw [H_omega_card, H_aleph1_card]; exact Cardinal.aleph0_lt_aleph_one
  have H_inj₂₁ : ∀ i j, i ≠ j →
      ¬ PSet.Equiv ((PSet.card_ex (Cardinal.aleph 1)).Func i)
                   ((PSet.card_ex (Cardinal.aleph 1)).Func j) :=
    fun i j h => PSet.ordinalMk_inj _ _ _ h
  have H_ex : ∃ ξ : PSet.omega.Type, Cardinal.aleph0 < #↥(g⁻¹' {ξ}) :=
    uncountable_fiber_of_regular' (Cardinal.aleph 0) (Cardinal.aleph 1)
      (Cardinal.aleph0_le_aleph 0)
      (by rw [Cardinal.aleph_lt_aleph]; exact zero_lt_one)
      PSet.is_regular_aleph_one.cof_ord
      PSet.omega.Type (H_omega_card.trans Cardinal.aleph_zero.symm)
      (PSet.card_ex (Cardinal.aleph 1)).Type H_aleph1_card g
  exact not_CCC_of_uncountable_fiber PSet.omega (PSet.card_ex (Cardinal.aleph 1))
    H_inf₁ H_lt₁ H_inj₂₁ f g g_spec H_ex

include H_ccc in
lemma aleph1_lt_aleph2_bSet_of_CCC : (⊤ : 𝔹) ≤
    (larger_than (check (PSet.card_ex (Cardinal.aleph 1)))
                 (check (PSet.card_ex (Cardinal.aleph 2))))ᶜ :=
  cardinal_inequality_of_regular_of_CCC H_ccc _ _ PSet.is_regular_aleph_one
    PSet.is_regular_aleph_two (Cardinal.aleph0_le_aleph 1) PSet.aleph_one_lt_aleph_two

end cardinal_inequalities








section indep_real


variable {𝔹 : Type} [NontrivialCompleteBooleanAlgebra 𝔹]


def IndepBits (χ : (check (PSet.pSet_aleph2) : bSet 𝔹).type → ℕ → 𝔹) : Prop :=
  ∀ ν₁ ν₂, ν₁ ≠ ν₂ → (⨅ n : ℕ, biimp (χ ν₁ n) (χ ν₂ n)) ≤ ⊥

namespace indep_real

variable (χ : (check (PSet.pSet_aleph2) : bSet 𝔹).type → ℕ → 𝔹)





noncomputable abbrev mk (ν : (check (PSet.pSet_aleph2) : bSet 𝔹).type) : bSet 𝔹 :=
  ⟨ULift ℕ, fun n => of_nat n.down, fun n => χ ν n.down⟩

example (ν) : mk χ ν = @set_of_indicator 𝔹 _ omega (fun n => χ ν n.down) := rfl

@[simp]  lemma mk_type {ν} : (mk χ ν).type = ULift ℕ := rfl

@[simp]  lemma mk_func {ν} {n} : (mk χ ν).func n = of_nat (n.down) := rfl

@[simp]  lemma mk_bval {ν} {n} : (mk χ ν).bval n = χ ν n.down := rfl


lemma definite {ν} {Γ : 𝔹} : Γ ≤ bSet.subset (mk χ ν) (omega) := by
  rw [subset_unfold]
  apply le_iInf; intro i
  rw [← deduction]
  simp only [mk_bval, mk_func]
  exact le_trans inf_le_left (le_trans le_top omega_definite)


lemma definite' {ν} {Γ : 𝔹} : Γ ≤ bSet.mem (mk χ ν) (bv_powerset omega) :=
  bv_powerset_spec.mp (definite χ)


lemma mem_mk {ν} {n : ℕ} : (bSet.mem (of_nat n) (mk χ ν)) = χ ν n := by
  rw [mem_unfold]
  apply le_antisymm
  · apply iSup_le; intro k
    by_cases hk : n = k.down
    · subst hk; simp only [mk_bval, mk_func]; exact inf_le_left
    · simp only [mk_bval, mk_func, of_nat_inj' hk, inf_bot_eq]; exact bot_le
  · apply le_iSup_of_le (ULift.up n)
    simp only [mk_bval, mk_func, bv_eq_refl, inf_top_eq, le_refl]


lemma inj (H_indep : IndepBits χ) {ν₁ ν₂} (H_neq : ν₁ ≠ ν₂) :
    bSet.bv_eq (mk χ ν₁) (mk χ ν₂) ≤ (⊥ : 𝔹) := by
  refine le_trans ?_ (H_indep ν₁ ν₂ H_neq)
  apply le_iInf; intro n
  simp only [biimp]
  apply le_inf
  · rw [← deduction, ← mem_mk χ (ν := ν₁), ← mem_mk χ (ν := ν₂)]
    exact subst_congr_mem_right
  · rw [← deduction, ← mem_mk χ (ν := ν₁), ← mem_mk χ (ν := ν₂), bv_eq_symm]
    exact subst_congr_mem_right



lemma mk_ext : ∀ (i j : (check (PSet.pSet_aleph2) : bSet 𝔹).type),
    bSet.bv_eq ((check (PSet.pSet_aleph2) : bSet 𝔹).func i) ((check (PSet.pSet_aleph2) : bSet 𝔹).func j) ≤
      bSet.bv_eq ((fun x : (check (PSet.pSet_aleph2) : bSet 𝔹).type => mk χ x) i) ((fun x : (check (PSet.pSet_aleph2) : bSet 𝔹).type => mk χ x) j) := by
  intro i j; by_cases h : i = j
  · simp [h]
  · apply poset_yoneda; intro Γ a
    rw [check_func, check_func] at a
    suffices h_bot : bSet.bv_eq ((check (PSet.pSet_aleph2.Func (check_cast i)) : bSet 𝔹)) (check (PSet.pSet_aleph2.Func (check_cast j))) ≤ ⊥ by
      exact le_trans a (le_trans h_bot bot_le)
    rw [le_bot_iff]
    apply check_bv_eq_bot_of_not_equiv
    apply PSet.ordinalMk_inj (Cardinal.aleph 2).ord
    intro H; exact h (by simp [check_cast] at H ⊢; exact H)


noncomputable def neg_CH_func : bSet 𝔹 :=
  @functionMk _ _ (check PSet.pSet_aleph2) (fun x => mk χ x) (mk_ext χ)

set_option maxHeartbeats 400000 in

theorem aleph2_le_powerset_omega (H_indep : IndepBits χ) :
    ⊤ ≤ is_func' (check PSet.pSet_aleph2) (bv_powerset omega) (neg_CH_func χ) ⊓
      is_inj (neg_CH_func χ) := by
  apply le_inf
  · apply le_inf
    · exact functionMk_is_func _ (mk_ext χ)
    · apply le_iInf; intro w₁; rw [← deduction, top_inf_eq]
      rw [mem_unfold]
      apply iSup_le; intro ν
      rw [check_bval_top, top_inf_eq]
      apply le_iSup_of_le (mk χ ν)
      apply le_inf
      · exact le_trans le_top (definite' χ)
      · have h_func_mem : (⊤ : 𝔹) ≤
            bSet.mem (pair ((check PSet.pSet_aleph2).func ν) (mk χ ν)) (neg_CH_func χ) := by
          have := @functionMk_self 𝔹 _ (check PSet.pSet_aleph2) (fun x => mk χ x) (mk_ext χ) ν
          rwa [check_bval_top] at this
        exact bv_rw' (H := le_refl _) (ϕ := fun z => bSet.mem (pair z (mk χ ν)) (neg_CH_func χ))
          (h_congr := B_ext_pair_mem_left) (H_new := le_trans le_top h_func_mem)
  · exact functionMk_inj_of_inj (fun i j h => inj χ H_indep h) (mk_ext χ)

end indep_real




theorem neg_CH_of_CCC_of_indep (H_ccc : CCC 𝔹)
    (χ : (check (PSet.pSet_aleph2) : bSet 𝔹).type → ℕ → 𝔹) (H_indep : IndepBits χ) :
    (⊤ : 𝔹) ≤ CHᶜ := by
  simp only [CH, compl_compl]
  exact le_iSup_of_le (check (PSet.card_ex (Cardinal.aleph 1)))
    (le_inf (Ord_card_ex _) (le_iSup_of_le (check (PSet.card_ex (Cardinal.aleph 2)))
      (le_inf (le_inf (aleph0_lt_aleph1_bSet_of_CCC H_ccc) (aleph1_lt_aleph2_bSet_of_CCC H_ccc))
        (le_iSup_of_le (indep_real.neg_CH_func χ)
          (indep_real.aleph2_le_powerset_omega χ H_indep)))))

theorem neg_CH₂_of_CCC_of_indep (H_ccc : CCC 𝔹)
    (χ : (check (PSet.pSet_aleph2) : bSet 𝔹).type → ℕ → 𝔹) (H_indep : IndepBits χ) :
    (⊤ : 𝔹) ≤ CH₂ᶜ :=
  (Lattice.bv_iff_neg CH_iff_CH₂).mp (neg_CH_of_CCC_of_indep H_ccc χ H_indep)

end indep_real



section random



noncomputable def random_bits : (check (PSet.pSet_aleph2) : bSet (𝔹_random)).type → ℕ → (𝔹_random) :=
  fun ν n => RandomAlgebra.χ (check_cast ν) n

lemma random_bits_indep : IndepBits random_bits := by
  intro ν₁ ν₂ H_neq
  apply le_of_eq
  apply RandomAlgebra.iInf_biimp_χ_eq_bot
  intro H
  exact H_neq ((cast_inj _).mp H)


theorem neg_CH_random : (⊤ : (𝔹_random)) ≤ CHᶜ :=
  neg_CH_of_CCC_of_indep 𝔹_random_CCC random_bits random_bits_indep

theorem neg_CH₂_random : (⊤ : (𝔹_random)) ≤ CH₂ᶜ :=
  neg_CH₂_of_CCC_of_indep 𝔹_random_CCC random_bits random_bits_indep

end random

end bSet



open Fol bSet


lemma V_𝔹_random_models_neg_CH : Fol.forced_in (⊤) (V 𝔹_random) ((bd_not CH_f : sentence L_ZFC)) := by
  rw [neg_CH_f_sound]; exact neg_CH₂_random

instance V_𝔹_random_nonempty : Nonempty (V 𝔹_random) := ⟨bSet.empty⟩



theorem CH_f_unprovable_random : ¬ (Fol.SentTheory.sprovable (ZFC) (CH_f)) :=
  unprovable_of_model_neg (V 𝔹_random) bSet_models_ZFC nontrivial_bot_lt_top
    V_𝔹_random_models_neg_CH
