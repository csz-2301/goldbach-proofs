import Conjectures.Erdos.P501V2.Flypitch4.PSetOrdinal
import Conjectures.Erdos.P501V2.Flypitch4.BvTauto
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn

namespace Lattice

section natded
variable {𝔹 : Type*} [CompleteBooleanAlgebra 𝔹]


lemma supr_imp_eq {ι : Type*} {s : ι → 𝔹} {b : 𝔹} :
    imp ((⨆ (i : ι), s i)) (b) = ⨅ (i : ι), imp (s i) (b) := by
  unfold imp; rw [compl_iSup, iInf_sup_eq']


lemma imp_infi_eq {ι : Type*} {s : ι → 𝔹} {b : 𝔹} :
    (imp (b) ((⨅ i, s i))) = ⨅ i, imp (b) (s i) := by
  unfold imp; rw [sup_iInf_eq']


lemma bv_Or_elim {ι : Type*} {s : ι → 𝔹} {c : 𝔹}
    (H : ∀ i : ι, s i ≤ c) : (⨆ (i : ι), s i) ≤ c :=
  iSup_le H


lemma bv_And_intro {ι : Type*} {s : ι → 𝔹} {c : 𝔹}
    (H : ∀ i : ι, c ≤ s i) : c ≤ ⨅ (i : ι), s i :=
  le_iInf H


lemma bv_or_elim {b₁ b₂ c : 𝔹} (h : b₁ ≤ c) (h' : b₂ ≤ c) : b₁ ⊔ b₂ ≤ c :=
  sup_le h h'


lemma bv_or_elim_left {b₁ b₂ c d : 𝔹} (h₁ : b₁ ⊓ d ≤ c) (h₂ : b₂ ⊓ d ≤ c) :
    (b₁ ⊔ b₂) ⊓ d ≤ c := by
  rw [deduction]; apply sup_le <;> rw [← deduction] <;> assumption


lemma bv_or_elim_right {b₁ b₂ c d : 𝔹} (h₁ : d ⊓ b₁ ≤ c) (h₂ : d ⊓ b₂ ≤ c) :
    d ⊓ (b₁ ⊔ b₂) ≤ c := by
  rw [inf_comm]; rw [inf_comm] at h₁ h₂; exact bv_or_elim_left h₁ h₂


lemma bv_exfalso {a b : 𝔹} (h : a ≤ ⊥) : a ≤ b :=
  le_trans h bot_le


lemma bv_cases_left {ι : Type*} {s : ι → 𝔹} {c b : 𝔹} (h : ∀ i : ι, s i ⊓ c ≤ b) :
    ((⨆ (i : ι), s i) ⊓ c) ≤ b := by
  rw [deduction]; apply iSup_le; intro i; rw [← deduction]; exact h i


lemma bv_cases_right {ι : Type*} {s : ι → 𝔹} {c b : 𝔹} (h : ∀ i : ι, c ⊓ s i ≤ b) :
    (c ⊓ (⨆ (i : ι), s i)) ≤ b := by
  rw [inf_comm]; exact bv_cases_left (fun i => by rw [inf_comm]; exact h i)


lemma bv_specialize {ι : Type*} {s : ι → 𝔹} (i : ι) {b : 𝔹} (h : s i ≤ b) :
    (⨅ (i : ι), s i) ≤ b :=
  iInf_le_of_le i h


lemma bv_specialize_twice {ι : Type*} {s : ι → 𝔹} (i j : ι) {b : 𝔹}
    (h : s i ⊓ s j ≤ b) : (⨅ (i : ι), s i) ≤ b :=
  calc (⨅ k, s k) ≤ s i ⊓ s j := le_inf (iInf_le _ i) (iInf_le _ j)
    _ ≤ b := h


lemma bv_specialize_left {ι : Type*} {s : ι → 𝔹} {c b : 𝔹} (i : ι)
    (h : s i ⊓ c ≤ b) : (⨅ (i : ι), s i) ⊓ c ≤ b := by
  rw [deduction]; exact bv_specialize i (by rwa [← deduction])


lemma bv_specialize_left_twice {ι : Type*} {s : ι → 𝔹} {c b : 𝔹} (i j : ι)
    (h : s i ⊓ s j ⊓ c ≤ b) : (⨅ (i : ι), s i) ⊓ c ≤ b := by
  rw [deduction]; exact bv_specialize_twice i j (by rwa [← deduction])


lemma bv_specialize_right {ι : Type*} {s : ι → 𝔹} {c b : 𝔹} (i : ι)
    (h : c ⊓ s i ≤ b) : c ⊓ (⨅ (i : ι), s i) ≤ b := by
  rw [inf_comm]; exact bv_specialize_left i (by rwa [inf_comm])


lemma bv_specialize_right_twice {ι : Type*} {s : ι → 𝔹} {c b : 𝔹} (i j : ι)
    (h : c ⊓ (s i ⊓ s j) ≤ b) : c ⊓ (⨅ (i : ι), s i) ≤ b := by
  rw [inf_comm]; exact bv_specialize_left_twice i j (by rwa [← inf_comm])


lemma bv_imp_elim {a b : 𝔹} : (imp (a) (b)) ⊓ a ≤ b := imp_inf_le a b


lemma bv_imp_elim' {a b : 𝔹} : (imp (a) (b)) ⊓ a ≤ a ⊓ b :=
  le_inf inf_le_right bv_imp_elim


lemma bv_cancel_antecedent {a b c : 𝔹} (h : b ≤ c) : imp (a) (b) ≤ imp (a) (c) := by
  rw [← deduction]; exact le_trans bv_imp_elim h


lemma bv_imp_iff {Γ b₁ b₂ : 𝔹} :
    Γ ≤ imp (b₁) (b₂) ↔ (∀ {Γ' : 𝔹}, Γ' ≤ Γ → Γ' ≤ b₁ → Γ' ≤ b₂) := by
  constructor
  · intro H Γ' H_le H'
    rw [← deduction] at H
    exact le_trans (le_inf H_le H') H
  · intro H
    rw [← deduction]; exact H inf_le_left inf_le_right


lemma bv_biimp_iff {b₁ b₂ : 𝔹} {Γ : 𝔹} :
    (Γ ≤ (biimp (b₁) (b₂))) ↔ (∀ {Γ' : 𝔹}, Γ' ≤ Γ → (Γ' ≤ b₁ ↔ Γ' ≤ b₂)) := by
  constructor
  · intro H
    have Hmp : Γ ≤ imp (b₁) (b₂) := le_trans H inf_le_left
    have Hmpr : Γ ≤ imp (b₂) (b₁) := le_trans H inf_le_right
    intro Γ' H_le
    exact ⟨bv_imp_iff.mp Hmp H_le, bv_imp_iff.mp Hmpr H_le⟩
  · intro H
    apply le_inf
    · rw [bv_imp_iff]; exact fun H_le H' => (H H_le).mp H'
    · rw [bv_imp_iff]; exact fun H_le H' => (H H_le).mpr H'


lemma bv_and_intro {a b₁ b₂ : 𝔹} (h₁ : a ≤ b₁) (h₂ : a ≤ b₂) : a ≤ b₁ ⊓ b₂ :=
  le_inf h₁ h₂


lemma bv_or_left {a b₁ b₂ : 𝔹} (h₁ : a ≤ b₁) : a ≤ b₁ ⊔ b₂ :=
  le_trans h₁ le_sup_left


lemma bv_or_right {a b₁ b₂ : 𝔹} (h₂ : a ≤ b₂) : a ≤ b₁ ⊔ b₂ :=
  le_trans h₂ le_sup_right


lemma bv_and_left {a b : 𝔹} {Γ : 𝔹} (H : Γ ≤ a ⊓ b) : Γ ≤ a :=
  le_trans H inf_le_left


lemma bv_and_right {a b : 𝔹} {Γ : 𝔹} (H : Γ ≤ a ⊓ b) : Γ ≤ b :=
  le_trans H inf_le_right


lemma from_empty_context {a b : 𝔹} (h : ⊤ ≤ b) : a ≤ b :=
  le_trans le_top h


lemma bv_imp_intro_lemma {a b c : 𝔹} (h : a ⊓ b ≤ c) : a ≤ imp (b) (c) := by
  rwa [deduction] at h


lemma bv_have {a b c : 𝔹} (h : a ≤ b) (h' : a ⊓ b ≤ c) : a ≤ c :=
  le_trans (le_inf le_rfl h) h'


lemma bv_have_true {a b c : 𝔹} (h₁ : ⊤ ≤ b) (h₂ : a ⊓ b ≤ c) : a ≤ c := by
  have hb : b = ⊤ := le_antisymm le_top h₁
  rw [hb, inf_top_eq] at h₂; exact h₂


lemma bv_use {ι} (i : ι) {s : ι → 𝔹} {b : 𝔹} (h : b ≤ s i) : b ≤ ⨆ (j : ι), s j :=
  le_trans h (le_iSup _ i)


lemma bv_context_apply {β : Type*} [CompleteBooleanAlgebra β] {Γ a₁ a₂ : β}
    (h₁ : Γ ≤ imp (a₁) (a₂)) (h₂ : Γ ≤ a₁) : Γ ≤ a₂ :=
  context_imp_elim h₁ h₂


lemma bv_Or_imp {Γ : 𝔹} {ι} {ϕ₁ ϕ₂ : ι → 𝔹} (H_sub : Γ ≤ ⨅ x, imp (ϕ₁ x) (ϕ₂ x))
    (H : Γ ≤ ⨆ x, ϕ₁ x) : Γ ≤ ⨆ x, ϕ₂ x := by
  
  
  calc Γ ≤ (⨅ x, imp (ϕ₁ x) (ϕ₂ x)) ⊓ ⨆ x, ϕ₁ x := le_inf H_sub H
    _ ≤ ⨆ x, ϕ₂ x := by
        rw [inf_iSup_eq]
        apply iSup_le; intro x
        exact le_trans (le_inf (inf_le_left.trans (iInf_le _ x)) inf_le_right)
          (le_trans bv_imp_elim (le_iSup _ x))


lemma bv_iff_neg {b₁ b₂ : 𝔹} (H : ∀ {Γ : 𝔹}, Γ ≤ b₁ ↔ Γ ≤ b₂) :
    ∀ {Γ : 𝔹}, Γ ≤ b₁ᶜ ↔ Γ ≤ b₂ᶜ := by
  intro Γ
  simp only [← imp_bot]
  have h12 : b₁ ≤ b₂ := (H (Γ := b₁)).mp le_rfl
  have h21 : b₂ ≤ b₁ := (H (Γ := b₂)).mpr le_rfl
  exact ⟨fun h => le_trans h (imp_le_of_left_le (h := h21)),
         fun h => le_trans h (imp_le_of_left_le (h := h12))⟩

end natded
end Lattice

open Lattice

universe u



namespace PSet





lemma not_equiv {x y : PSet} (h_neq : ¬ PSet.Equiv x y) :
    (∃ a : x.Type, ∀ a' : y.Type, ¬ PSet.Equiv (x.Func a) (y.Func a')) ∨
    (∃ a' : y.Type, ∀ a : x.Type, ¬ PSet.Equiv (x.Func a) (y.Func a')) := by
  rw [PSet.equiv_iff] at h_neq
  by_cases hleft : ∀ i : x.Type, ∃ j : y.Type, PSet.Equiv (x.Func i) (y.Func j)
  · right
    have hright : ¬ ∀ j : y.Type, ∃ i : x.Type, PSet.Equiv (x.Func i) (y.Func j) := by
      intro hright; exact h_neq ⟨hleft, hright⟩
    simp only [not_forall, not_exists] at hright
    obtain ⟨a', ha'⟩ := hright
    exact ⟨a', ha'⟩
  · left
    simp only [not_forall, not_exists] at hleft
    obtain ⟨a, ha⟩ := hleft
    exact ⟨a, ha⟩

end PSet





inductive bSet (𝔹 : Type u) [CompleteBooleanAlgebra 𝔹] : Type (u + 1)
  | mk (α : Type u) (A : α → bSet 𝔹) (B : α → 𝔹) : bSet 𝔹

namespace bSet

variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]

noncomputable instance decidable_eq_𝔹 : DecidableEq 𝔹 :=
  fun _ _ => Classical.propDecidable _






@[simp] abbrev type : bSet 𝔹 → Type u
  | ⟨α, _, _⟩ => α


@[simp]  lemma type_iInf {α : Type u} {A : α → bSet 𝔹} {B : α → 𝔹} {C : α → 𝔹} :
    (⨅ (a : (mk α A B).type), C a) = ⨅ (a : α), C a := rfl


@[simp]  lemma type_iSup {α : Type u} {A : α → bSet 𝔹} {B : α → 𝔹} {C : α → 𝔹} :
    (⨆ (a : (mk α A B).type), C a) = ⨆ (a : α), C a := rfl



@[simp]  def func : ∀ x : bSet 𝔹, x.type → bSet 𝔹
  | ⟨_, A, _⟩ => A



@[simp]  def bval : ∀ x : bSet 𝔹, x.type → 𝔹
  | ⟨_, _, B⟩ => B


@[simp]  def mk_type_func_bval : ∀ x : bSet 𝔹, mk x.type x.func x.bval = x :=
  fun x => by cases x; rfl


def empty : bSet 𝔹 :=
  ⟨PEmpty, PEmpty.elim, PEmpty.elim⟩

instance nonempty_bSet : Nonempty (@bSet 𝔹 _) := ⟨empty⟩

instance has_empty_bSet : EmptyCollection (bSet 𝔹) := ⟨empty⟩


@[simp]  lemma forall_over_empty (ϕ : (empty : bSet 𝔹).type → 𝔹) : (⨅ a, ϕ a) = ⊤ := by
  apply top_unique; apply le_iInf; intro a; exact a.elim


@[simp]  lemma exists_over_empty (ϕ : (empty : bSet 𝔹).type → 𝔹) : (⨆ a, ϕ a) = ⊥ := by
  apply bot_unique; apply iSup_le; intro i; exact i.elim





def bv_eq : ∀ (x y : bSet 𝔹), 𝔹
  | ⟨α, A, B⟩, ⟨α', A', B'⟩ =>
    (⨅ a : α, imp (B a) (⨆ a', B' a' ⊓ bv_eq (A a) (A' a'))) ⊓
    (⨅ a' : α', imp (B' a') (⨆ a, B a ⊓ bv_eq (A a) (A' a')))


def bv_eq' (Γ : 𝔹) : bSet 𝔹 → bSet 𝔹 → Prop := fun x y => Γ ≤ bv_eq (x) (y)


@[simp]  theorem bv_eq_refl : ∀ x : bSet 𝔹, bv_eq (x) (x) = ⊤ := by
  intro x
  induction x with
  | mk α A B ih =>
    simp only [bv_eq, inf_eq_top_iff, iInf_eq_top]
    constructor
    all_goals intro i
    all_goals rw [imp_top_iff_le]
    all_goals exact le_iSup_of_le i (le_inf le_rfl (ih i ▸ le_top))

@[simp]  lemma bv_refl {Γ : 𝔹} {x : bSet 𝔹} : Γ ≤ bv_eq (x) (x) :=
  le_trans le_top (by simp)

@[simp]  lemma bv_eq_top_of_eq {x y : bSet 𝔹} (h_eq : x = y) : bv_eq (x) (y) = ⊤ := by
  subst h_eq; simp


abbrev empty' : bSet 𝔹 := mk PUnit (fun _ => ∅) (fun _ => ⊥)




def mem : bSet 𝔹 → bSet 𝔹 → 𝔹
  | a, ⟨α', A', B'⟩ => ⨆ a', B' a' ⊓ bv_eq (a) (A' a')


abbrev empty'' : bSet 𝔹 :=
  mk (ULift Bool) (fun _ => ∅) fun x =>
    match x.down with
    | false => ⊥
    | true => ⊤



lemma mem_unfold {u v : bSet 𝔹} : mem (u) (v) = ⨆ (i : v.type), v.bval i ⊓ bv_eq (u) (v.func i) := by
  cases v; simp [mem, bv_eq]


theorem mem_mk {α : Type u} (A : α → bSet 𝔹) (B : α → 𝔹) (a : α) :
    B a ≤ mem (A a) (mk α A B) :=
  le_iSup_of_le a (by simp)


theorem mem_mk' (x : bSet 𝔹) (a : x.type) : x.bval a ≤ mem (x.func a) (x) := by
  cases x; exact mem_mk _ _ _


@[simp]  theorem mem_mk'' {x : bSet 𝔹} {a : x.type} {Γ : 𝔹} :
    Γ ≤ x.bval a → Γ ≤ mem (x.func a) (x) :=
  poset_yoneda_inv Γ (mem_mk' x a)


protected abbrev subset : bSet 𝔹 → bSet 𝔹 → 𝔹
  | ⟨α, A, B⟩, b => ⨅ a : α, imp (B a) ((mem (A a) (b)))



lemma subset_unfold {x u : bSet 𝔹} :
    bSet.subset (x) (u) = (⨅ (j : x.type), imp (x.bval j) (mem (x.func j) (u))) := by
  cases x; simp [bSet.subset]


@[simp]  protected def insert : bSet 𝔹 → 𝔹 → bSet 𝔹 → bSet 𝔹
  | u, b, ⟨α, A, B⟩ => ⟨Option α, fun o => Option.rec u A o, fun o => Option.rec b B o⟩


protected def insert' : bSet 𝔹 → 𝔹 → bSet 𝔹 → bSet 𝔹
  | u, b, ⟨α, A, B⟩ => ⟨Unit ⊕ α, Sum.rec (fun _ => u) A, Sum.rec (fun _ => b) B⟩


protected abbrev insert1 : bSet 𝔹 → bSet 𝔹 → bSet 𝔹
  | u, v => bSet.insert u ⊤ v


lemma insert1_unfold {u v : bSet 𝔹} :
    bSet.insert1 u v =
    ⟨Option v.type, fun o => Option.rec u v.func o, fun o => Option.rec ⊤ v.bval o⟩ := by
  cases v; simp [bSet.insert1, bSet.insert]


instance insert_bSet : Insert (bSet 𝔹) (bSet 𝔹) :=
  ⟨fun u v => bSet.insert1 u v⟩


@[simp]  lemma insert_unfold {y z : bSet 𝔹} : insert y z = bSet.insert y ⊤ z := rfl


@[simp]  theorem mem_insert {x y z : bSet 𝔹} {b : 𝔹} :
    mem (x) (bSet.insert y b z) = (b ⊓ bv_eq (x) (y)) ⊔ mem (x) (z) := by
  cases y; cases z
  simp only [bSet.insert, mem]
  rw [iSup_option]


@[simp]  theorem mem_insert1 {x y z : bSet 𝔹} : mem (x) (insert y z) = bv_eq (x) (y) ⊔ mem (x) (z) := by
  rw [insert_unfold, mem_insert, top_inf_eq]


@[simp]  theorem mem_insert1' {x y z : bSet 𝔹} {Γ : 𝔹} :
    Γ ≤ mem (x) (insert y z) ↔ Γ ≤ bv_eq (x) (y) ⊔ mem (x) (z) := by
  rw [mem_insert1]


private def bv_eq_symm_aux : ∀ (x y : bSet 𝔹), bv_eq (x) (y) = bv_eq (y) (x)
  | ⟨α, A, B⟩, ⟨α', A', B'⟩ => by
    have : ∀ a a', bv_eq (A' a') (A a) = bv_eq (A a) (A' a') := fun a a' => (bv_eq_symm_aux (A a) (A' a')).symm
    simp only [bv_eq, this, inf_comm]

theorem bv_eq_symm {x y : bSet 𝔹} : bv_eq (x) (y) = bv_eq (y) (x) := bv_eq_symm_aux x y


theorem bv_eq_unfold (x y : bSet 𝔹) :
    bv_eq (x) (y) = (⨅ (a : x.type), imp (x.bval a) ((mem (x.func a) (y))))
            ⊓ (⨅ (a' : y.type), (imp (y.bval a') ((mem (y.func a') (x))))) := by
  cases x; cases y; simp [mem, bv_eq, bv_eq_symm]


theorem bSet_axiom_of_extensionality (x y : bSet 𝔹) :
    (⨅ (z : bSet 𝔹), (imp (mem (z) (x)) (mem (z) (y))) ⊓ (imp (mem (z) (y)) (mem (z) (x)))) ≤ bv_eq (x) (y) := by
  rw [bv_eq_unfold]
  apply le_inf <;> apply le_iInf <;> intro i
  · apply iInf_le_of_le (x.func i)
    apply inf_le_left.trans
    apply imp_le_of_left_le
    cases x with | mk xα xA xB =>
    simp only [func, bval, mem]
    exact le_iSup_of_le i (le_inf le_rfl (by simp))
  · apply iInf_le_of_le (y.func i)
    apply inf_le_right.trans
    apply imp_le_of_left_le
    cases y with | mk yα yA yB =>
    simp only [func, bval, mem]
    exact le_iSup_of_le i (le_inf le_rfl (by simp))


lemma eq_of_subset_subset (x y : bSet 𝔹) : bSet.subset (x) (y) ⊓ bSet.subset (y) (x) ≤ bv_eq (x) (y) := by
  rw [bv_eq_unfold, subset_unfold, subset_unfold]


lemma subset_subset_of_eq (x y : bSet 𝔹) : bv_eq (x) (y) ≤ bSet.subset (x) (y) ⊓ bSet.subset (y) (x) := by
  rw [bv_eq_unfold, subset_unfold, subset_unfold]


theorem eq_iff_subset_subset {x y : bSet 𝔹} : bv_eq (x) (y) = bSet.subset (x) (y) ⊓ bSet.subset (y) (x) :=
  le_antisymm (subset_subset_of_eq x y) (eq_of_subset_subset x y)


lemma subset_subset_of_eq' {x y : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ bv_eq (x) (y)) :
    Γ ≤ bSet.subset (x) (y) ∧ Γ ≤ bSet.subset (y) (x) := by
  rw [eq_iff_subset_subset] at H
  exact ⟨le_trans H inf_le_left, le_trans H inf_le_right⟩


lemma subset_of_eq {x y : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ bv_eq (x) (y)) : Γ ≤ bSet.subset (x) (y) :=
  (subset_subset_of_eq' H).left


@[simp]  lemma subset_self {x : bSet 𝔹} {Γ : 𝔹} : Γ ≤ bSet.subset (x) (x) :=
  le_trans le_top (by rw [show ⊤ = bv_eq (x) (x) by simp, eq_iff_subset_subset]; exact inf_le_left)


theorem subset_ext {x y : bSet 𝔹} {Γ : 𝔹} (h₁ : Γ ≤ bSet.subset (x) (y)) (h₂ : Γ ≤ bSet.subset (y) (x)) :
    Γ ≤ bv_eq (x) (y) := by
  rw [eq_iff_subset_subset]; exact le_inf h₁ h₂


theorem bv_eq_trans {x y z : bSet 𝔹} : (bv_eq (x) (y) ⊓ bv_eq (y) (z)) ≤ bv_eq (x) (z) := by
  induction x generalizing y z with
  | mk α A B ih =>
  induction y with
  | mk α' A' B' =>
  induction z with
  | mk α'' A'' B'' =>
  
  
  have trans_fwd : ∀ (a : α) (a' : α') (a'' : α''),
      bv_eq (A a) (A' a') ⊓ bv_eq (A' a') (A'' a'') ≤ bv_eq (A a) (A'' a'') := by
    intro a a' a''
    exact @ih a (A' a') (A'' a'')
  
  have trans_bwd : ∀ (a'' : α'') (a' : α') (a : α),
      bv_eq (A'' a'') (A' a') ⊓ bv_eq (A' a') (A a) ≤ bv_eq (A'' a'') (A a) := by
    intro a'' a' a
    have h := trans_fwd a a' a''
    
    have eq1 : bv_eq (A'' a'') (A' a') = bv_eq (A' a') (A'' a'') := bv_eq_symm
    have eq2 : bv_eq (A' a') (A a) = bv_eq (A a) (A' a') := bv_eq_symm
    have eq3 : bv_eq (A a) (A'' a'') = bv_eq (A'' a'') (A a) := bv_eq_symm
    calc bv_eq (A'' a'') (A' a') ⊓ bv_eq (A' a') (A a)
        = bv_eq (A' a') (A'' a'') ⊓ bv_eq (A a) (A' a') := by rw [eq1, eq2]
      _ = bv_eq (A a) (A' a') ⊓ bv_eq (A' a') (A'' a'') := by rw [inf_comm]
      _ ≤ bv_eq (A a) (A'' a'') := h
      _ = bv_eq (A'' a'') (A a) := eq3
  simp only [bv_eq]
  apply le_inf
  · 
    apply le_iInf; intro i
    rw [← deduction]
    
    
    have mem_y : (bv_eq (mk α A B) (mk α' A' B') ⊓ bv_eq (mk α' A' B') (mk α'' A'' B'')) ⊓ B i
        ≤ mem (A i) (mk α' A' B') := by
      calc (bv_eq (mk α A B) (mk α' A' B') ⊓ bv_eq (mk α' A' B') (mk α'' A'' B'')) ⊓ B i
          ≤ bv_eq (mk α A B) (mk α' A' B') ⊓ B i :=
            le_inf (inf_le_left.trans inf_le_left) inf_le_right
        _ ≤ mem (A i) (mk α' A' B') := by
            rw [deduction]; exact inf_le_left.trans (iInf_le _ i)
    
    have yz_eq_avail : (bv_eq (mk α A B) (mk α' A' B') ⊓ bv_eq (mk α' A' B') (mk α'' A'' B'')) ⊓ B i
        ≤ bv_eq (mk α' A' B') (mk α'' A'' B'') :=
      inf_le_left.trans inf_le_right
    
    
    
    
    suffices h : mem (A i) (mk α' A' B') ⊓ bv_eq (mk α' A' B') (mk α'' A'' B'') ≤ mem (A i) (mk α'' A'' B'') by
      exact le_trans (le_inf mem_y yz_eq_avail) h
    simp only [mem, bv_eq, func]
    rw [iSup_inf_eq]
    apply iSup_le; intro a'
    
    
    have elim_a' : B' a' ⊓ bv_eq (A i) (A' a') ⊓
        ((⨅ a_1, imp (B' a_1) (⨆ a'', B'' a'' ⊓ bv_eq (A' a_1) (A'' a''))) ⊓
         (⨅ a'', imp (B'' a'') (⨆ a', B' a' ⊓ bv_eq (A' a') (A'' a''))))
        ≤ bv_eq (A i) (A' a') ⊓ ⨆ a'', B'' a'' ⊓ bv_eq (A' a') (A'' a'') := by
      apply le_inf (inf_le_left.trans inf_le_right)
      have h_imp : B' a' ⊓ bv_eq (A i) (A' a') ⊓
          ((⨅ a_1, imp (B' a_1) (⨆ a'', B'' a'' ⊓ bv_eq (A' a_1) (A'' a''))) ⊓
           (⨅ a'', imp (B'' a'') (⨆ a', B' a' ⊓ bv_eq (A' a') (A'' a''))))
          ≤ (imp (B' a') (⨆ a'', B'' a'' ⊓ bv_eq (A' a') (A'' a''))) ⊓ B' a' :=
        le_inf (inf_le_right.trans inf_le_left |>.trans (iInf_le _ a'))
               (inf_le_left.trans inf_le_left)
      exact le_trans h_imp bv_imp_elim
    calc B' a' ⊓ bv_eq (A i) (A' a') ⊓
        ((⨅ a_1, imp (B' a_1) (⨆ a'', B'' a'' ⊓ bv_eq (A' a_1) (A'' a''))) ⊓
         (⨅ a'', imp (B'' a'') (⨆ a', B' a' ⊓ bv_eq (A' a') (A'' a''))))
        ≤ bv_eq (A i) (A' a') ⊓ ⨆ a'', B'' a'' ⊓ bv_eq (A' a') (A'' a'') := elim_a'
      _ ≤ ⨆ a'', B'' a'' ⊓ bv_eq (A i) (A'' a'') := by
          rw [inf_iSup_eq]
          apply iSup_le; intro a''
          apply le_iSup_of_le a''
          
          apply le_inf (inf_le_right.trans inf_le_left)
          calc bv_eq (A i) (A' a') ⊓ (B'' a'' ⊓ bv_eq (A' a') (A'' a''))
              ≤ bv_eq (A i) (A' a') ⊓ bv_eq (A' a') (A'' a'') :=
                le_inf inf_le_left (inf_le_right.trans inf_le_right)
            _ ≤ bv_eq (A i) (A'' a'') := trans_fwd i a' a''
  · 
    
    apply le_iInf; intro i''
    rw [← deduction]
    
    
    
    
    
    
    
    
    
    have yz_step : (bv_eq (mk α A B) (mk α' A' B') ⊓ bv_eq (mk α' A' B') (mk α'' A'' B'')) ⊓ B'' i''
        ≤ ⨆ a', B' a' ⊓ bv_eq (A' a') (A'' i'') := by
      
      
      simp only [bv_eq, func]
      calc (((⨅ a, imp (B a) (⨆ a', B' a' ⊓ bv_eq (A a) (A' a'))) ⊓
             (⨅ a', imp (B' a') (⨆ a, B a ⊓ bv_eq (A a) (A' a')))) ⊓
            ((⨅ a', imp (B' a') (⨆ a'', B'' a'' ⊓ bv_eq (A' a') (A'' a''))) ⊓
             (⨅ a'', imp (B'' a'') (⨆ a', B' a' ⊓ bv_eq (A' a') (A'' a''))))) ⊓ B'' i''
          ≤ (⨅ a'', imp (B'' a'') (⨆ a', B' a' ⊓ bv_eq (A' a') (A'' a''))) ⊓ B'' i'' := by
            apply le_inf
            · exact inf_le_left.trans (inf_le_right.trans inf_le_right)
            · exact inf_le_right
        _ ≤ ⨆ a', B' a' ⊓ bv_eq (A' a') (A'' i'') :=
            le_trans (inf_le_inf_right _ (iInf_le _ i'')) bv_imp_elim
    
    have xy_eq_avail : (bv_eq (mk α A B) (mk α' A' B') ⊓ bv_eq (mk α' A' B') (mk α'' A'' B'')) ⊓ B'' i''
        ≤ bv_eq (mk α A B) (mk α' A' B') :=
      inf_le_left.trans inf_le_left
    
    calc (bv_eq (mk α A B) (mk α' A' B') ⊓ bv_eq (mk α' A' B') (mk α'' A'' B'')) ⊓ B'' i''
        ≤ (⨆ a', B' a' ⊓ bv_eq (A' a') (A'' i'')) ⊓ bv_eq (mk α A B) (mk α' A' B') :=
          le_inf yz_step xy_eq_avail
      _ ≤ ⨆ a, B a ⊓ bv_eq (A a) (A'' i'') := by
          rw [iSup_inf_eq]
          apply iSup_le; intro a'
          
          
          simp only [bv_eq, func]
          
          have xy_step2 : B' a' ⊓ bv_eq (A' a') (A'' i'') ⊓
              ((⨅ a, imp (B a) (⨆ a', B' a' ⊓ bv_eq (A a) (A' a'))) ⊓
               (⨅ a', imp (B' a') (⨆ a, B a ⊓ bv_eq (A a) (A' a'))))
              ≤ bv_eq (A' a') (A'' i'') ⊓ ⨆ a, B a ⊓ bv_eq (A a) (A' a') := by
            refine le_inf (inf_le_left.trans inf_le_right) ?_
            exact le_trans
              (le_inf (inf_le_right.trans inf_le_right |>.trans (iInf_le _ a'))
                      (inf_le_left.trans inf_le_left))
              bv_imp_elim
          calc B' a' ⊓ bv_eq (A' a') (A'' i'') ⊓
              ((⨅ a, imp (B a) (⨆ a', B' a' ⊓ bv_eq (A a) (A' a'))) ⊓
               (⨅ a', imp (B' a') (⨆ a, B a ⊓ bv_eq (A a) (A' a'))))
              ≤ bv_eq (A' a') (A'' i'') ⊓ ⨆ a, B a ⊓ bv_eq (A a) (A' a') := xy_step2
            _ ≤ ⨆ a, B a ⊓ bv_eq (A a) (A'' i'') := by
                rw [inf_iSup_eq]
                apply iSup_le; intro a
                apply le_iSup_of_le a
                
                apply le_inf (inf_le_right.trans inf_le_left)
                
                
                calc bv_eq (A' a') (A'' i'') ⊓ (B a ⊓ bv_eq (A a) (A' a'))
                    ≤ bv_eq (A a) (A' a') ⊓ bv_eq (A' a') (A'' i'') := by
                      apply le_inf
                      · exact (inf_le_right.trans inf_le_right)
                      · exact inf_le_left
                  _ ≤ bv_eq (A a) (A'' i'') := trans_fwd a a' i''


lemma bv_trans {Γ : 𝔹} {a₁ a₂ a₃ : bSet 𝔹} (H₁ : Γ ≤ bv_eq (a₁) (a₂)) (H₂ : Γ ≤ bv_eq (a₂) (a₃)) :
    Γ ≤ bv_eq (a₁) (a₃) :=
  le_trans (le_inf H₁ H₂) bv_eq_trans


 lemma bv_symm {Γ : 𝔹} {x y : bSet 𝔹} (H : Γ ≤ bv_eq (x) (y)) : Γ ≤ bv_eq (y) (x) := by
  rwa [bv_eq_symm]


lemma bv_rw {x y : bSet 𝔹} (H : bv_eq (x) (y) = ⊤) (ϕ : bSet 𝔹 → 𝔹)
    {h_congr : ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y} : ϕ y = ϕ x := by
  apply le_antisymm
  · 
    have : bv_eq (y) (x) = ⊤ := by rw [bv_eq_symm]; exact H
    calc ϕ y ≤ ⊤ ⊓ ϕ y := by simp
      _ = (bv_eq (y) (x)) ⊓ ϕ y := by rw [this]
      _ ≤ ϕ x := h_congr y x
  · 
    calc ϕ x ≤ ⊤ ⊓ ϕ x := by simp
      _ = (bv_eq (x) (y)) ⊓ ϕ x := by rw [H]
      _ ≤ ϕ y := h_congr x y



lemma subst_congr_mem_left {u v w : bSet 𝔹} : bv_eq (u) (v) ⊓ mem (u) (w) ≤ mem (v) (w) := by
  simp only [mem_unfold]
  rw [inf_iSup_eq]
  apply iSup_le; intro i
  apply le_iSup_of_le i
  
  apply le_inf (inf_le_right.trans inf_le_left)
  
  
  calc bv_eq (u) (v) ⊓ (w.bval i ⊓ bv_eq (u) (w.func i))
      ≤ bv_eq (u) (v) ⊓ bv_eq (u) (w.func i) := le_inf inf_le_left (inf_le_right.trans inf_le_right)
    _ = bv_eq (v) (u) ⊓ bv_eq (u) (w.func i) := by rw [bv_eq_symm]
    _ ≤ bv_eq (v) (w.func i) := bv_eq_trans


@[simp]  lemma subst_congr_mem_left' {Γ : 𝔹} {u v w : bSet 𝔹} :
    Γ ≤ bv_eq (u) (v) → Γ ≤ mem (u) (w) → Γ ≤ mem (v) (w) :=
  fun h₁ h₂ => poset_yoneda_inv Γ subst_congr_mem_left (le_inf h₁ h₂)



lemma subst_congr_mem_right {u v w : bSet 𝔹} : (bv_eq (v) (w) ⊓ mem (u) (v)) ≤ mem (u) (w) := by
  cases v with | mk vα vA vB =>
  rw [mem_unfold (v := mk vα vA vB)]
  rw [inf_iSup_eq]
  apply iSup_le; intro i
  
  
  have mem_w : bv_eq (mk vα vA vB) (w) ⊓ vB i ≤ mem (vA i) (w) := by
    rw [deduction]
    
    calc bv_eq (mk vα vA vB) (w)
        ≤ ⨅ j, imp (vB j) (mem (vA j) (w)) := by rw [bv_eq_unfold]; exact inf_le_left
      _ ≤ imp (vB i) (mem (vA i) (w)) := iInf_le _ i
  
  
  have step1 : bv_eq (mk vα vA vB) (w) ⊓ (vB i ⊓ bv_eq (u) (vA i)) ≤ mem (vA i) (w) ⊓ bv_eq (u) (vA i) :=
    le_inf (le_trans (le_inf inf_le_left (inf_le_right.trans inf_le_left)) mem_w)
           (inf_le_right.trans inf_le_right)
  have step2 : mem (vA i) (w) ⊓ bv_eq (u) (vA i) ≤ mem (u) (w) := by
    
    have h : bv_eq (vA i) (u) ⊓ mem (vA i) (w) ≤ mem (u) (w) := subst_congr_mem_left
    have heq : mem (vA i) (w) ⊓ bv_eq (u) (vA i) = bv_eq (vA i) (u) ⊓ mem (vA i) (w) := by
      rw [inf_comm (a := mem (vA i) (w))]
      congr 1
      exact bv_eq_symm
    rw [heq]; exact h
  exact le_trans step1 step2


@[simp]  lemma subst_congr_mem_right' {Γ : 𝔹} {u v w : bSet 𝔹} :
    Γ ≤ bv_eq (w) (v) → Γ ≤ mem (u) (w) → Γ ≤ mem (u) (v) :=
  fun h₁ h₂ => poset_yoneda_inv Γ subst_congr_mem_right (le_inf h₁ h₂)


lemma bounded_forall {v : bSet 𝔹} {ϕ : bSet 𝔹 → 𝔹}
    {h_congr : ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y} :
    (⨅ (i_x : v.type), (imp (v.bval i_x) (ϕ (v.func i_x)))) =
    (⨅ (x : bSet 𝔹), imp (mem (x) (v)) (ϕ x)) := by
  apply le_antisymm
  · apply le_iInf; intro x
    cases v with | mk vα vA vB =>
    simp only [bval, func, mem]
    rw [supr_imp_eq]
    apply le_iInf; intro i_y
    apply iInf_le_of_le i_y
    rw [← deduction, ← inf_assoc]
    apply le_trans
    · exact inf_le_inf bv_imp_elim le_rfl
    rw [inf_comm, bv_eq_symm]
    exact h_congr _ _
  · apply le_iInf; intro i_x'
    apply iInf_le_of_le (func v i_x')
    apply imp_le_of_left_le
    cases v with | mk vα vA vB =>
    simp only [func, bval, mem]
    exact le_iSup_of_le i_x' (le_inf le_rfl (by simp))


lemma bounded_exists {v : bSet 𝔹} {ϕ : bSet 𝔹 → 𝔹}
    {h_congr : ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y} :
    (⨆ (i_x : v.type), (v.bval i_x ⊓ ϕ (v.func i_x))) =
    (⨆ (x : bSet 𝔹), mem (x) (v) ⊓ ϕ x) := by
  apply le_antisymm
  · apply iSup_le; intro i_x
    apply le_iSup_of_le (v.func i_x)
    exact le_inf (inf_le_left.trans (mem_mk' v i_x)) inf_le_right
  · apply iSup_le; intro x
    rw [mem_unfold]
    apply bv_cases_left (h := fun i_x => ?_)
    
    apply le_iSup_of_le i_x
    
    apply le_inf
    · exact inf_le_left.trans inf_le_left
    · 
      
      have : (v.bval i_x ⊓ bv_eq (x) (v.func i_x)) ⊓ ϕ x ≤ bv_eq (x) (v.func i_x) ⊓ ϕ x :=
        le_inf (inf_le_left.trans inf_le_right) inf_le_right
      exact le_trans this (h_congr x (v.func i_x))


lemma mem_unfold' {u v : bSet 𝔹} : mem (u) (v) = ⨆ z, mem (z) (v) ⊓ bv_eq (u) (z) := by
  
  
  rw [← @bounded_exists _ _ v (fun z => bv_eq (u) (z))
        (h_congr := fun x y => by rw [inf_comm]; exact bv_eq_trans),
      mem_unfold]


lemma subset_unfold' {x u : bSet 𝔹} : bSet.subset (x) (u) = ⨅ (w : bSet 𝔹), imp (mem (w) (x)) (mem (w) (u)) := by
  simp only [subset_unfold]
  rw [bounded_forall (h_congr := fun a b => subst_congr_mem_left)]


lemma bv_eq_unfold' {x y : bSet 𝔹} :
    bv_eq (x) (y) = (⨅ z, imp (mem (z) (x)) (mem (z) (y))) ⊓ (⨅ z, imp (mem (z) (y)) (mem (z) (x))) := by
  rw [eq_iff_subset_subset, subset_unfold', subset_unfold']


theorem mem_ext {x y : bSet 𝔹} {Γ : 𝔹}
    (h₁ : Γ ≤ ⨅ z, imp (mem (z) (x)) (mem (z) (y)))
    (h₂ : Γ ≤ ⨅ z, imp (mem (z) (y)) (mem (z) (x))) : Γ ≤ bv_eq (x) (y) := by
  rw [bv_eq_unfold']; exact le_inf h₁ h₂


@[simp]  lemma subset_self_eq_top {x : bSet 𝔹} : bSet.subset (x) (x) = ⊤ :=
  top_unique subset_self


lemma subset_trans {x y z : bSet 𝔹} : bSet.subset (x) (y) ⊓ bSet.subset (y) (z) ≤ bSet.subset (x) (z) := by
  simp only [subset_unfold']
  apply le_iInf; intro w
  rw [← deduction]
  
  have hxy_spec : (⨅ w', imp (mem (w') (x)) (mem (w') (y))) ≤ imp (mem (w) (x)) (mem (w) (y)) := iInf_le _ w
  have hyz_spec : (⨅ w', imp (mem (w') (y)) (mem (w') (z))) ≤ imp (mem (w) (y)) (mem (w) (z)) := iInf_le _ w
  have hxy : (⨅ w', imp (mem (w') (x)) (mem (w') (y))) ⊓ (⨅ w', imp (mem (w') (y)) (mem (w') (z))) ⊓ mem (w) (x)
      ≤ mem (w) (y) :=
    le_trans (le_inf ((inf_le_left.trans inf_le_left).trans hxy_spec) inf_le_right) bv_imp_elim
  calc (⨅ w', imp (mem (w') (x)) (mem (w') (y))) ⊓ (⨅ w', imp (mem (w') (y)) (mem (w') (z))) ⊓ mem (w) (x)
      ≤ (imp (mem (w) (y)) (mem (w) (z))) ⊓ mem (w) (y) :=
        le_inf ((inf_le_left.trans inf_le_right).trans hyz_spec) hxy
    _ ≤ mem (w) (z) := bv_imp_elim


lemma subset_trans' {x y z : bSet 𝔹} {Γ : 𝔹}
    (H₁ : Γ ≤ bSet.subset (x) (y)) (H₂ : Γ ≤ bSet.subset (y) (z)) : Γ ≤ bSet.subset (x) (z) :=
  poset_yoneda_inv Γ subset_trans (le_inf H₁ H₂)


lemma mem_of_mem_subset {x y z : bSet 𝔹} {Γ : 𝔹}
    (H₂ : Γ ≤ bSet.subset (y) (z)) (H₁ : Γ ≤ mem (x) (y)) : Γ ≤ mem (x) (z) := by
  rw [subset_unfold'] at H₂
  exact context_imp_elim (context_specialize H₂ x) H₁


lemma subst_congr_subset_left {x v u : bSet 𝔹} :
    ((bSet.subset (v) (u)) ⊓ (bv_eq (x) (v)) : 𝔹) ≤ (bSet.subset (x) (u)) := by
  rw [subset_unfold' (x := x), subset_unfold' (x := v)]
  apply le_iInf; intro z
  rw [← deduction]
  
  have h_mem : (⨅ w, imp (mem (w) (v)) (mem (w) (u))) ⊓ bv_eq (x) (v) ⊓ mem (z) (x) ≤ mem (z) (v) := by
    calc (⨅ w, imp (mem (w) (v)) (mem (w) (u))) ⊓ bv_eq (x) (v) ⊓ mem (z) (x)
        ≤ bv_eq (x) (v) ⊓ mem (z) (x) :=
          le_inf (inf_le_left.trans inf_le_right) inf_le_right
      _ ≤ mem (z) (v) := subst_congr_mem_right
  have h_sub : (⨅ w, imp (mem (w) (v)) (mem (w) (u))) ⊓ mem (z) (v) ≤ mem (z) (u) := by
    have hspec : (⨅ w, imp (mem (w) (v)) (mem (w) (u))) ≤ imp (mem (z) (v)) (mem (z) (u)) := iInf_le _ z
    exact le_trans (le_inf (inf_le_left.trans hspec) inf_le_right) bv_imp_elim
  calc (⨅ w, imp (mem (w) (v)) (mem (w) (u))) ⊓ bv_eq (x) (v) ⊓ mem (z) (x)
      ≤ (⨅ w, imp (mem (w) (v)) (mem (w) (u))) ⊓ mem (z) (v) :=
        le_inf (inf_le_left.trans inf_le_left) h_mem
    _ ≤ mem (z) (u) := h_sub


lemma subst_congr_subset_right {x v u : bSet 𝔹} :
    ((bSet.subset (v) (u)) ⊓ (bv_eq (u) (x)) : 𝔹) ≤ (bSet.subset (v) (x)) := by
  rw [subset_unfold, subset_unfold]
  apply le_iInf; intro j
  rw [← deduction]
  
  calc (⨅ j', imp (v.bval j') (mem (v.func j') (u))) ⊓ bv_eq (u) (x) ⊓ v.bval j
      ≤ (imp (v.bval j) (mem (v.func j) (u))) ⊓ v.bval j ⊓ bv_eq (u) (x) :=
        le_inf (le_inf ((inf_le_left.trans inf_le_left).trans (iInf_le _ j)) inf_le_right)
               (inf_le_left.trans inf_le_right)
    _ ≤ mem (v.func j) (u) ⊓ bv_eq (u) (x) :=
        le_inf (le_trans inf_le_left bv_imp_elim) inf_le_right
    _ ≤ mem (v.func j) (x) := by
        rw [inf_comm]; exact subst_congr_mem_right


lemma bv_rw'₀ {x y : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ bv_eq (x) (y)) {ϕ : bSet 𝔹 → 𝔹}
    {h_congr : ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y} {H_new : Γ ≤ ϕ y} : Γ ≤ ϕ x :=
  poset_yoneda_inv Γ (h_congr _ _) (le_inf (by rwa [bv_eq_symm]) H_new)


abbrev B_ext (ϕ : bSet 𝔹 → 𝔹) : Prop :=
  ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y


lemma bv_rw' {x y : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ bv_eq (x) (y)) {ϕ : bSet 𝔹 → 𝔹}
    {h_congr : B_ext ϕ} {H_new : Γ ≤ ϕ y} : Γ ≤ ϕ x :=
  bv_rw'₀ H (h_congr := h_congr) (H_new := H_new)


@[simp]  lemma B_ext_bv_eq_left {y : bSet 𝔹} : B_ext (fun x => bv_eq (x) (y)) :=
  fun _ _ => by rw [bv_eq_symm (x := _) (y := _)]; exact bv_eq_trans


@[simp]  lemma B_ext_bv_eq_right {x : bSet 𝔹} : B_ext (fun y => bv_eq (x) (y)) :=
  fun _ _ => by rw [inf_comm]; exact bv_eq_trans


@[simp]  lemma B_ext_mem_left {y : bSet 𝔹} : B_ext (fun x => mem (x) (y)) :=
  fun _ _ => subst_congr_mem_left


@[simp]  lemma B_ext_mem_right {x : bSet 𝔹} : B_ext (fun y => mem (x) (y)) :=
  fun _ _ => subst_congr_mem_right


@[simp]  lemma B_ext_subset_left {y : bSet 𝔹} : B_ext (fun x => bSet.subset (x) (y)) :=
  fun _ _ => by rw [inf_comm, bv_eq_symm]; exact subst_congr_subset_left


@[simp]  lemma B_ext_subset_right {x : bSet 𝔹} : B_ext (fun y => bSet.subset (x) (y)) :=
  fun _ _ => by rw [inf_comm]; exact subst_congr_subset_right


@[simp]  lemma B_ext_sup {ϕ₁ ϕ₂ : bSet 𝔹 → 𝔹} {h₁ : B_ext ϕ₁} {h₂ : B_ext ϕ₂} :
    B_ext (fun x => ϕ₁ x ⊔ ϕ₂ x) := by
  intros x y
  rw [inf_comm, deduction]
  apply sup_le
  · rw [← deduction]; exact le_trans (by rw [inf_comm]; exact h₁ x y) le_sup_left
  · rw [← deduction]; exact le_trans (by rw [inf_comm]; exact h₂ x y) le_sup_right


@[simp]  lemma B_ext_inf {ϕ₁ ϕ₂ : bSet 𝔹 → 𝔹} (h₁ : B_ext ϕ₁) (h₂ : B_ext ϕ₂) :
    B_ext (fun x => ϕ₁ x ⊓ ϕ₂ x) := by
  intros x y
  apply le_inf
  · exact le_trans (inf_le_inf_left _ inf_le_left) (h₁ x y)
  · exact le_trans (inf_le_inf_left _ inf_le_right) (h₂ x y)


@[simp]  lemma B_ext_imp {ϕ₁ ϕ₂ : bSet 𝔹 → 𝔹} {h₁ : B_ext ϕ₁} {h₂ : B_ext ϕ₂} :
    B_ext (fun x => imp (ϕ₁ x) (ϕ₂ x)) := by
  intros x y
  rw [← deduction]
  
  
  
  
  have step1 : bv_eq (x) (y) ⊓ (imp (ϕ₁ x) (ϕ₂ x)) ⊓ ϕ₁ y ≤ ϕ₁ x := by
    apply le_trans _ (h₁ y x)
    · exact le_inf (inf_le_left.trans (by rw [bv_eq_symm]; exact inf_le_left)) inf_le_right
  have step2 : bv_eq (x) (y) ⊓ (imp (ϕ₁ x) (ϕ₂ x)) ⊓ ϕ₁ y ≤ ϕ₂ x :=
    le_trans (le_inf (inf_le_left.trans inf_le_right) step1) bv_imp_elim
  exact le_trans (le_inf (inf_le_left.trans inf_le_left) step2) (h₂ x y)


@[simp]  lemma B_ext_const {b : 𝔹} : B_ext (fun _ : bSet 𝔹 => b) :=
  fun _ _ => inf_le_right


@[simp]  lemma B_ext_neg {ϕ₁ : bSet 𝔹 → 𝔹} {h : B_ext ϕ₁} : B_ext (fun x => (ϕ₁ x)ᶜ) := by
  simp only [← imp_bot]
  exact B_ext_imp (h₁ := h) (h₂ := B_ext_const)


@[simp]  lemma B_ext_iInf {ι : Type*} {Ψ : ι → (bSet 𝔹 → 𝔹)} {h : ∀ i, B_ext (Ψ i)} :
    B_ext (fun x => ⨅ i, Ψ i x) := by
  intros x y
  apply le_iInf; intro i
  apply bv_specialize_right i
  exact h i x y


@[simp]  lemma B_ext_iSup {ι : Type*} {ψ : ι → (bSet 𝔹 → 𝔹)} {h : ∀ i, B_ext (ψ i)} :
    B_ext (fun x => ⨆ i, ψ i x) := by
  intros x y
  apply bv_cases_right; intro i
  apply bv_use i
  exact h i x y


abbrev B_congr (t : bSet 𝔹 → bSet 𝔹) : Prop :=
  ∀ {x₁ x₂ : bSet 𝔹} {Γ : 𝔹}, Γ ≤ bv_eq (x₁) (x₂) → Γ ≤ bv_eq (t x₁) (t x₂)


@[simp]  lemma B_ext_term (ϕ : bSet 𝔹 → 𝔹) (t : bSet 𝔹 → bSet 𝔹)
    (H : B_ext ϕ) (H' : B_congr t) :
    B_ext (fun z => ϕ (t z)) := by
  intros x y
  
  calc bv_eq (x) (y) ⊓ ϕ (t x)
      ≤ bv_eq (t x) (t y) ⊓ ϕ (t x) :=
        le_inf (H' inf_le_left) inf_le_right
    _ ≤ ϕ (t y) := H (t x) (t y)


lemma bv_rw'' {x y : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ bv_eq (x) (y)) {ϕ : bSet 𝔹 → 𝔹}
    (H_new : Γ ≤ ϕ x) (h_congr : B_ext ϕ) : Γ ≤ ϕ y :=
  poset_yoneda_inv Γ (h_congr x y) (le_inf H H_new)


lemma mem_congr {Γ : 𝔹} {x₁ x₂ y₁ y₂ : bSet 𝔹}
    (H₁ : Γ ≤ bv_eq (x₁) (y₁)) (H₂ : Γ ≤ bv_eq (x₂) (y₂)) (H₃ : Γ ≤ mem (x₁) (x₂)) :
    Γ ≤ mem (y₁) (y₂) := by
  apply bv_rw' (H := by rwa [bv_eq_symm]) (h_congr := B_ext_mem_left)
  apply bv_rw' (H := by rwa [bv_eq_symm]) (h_congr := B_ext_mem_right)
  exact H₃


abbrev b_setoid (Γ : 𝔹) : Setoid (bSet 𝔹) :=
  { r := bv_eq' Γ
    iseqv := ⟨fun _ => bv_refl, fun h => bv_symm h, fun h1 h2 => bv_trans h1 h2⟩ }


lemma bv_cc_mk_iff {Γ : 𝔹} {x y : bSet 𝔹} :
    Γ ≤ bv_eq (x) (y) ↔ (@Quotient.mk (bSet 𝔹) (b_setoid Γ) x) = (@Quotient.mk (bSet 𝔹) (b_setoid Γ) y) := by
  constructor
  · intro h; exact Quotient.sound h
  · intro h; exact Quotient.exact h


lemma bv_cc_mk {Γ : 𝔹} {x y : bSet 𝔹} (H : Γ ≤ bv_eq (x) (y)) :
    (@Quotient.mk (bSet 𝔹) (b_setoid Γ) x) = (@Quotient.mk (bSet 𝔹) (b_setoid Γ) y) :=
  bv_cc_mk_iff.mp H


def b_setoid_mem (Γ : 𝔹) :
    Quotient (b_setoid Γ) → Quotient (b_setoid Γ) → Prop :=
  Quotient.lift₂ (fun x y => Γ ≤ mem (x) (y))
    (by intros a₁ b₁ a₂ b₂ H_eqv₁ H_eqv₂
        apply propext; constructor <;> intro H
        · exact mem_congr H_eqv₁ H_eqv₂ H
        · exact mem_congr (bv_symm H_eqv₁) (bv_symm H_eqv₂) H)


lemma bv_cc_mk_mem_iff {Γ : 𝔹} {x y : bSet 𝔹} :
    Γ ≤ mem (x) (y) ↔ b_setoid_mem Γ (@Quotient.mk (bSet 𝔹) (b_setoid Γ) x)
      (@Quotient.mk (bSet 𝔹) (b_setoid Γ) y) := by
  rfl


lemma bv_cc_mk_mem {Γ : 𝔹} {x y : bSet 𝔹} (H : Γ ≤ mem (x) (y)) :
    b_setoid_mem Γ (@Quotient.mk (bSet 𝔹) (b_setoid Γ) x) (@Quotient.mk (bSet 𝔹) (b_setoid Γ) y) :=
  bv_cc_mk_mem_iff.mp H









def is_definite (u : bSet 𝔹) : Prop := ∀ i : u.type, u.bval i = ⊤


lemma eq_empty {u : bSet 𝔹} : bv_eq (u) (∅) = (⨆ i, u.bval i)ᶜ := by
  apply le_antisymm
  · 
    rw [compl_iSup]
    apply le_iInf; intro i
    
    rw [← imp_bot, ← deduction]
    
    have h2 : mem (u.func i) (∅) = ⊥ := by
      rw [mem_unfold]; exact exists_over_empty _
    
    have h1 : bv_eq (u) (∅) ≤ imp (u.bval i) (mem (u.func i) (∅)) := by
      rw [bv_eq_unfold]; exact inf_le_left.trans (iInf_le _ i)
    rw [h2] at h1
    
    rw [imp_bot] at h1
    exact le_trans (le_inf (inf_le_left.trans h1) inf_le_right) disjoint_compl_left.le_bot
  · 
    rw [bv_eq_unfold]
    apply le_inf
    · apply le_iInf; intro j
      
      have : mem (u.func j) (∅) = ⊥ := by rw [mem_unfold]; exact exists_over_empty _
      rw [this, imp_bot]
      exact compl_le_compl (le_iSup _ j)
    · apply le_iInf; intro j; exact j.elim


@[simp]  lemma empty_subset {x : bSet 𝔹} {Γ : 𝔹} : Γ ≤ bSet.subset (∅) (x) := by
  rw [subset_unfold]
  apply le_iInf; intro i
  exact i.elim


lemma empty_spec {x : bSet 𝔹} {Γ : 𝔹} : Γ ≤ (mem (x) (∅))ᶜ := by
  have : mem (x) (∅) = ⊥ := by rw [mem_unfold]; exact exists_over_empty _
  rw [this, compl_bot]; exact le_top


lemma bot_of_mem_empty {x : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ mem (x) (∅)) : Γ ≤ ⊥ := by
  have hmem : mem (x) (∅) = ⊥ := by rw [mem_unfold]; exact exists_over_empty _
  rw [hmem] at H; exact H


@[simp]  lemma subst_congr_insert1_left {u w v : bSet 𝔹} :
    bv_eq (u) (w) ≤ bv_eq (bSet.insert1 u v) (bSet.insert1 w v) := by
  cases v with | mk α A B =>
  simp only [bSet.insert1, bSet.insert, bv_eq, mem, iInf_option, iSup_option,
    top_inf_eq, inf_top_eq]
  apply le_inf
  · 
    apply le_inf
    · 
      
      have : imp ((⊤ : 𝔹)) ((bv_eq (u) (w) ⊔ ⨆ b, B b ⊓ bv_eq (u) (A b))) = bv_eq (u) (w) ⊔ ⨆ b, B b ⊓ bv_eq (u) (A b) := by
        unfold imp; simp
      rw [this]; exact le_sup_left
    · apply le_iInf; intro i
      
      
      
      
      rw [← deduction]
      exact le_trans inf_le_right (le_trans (mem_mk' (mk α A B) i) le_sup_right)
  · 
    apply le_inf
    · 
      
      
      
      have : imp ((⊤ : 𝔹)) ((bv_eq (u) (w) ⊔ ⨆ b, B b ⊓ bv_eq (A b) (w))) = bv_eq (u) (w) ⊔ ⨆ b, B b ⊓ bv_eq (A b) (w) := by
        unfold imp; simp
      rw [this]; exact le_sup_left
    · apply le_iInf; intro i
      rw [← deduction]
      
      
      
      
      
      
      
      apply le_trans inf_le_right
      apply le_trans _ le_sup_right
      exact le_iSup_of_le i (by simp [bv_eq_refl])


@[simp]  lemma subst_congr_insert1_left' {u w v : bSet 𝔹} {c : 𝔹} (h : c ≤ bv_eq (u) (w)) :
    c ≤ bv_eq (bSet.insert1 u v) (bSet.insert1 w v) :=
  le_trans h subst_congr_insert1_left


@[simp]  lemma subst_congr_insert1_right {u w v : bSet 𝔹} :
    bv_eq (u) (w) ≤ bv_eq (bSet.insert1 v u) (bSet.insert1 v w) := by
  rw [eq_iff_subset_subset (x := bSet.insert1 v u) (y := bSet.insert1 v w)]
  apply le_inf
  · 
    rw [subset_unfold']
    apply le_iInf; intro z
    rw [← deduction, show mem (z) (bSet.insert1 v u) = bv_eq (z) (v) ⊔ mem (z) (u) from mem_insert1,
        show mem (z) (bSet.insert1 v w) = bv_eq (z) (v) ⊔ mem (z) (w) from mem_insert1]
    apply bv_or_elim_right
    · exact le_trans inf_le_right le_sup_left
    · apply le_trans _ le_sup_right; exact subst_congr_mem_right
  · 
    rw [subset_unfold']
    apply le_iInf; intro z
    rw [← deduction, show mem (z) (bSet.insert1 v w) = bv_eq (z) (v) ⊔ mem (z) (w) from mem_insert1,
        show mem (z) (bSet.insert1 v u) = bv_eq (z) (v) ⊔ mem (z) (u) from mem_insert1]
    apply bv_or_elim_right
    · exact le_trans inf_le_right le_sup_left
    · apply le_trans _ le_sup_right
      rw [bv_eq_symm]; exact subst_congr_mem_right


@[simp]  lemma subst_congr_insert1_right' {u w v : bSet 𝔹} {c : 𝔹} (h : c ≤ bv_eq (u) (w)) :
    c ≤ bv_eq (bSet.insert1 v u) (bSet.insert1 v w) :=
  le_trans h subst_congr_insert1_right


@[simp]  lemma subst_congr_insert1_left'' {u w v : bSet 𝔹} {c : 𝔹} (h : c ≤ bv_eq (u) (w)) :
    c ≤ bv_eq ((bSet.insert1 v (bSet.insert1 u ∅))) ((bSet.insert1 v (bSet.insert1 w ∅))) :=
  subst_congr_insert1_right' (subst_congr_insert1_left' h)


@[simp]  lemma subst_congr_insert1_right'' {u w v : bSet 𝔹} {c : 𝔹} (h : c ≤ bv_eq (u) (w)) :
    c ≤ bv_eq ((bSet.insert1 u (bSet.insert1 v ∅))) ((bSet.insert1 w (bSet.insert1 v ∅))) :=
  le_trans h subst_congr_insert1_left




@[simp]  lemma eq_singleton_of_eq {x y : bSet 𝔹} {c : 𝔹} (h : c ≤ bv_eq (x) (y)) :
    c ≤ bv_eq ((bSet.insert1 x ∅)) ((bSet.insert1 y ∅)) :=
  subst_congr_insert1_left' h


lemma eq_of_eq_singleton {x y : bSet 𝔹} {c : 𝔹} (h : c ≤ bv_eq ((bSet.insert1 x ∅)) ((bSet.insert1 y ∅))) :
    c ≤ bv_eq (x) (y) := by
  
  have mem_eq : mem (x) (bSet.insert1 y ∅) = bv_eq (x) (y) := by
    show mem (x) (bSet.insert1 y ∅) = bv_eq (x) (y)
    rw [show bSet.insert1 y ∅ = insert y ∅ from rfl, mem_insert1]
    have : mem (x) ((∅ : bSet 𝔹)) = ⊥ := by rw [mem_unfold]; exact exists_over_empty _
    rw [this, sup_bot_eq]
  
  
  
  have h1 : bv_eq (bSet.insert1 x ∅) (bSet.insert1 y ∅) ≤ bSet.subset (bSet.insert1 x ∅) (bSet.insert1 y ∅) := by
    rw [bv_eq_unfold]; exact inf_le_left
  have h2 : bSet.subset (bSet.insert1 x ∅) (bSet.insert1 y ∅) ≤ mem (x) (bSet.insert1 y ∅) := by
    rw [subset_unfold']
    apply iInf_le_of_le x
    
    
    have hmem : mem (x) (bSet.insert1 x ∅) = ⊤ := by
      rw [show bSet.insert1 x ∅ = insert x ∅ from rfl, mem_insert1]
      simp [bv_eq_refl, mem_unfold, exists_over_empty]
    unfold imp
    rw [hmem, compl_top, bot_sup_eq]
  rw [mem_eq] at h2
  exact le_trans (le_trans h h1) h2


lemma eq_singleton_iff_eq {x y : bSet 𝔹} {c : 𝔹} :
    c ≤ bv_eq ((bSet.insert1 x ∅)) ((bSet.insert1 y ∅)) ↔ c ≤ bv_eq (x) (y) :=
  ⟨fun h => eq_of_eq_singleton h, fun h => eq_singleton_of_eq h⟩


lemma singleton_unfold {x : bSet 𝔹} : (insert x (∅ : bSet 𝔹)) = bSet.insert1 x ∅ := rfl


@[simp]  lemma singleton_type {x : bSet 𝔹} :
    (type (bSet.insert1 x ∅)) = Option PEmpty := by
  simp only [bSet.insert1, bSet.insert, bSet.type, empty, bSet.mk.injEq]
  rfl


@[simp]  lemma singleton_func {x : bSet 𝔹} {o : Option PEmpty} :
    func (bSet.insert1 x ∅) o = Option.casesOn o x (fun e => e.elim) := by
  simp only [bSet.insert1, bSet.insert]
  cases o with
  | none => rfl
  | some e => exact (e.elim)


@[simp]  lemma singleton_bval {x : bSet 𝔹} {o : Option PEmpty} :
    bval (bSet.insert1 x ∅) o = Option.casesOn o ⊤ (fun e => e.elim) := by
  simp only [bSet.insert1, bSet.insert]
  cases o with
  | none => rfl
  | some e => exact (e.elim)


@[simp]  lemma singleton_bval_none {x : bSet 𝔹} : bval (bSet.insert1 x ∅) none = ⊤ := by
  have := singleton_bval (x := x) (o := none)
  simp at this; exact this




def mixture {ι : Type u} (a : ι → 𝔹) (u : ι → bSet 𝔹) : bSet 𝔹 :=
  ⟨Σ (i : ι), (u i).type, fun x => (u x.1).func x.2,
    fun x => ⨆ (j : ι), a j ⊓ mem ((u x.1).func x.2) (u j)⟩



abbrev bool_map {α : Type*} (a₁ a₂ : α) : ULift Bool → α :=
  fun x => Bool.rec a₁ a₂ x.down


def two_term_mixture (a₁ a₂ : 𝔹) (h_anti : a₁ ⊓ a₂ = ⊥) (u₁ u₂ : bSet 𝔹) : bSet 𝔹 :=
  @mixture 𝔹 _ (ULift Bool) (bool_map a₁ a₂) (bool_map u₁ u₂)


@[simp]  lemma bval_mixture {ι : Type u} {a : ι → 𝔹} {u : ι → bSet 𝔹} :
    (mixture a u).bval = fun x => ⨆ (j : ι), a j ⊓ mem ((u x.1).func x.2) (u j) := rfl


@[simp]  lemma two_term_mixture_bval (a₁ a₂ : 𝔹) (h_anti : a₁ ⊓ a₂ = ⊥) (u₁ u₂ : bSet 𝔹) :
    ∀ i, (two_term_mixture a₁ a₂ h_anti u₁ u₂).bval i =
      (a₁ ⊓ (mem ((two_term_mixture a₁ a₂ h_anti u₁ u₂).func i) (u₁))) ⊔
      (a₂ ⊓ (mem ((two_term_mixture a₁ a₂ h_anti u₁ u₂).func i) (u₂))) := fun i => by
  simp only [two_term_mixture, bval_mixture, bool_map]
  
  apply le_antisymm
  · apply iSup_le; intro ⟨j⟩; cases j
    · exact le_sup_left
    · exact le_sup_right
  · apply sup_le
    · exact le_iSup_of_le ⟨false⟩ le_rfl
    · exact le_iSup_of_le ⟨true⟩ le_rfl


def floris_mixture {ι : Type u} (a : ι → 𝔹) (u : ι → bSet 𝔹) : bSet 𝔹 :=
  ⟨Σ (i : ι), (u i).type, fun x => (u x.1).func x.2, fun x => a x.1 ⊓ (u x.1).bval x.2⟩


lemma two_term_mixture_h_star (a₁ a₂ : 𝔹) (h_anti : a₁ ⊓ a₂ = ⊥) (u₁ u₂ : bSet 𝔹) :
    ∀ i j : ULift Bool, (bool_map a₁ a₂) i ⊓ (bool_map a₁ a₂) j ≤
      bv_eq ((bool_map u₁ u₂) i) ((bool_map u₁ u₂) j) := by
  intro ⟨bi⟩ ⟨bj⟩
  cases bi <;> cases bj <;> simp [bool_map, bv_eq_refl]
  all_goals simp [bool_map, h_anti, inf_comm]


lemma mixing_lemma' {ι : Type u} (a : ι → 𝔹) (τ : ι → bSet 𝔹)
    (h_star : ∀ i j : ι, a i ⊓ a j ≤ bv_eq (τ i) (τ j)) :
    ∀ i : ι, a i ≤ bv_eq ((mixture a τ)) (τ i) := fun i => by
  rw [bv_eq_unfold]
  apply le_inf
  · 
    apply le_iInf; intro ⟨i_z_fst, i_z_snd⟩
    rw [← deduction]
    
    simp only [bval_mixture, mixture, func, bval]
    rw [inf_iSup_eq]
    apply iSup_le; intro j
    
    
    rw [← inf_assoc]
    
    have h_eq := h_star i j
    
    
    
    have heq : a i ⊓ a j ≤ bv_eq (τ i) (τ j) := h_eq
    try simp only [func, ← inf_assoc] at *
    calc a i ⊓ a j ⊓ mem ((τ i_z_fst).func i_z_snd) (τ j)
        ≤ (bv_eq (τ i) (τ j)) ⊓ mem ((τ i_z_fst).func i_z_snd) (τ j) :=
          le_inf (inf_le_left.trans heq) inf_le_right
      _ = (bv_eq (τ j) (τ i)) ⊓ mem ((τ i_z_fst).func i_z_snd) (τ j) := by rw [bv_eq_symm]
      _ ≤ mem ((τ i_z_fst).func i_z_snd) (τ i) := subst_congr_mem_right
  · 
    apply le_iInf; intro i_z
    rw [← deduction]
    
    
    
    
    apply le_trans _ (mem_mk' (mixture a τ) ⟨i, i_z⟩)
    
    simp only [bval_mixture, mixture, func]
    
    apply le_iSup_of_le i
    
    exact le_inf inf_le_left (inf_le_right.trans (mem_mk' (τ i) i_z))


lemma mixing_lemma {ι : Type u} (a : ι → 𝔹) (τ : ι → bSet 𝔹)
    (h_star : ∀ i j : ι, a i ⊓ a j ≤ bv_eq (τ i) (τ j)) :
    ∃ x, ∀ i : ι, a i ≤ bv_eq (x) (τ i) :=
  ⟨mixture a τ, fun i => mixing_lemma' a τ h_star i⟩


lemma mixing_lemma_two_term (a₁ a₂ : 𝔹) (h_anti : a₁ ⊓ a₂ = ⊥) (u₁ u₂ : bSet 𝔹) :
    a₁ ≤ (bv_eq (two_term_mixture a₁ a₂ h_anti u₁ u₂) (u₁)) ∧
    a₂ ≤ (bv_eq (two_term_mixture a₁ a₂ h_anti u₁ u₂) (u₂)) := by
  have h := mixing_lemma' (bool_map a₁ a₂) (bool_map u₁ u₂)
    (two_term_mixture_h_star a₁ a₂ h_anti u₁ u₂)
  exact ⟨h ⟨false⟩, h ⟨true⟩⟩



section smallness
variable {ϕ : bSet 𝔹 → 𝔹}


@[simp] noncomputable def fiber_lift (b : ϕ '' Set.univ) :=
  Classical.indefiniteDescription (fun a : bSet 𝔹 => ϕ a = b.val) (by
    obtain ⟨x, _, hx⟩ := b.2
    exact ⟨x, hx⟩)


noncomputable def B_small_witness : bSet 𝔹 :=
  ⟨ϕ '' Set.univ, fun b => (fiber_lift b).val, fun _ => ⊤⟩


@[simp]  lemma B_small_witness_spec : ∀ b, ϕ ((@B_small_witness _ _ ϕ).func b) = b.val :=
  fun b => (fiber_lift b).2


lemma B_small_witness_supr :
    (⨆ (x : bSet 𝔹), ϕ x) = ⨆ (b : (@B_small_witness _ _ ϕ).type), ϕ (B_small_witness.func b) := by
  apply le_antisymm
  · apply iSup_le; intro x
    let b : (@B_small_witness _ _ ϕ).type :=
      ⟨ϕ x, Set.mem_image_of_mem _ (Set.mem_univ _)⟩
    apply le_iSup_of_le b
    
    have h := @B_small_witness_spec _ _ ϕ b
    
    simp only [b, Subtype.coe_mk] at h
    exact h.symm.le
  · apply iSup_le; intro b
    apply le_iSup_of_le (fiber_lift b).val
    simp only [B_small_witness, func]
    exact le_rfl


@[simp] abbrev not_b (b : 𝔹) : Set 𝔹 := {y | y ≠ b}



section well_ordering
variable {α : Type*} (r : α → α → Prop) [IsWellOrder α r]


def down_set (a : α) : Set α := {a' | r a' a}


def down_set' (a : α) : Set α := insert a (down_set r a)


lemma down_set_trans {a b : α} (h : r a b) : down_set r a ⊆ down_set r b := by
  intro x (H : r x a)
  exact (inferInstance : IsTrans α r).trans x a b H h

end well_ordering

variable (r : type (@B_small_witness _ _ ϕ) → type (@B_small_witness _ _ ϕ) → Prop)
variable [IsWellOrder (type (@B_small_witness _ _ ϕ)) r]


lemma down_set_mono_supr {a b : type B_small_witness} (h : r a b)
    {s : type (@B_small_witness _ _ ϕ) → 𝔹} :
    (⨆ i ∈ down_set r a, s i) ≤ (⨆ i ∈ down_set r b, s i) :=
  biSup_mono (fun i H => down_set_trans r h H)


lemma down_set'_mono_supr {a b : type B_small_witness} (h : r a b)
    {s : type (@B_small_witness _ _ ϕ) → 𝔹} :
    (⨆ i ∈ down_set' r a, s i) ≤ (⨆ i ∈ down_set' r b, s i) :=
  biSup_mono (fun i H => by
    rcases H with rfl | H
    · exact Or.inr h
    · exact Or.inr (down_set_trans r h H))


def witness_antichain (b : type (@B_small_witness _ _ ϕ)) : 𝔹 :=
  b.val \ ⨆ (b' : ↑(down_set r b)), b'.val.val


lemma r_trichotomy (x y : type B_small_witness) : r x y ∨ x = y ∨ r y x :=
  @trichotomous _ r _ x y


lemma dichotomy_of_neq (x y : type B_small_witness) : x ≠ y → r x y ∨ r y x := by
  intro h
  rcases r_trichotomy r x y with h1 | rfl | h1
  · exact Or.inl h1
  · exact absurd rfl h
  · exact Or.inr h1


lemma not_ge_of_in_down_set (a b : type B_small_witness) : a ∈ down_set r b → ¬ r b a := by
  intro H H'
  have H'' : r a b := H
  have : r a a := Trans.trans H'' H'
  exact absurd this (irrefl a)


lemma witness_antichain_index {i j : type B_small_witness} (h_neq : i ≠ j) :
    witness_antichain r i ⊓ witness_antichain r j = ⊥ := by
  apply bot_unique
  simp only [witness_antichain, sdiff_eq]
  
  rcases dichotomy_of_neq r i j h_neq with hij | hji
  · 
    
    
    have h_mem : i.val ≤ ⨆ (b' : ↑(down_set r j)), b'.val.val :=
      le_iSup_of_le ⟨i, hij⟩ le_rfl
    
    have step1 : i.val ⊓ (⨆ (b' : ↑(down_set r j)), b'.val.val)ᶜ ≤ ⊥ := by
      have : i.val ⊓ (⨆ (b' : ↑(down_set r j)), b'.val.val)ᶜ ≤
          (⨆ (b' : ↑(down_set r j)), b'.val.val) ⊓ (⨆ (b' : ↑(down_set r j)), b'.val.val)ᶜ :=
        inf_le_inf_right _ h_mem
      exact le_trans this (le_of_eq inf_compl_eq_bot)
    
    exact le_trans (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)) step1
  · 
    have h_mem : j.val ≤ ⨆ (b' : ↑(down_set r i)), b'.val.val :=
      le_iSup_of_le ⟨j, hji⟩ le_rfl
    have step1 : (⨆ (b' : ↑(down_set r i)), b'.val.val)ᶜ ⊓ j.val ≤ ⊥ := by
      have : (⨆ (b' : ↑(down_set r i)), b'.val.val)ᶜ ⊓ j.val ≤
          (⨆ (b' : ↑(down_set r i)), b'.val.val)ᶜ ⊓ (⨆ (b' : ↑(down_set r i)), b'.val.val) :=
        inf_le_inf_left _ h_mem
      exact le_trans this (le_of_eq (by rw [inf_comm, inf_compl_eq_bot]))
    
    exact le_trans (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_left)) step1





lemma witness_antichain_antichain :
    ∀ i j : type (@B_small_witness _ _ ϕ), i ≠ j →
    witness_antichain r i ⊓ witness_antichain r j = ⊥ :=
  fun _i _j h => witness_antichain_index r h


lemma witness_antichain_property : ∀ b : type (@B_small_witness _ _ ϕ), witness_antichain r b ≤ b.val := by
  intro b; unfold witness_antichain; exact sdiff_le


lemma supr_antichain2_contains :
    (⨆ (b' : type (@B_small_witness _ _ ϕ)), ϕ (func (@B_small_witness _ _ ϕ) b')) ≤
    ⨆ (b : type (@B_small_witness _ _ ϕ)), witness_antichain r b := by
  apply iSup_le
  intro i
  
  have hspec := @B_small_witness_spec _ _ ϕ i
  rw [hspec]
  
  apply (IsWellOrder.wf (r := r)).induction i
  intro i ih
  
  
  calc i.val
      = witness_antichain r i ⊔ (i.val ⊓ ⨆ (j : ↑(down_set r i)), j.val.val) := by
          simp only [witness_antichain]; exact (sup_sdiff_inf _ _).symm
    _ ≤ (⨆ b, witness_antichain r b) ⊔ (⨆ b, witness_antichain r b) := by
          apply sup_le_sup
          · exact le_iSup (witness_antichain r) i
          · 
            calc i.val ⊓ ⨆ (j : ↑(down_set r i)), j.val.val
                ≤ ⨆ (j : ↑(down_set r i)), j.val.val := inf_le_right
              _ ≤ ⨆ b, witness_antichain r b := by
                  apply iSup_le; intro ⟨j, hj⟩; exact ih j hj
    _ = ⨆ b, witness_antichain r b := sup_idem _

end smallness




lemma maximum_principle (ϕ : bSet 𝔹 → 𝔹) (h_congr : B_ext ϕ) : ∃ u, (⨆ (x : bSet 𝔹), ϕ x) = ϕ u := by
  
  obtain ⟨r, hr⟩ : ∃ r : (@B_small_witness 𝔹 _ ϕ).type → (@B_small_witness 𝔹 _ ϕ).type → Prop,
      IsWellOrder ((@B_small_witness 𝔹 _ ϕ).type) r :=
    ⟨WellOrderingRel, WellOrderingRel.isWellOrder⟩
  haveI : IsWellOrder ((@B_small_witness 𝔹 _ ϕ).type) r := hr
  
  have mixing_hyp : ∀ i j : (@B_small_witness 𝔹 _ ϕ).type,
      witness_antichain r i ⊓ witness_antichain r j ≤
      bv_eq (((@B_small_witness 𝔹 _ ϕ).func i)) (((@B_small_witness 𝔹 _ ϕ).func j)) := by
    intro i j
    by_cases h : i = j
    · subst h; simp [bv_eq_refl]
    · rw [witness_antichain_index r h]; exact bot_le
  
  obtain ⟨u, H_w⟩ := mixing_lemma (witness_antichain r) ((@B_small_witness 𝔹 _ ϕ).func) mixing_hyp
  refine ⟨u, le_antisymm ?_ (le_iSup ϕ u)⟩
  
  rw [B_small_witness_supr]
  apply le_trans (supr_antichain2_contains r)
  apply iSup_le; intro ξ
  
  
  have hw_ξ := H_w ξ
  have hprop_ξ : witness_antichain r ξ ≤ ξ.val := witness_antichain_property r ξ
  have hspec_ξ : ϕ ((@B_small_witness 𝔹 _ ϕ).func ξ) = ξ.val := @B_small_witness_spec 𝔹 _ ϕ ξ
  calc witness_antichain r ξ
      ≤ (bv_eq (u) ((@B_small_witness 𝔹 _ ϕ).func ξ)) ⊓ ϕ ((@B_small_witness 𝔹 _ ϕ).func ξ) :=
          le_inf hw_ξ (hspec_ξ ▸ hprop_ξ)
    _ = (bv_eq ((@B_small_witness 𝔹 _ ϕ).func ξ) (u)) ⊓ ϕ ((@B_small_witness 𝔹 _ ϕ).func ξ) := by
          rw [bv_eq_symm]
    _ ≤ ϕ u := h_congr _ _



lemma exists_convert {ϕ : bSet 𝔹 → 𝔹} {Γ : 𝔹} (H : Γ ≤ ⨆ x, ϕ x)
    (H_congr : B_ext ϕ) : ∃ u, Γ ≤ ϕ u := by
  obtain ⟨u, Hu⟩ := maximum_principle ϕ H_congr
  exact ⟨u, Hu ▸ H⟩


lemma maximum_principle_verbose {ϕ : bSet 𝔹 → 𝔹}
    {h_congr : ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y} {b : 𝔹}
    (h_eq_top : (⨆ (x : bSet 𝔹), ϕ x) = b) : ∃ u, ϕ u = b := by
  obtain ⟨w, h⟩ := maximum_principle ϕ h_congr
  exact ⟨w, h.symm ▸ h_eq_top⟩



lemma weaken_ex_scope {α : Type*} (A : α → bSet 𝔹) (ϕ : bSet 𝔹 → 𝔹) :
    (⨆ (a : α), ϕ (A a)) ≤ (⨆ (x : bSet 𝔹), ϕ x) :=
  iSup_le fun a => le_iSup_of_le (A a) le_rfl


lemma maximum_principle_bounded_top {ϕ : bSet 𝔹 → 𝔹}
    {h_congr : ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y} {α : Type*} {A : α → bSet 𝔹}
    (h_eq_top : (⨆ (a : α), ϕ (A a)) = ⊤) : ∃ u, ϕ u = ⊤ := by
  apply @maximum_principle_verbose 𝔹 _ ϕ h_congr
  have h := weaken_ex_scope A ϕ
  apply le_antisymm le_top
  rw [← h_eq_top]
  exact h


lemma AE_convert {α : Type*} (A : α → bSet 𝔹)
    (B : α → 𝔹) (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹) (h_congr : ∀ z, B_ext (fun x => ϕ z x)) :
    ∀ i : α, ∃ y : bSet 𝔹, (⨅ (j : α), (imp (B j) (⨆ (z : bSet 𝔹), ϕ (A j) z))) ≤
      (imp (B i) (ϕ (A i) y)) := by
  intro i
  obtain ⟨u', H'⟩ := maximum_principle (fun y => ϕ (A i) y) (h_congr (A i))
  exact ⟨u', le_trans (iInf_le (fun j => (imp (B j) (⨆ (z : bSet 𝔹), ϕ (A j) z))) i)
    (@imp_le_of_right_le 𝔹 _ _ _ _ (le_of_eq H'))⟩


lemma AE_convert' (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹) (h_congr : ∀ z, B_ext (fun x => ϕ z x))
    (x : bSet 𝔹) :
    ∀ v : bSet 𝔹, ∃ w : bSet 𝔹, ∀ {Γ : 𝔹},
      (Γ ≤ ⨅ z, imp (mem (z) (x)) (⨆ w, ϕ z w)) → Γ ≤ mem (v) (x) → Γ ≤ ϕ v w := by
  intro v
  obtain ⟨u, Hu⟩ := maximum_principle (fun y => ϕ v y) (h_congr v)
  exact ⟨u, fun H_AE H_mem => by
    rw [← Hu]
    exact le_trans (le_inf (le_trans H_AE (iInf_le _ v)) H_mem) bv_imp_elim⟩



section mixing_corollaries


variable (X u₁ u₂ : bSet 𝔹) (a₁ a₂ : 𝔹) (h_anti : a₁ ⊓ a₂ = ⊥) (h_partition : a₁ ⊔ a₂ = ⊤)


include h_partition in
lemma two_term_mixture_mem_top (h₁ : mem (u₁) (X) = ⊤) (h₂ : mem (u₂) (X) = ⊤) :
    mem (two_term_mixture a₁ a₂ h_anti u₁ u₂) (X) = ⊤ := by
  apply top_unique
  set U := two_term_mixture a₁ a₂ h_anti u₁ u₂
  have mixing := mixing_lemma_two_term a₁ a₂ h_anti u₁ u₂
  
  calc ⊤ = a₁ ⊔ a₂ := by rw [h_partition]
    _ ≤ (bv_eq (U) (u₁)) ⊔ (bv_eq (U) (u₂)) := sup_le_sup mixing.1 mixing.2
    _ ≤ mem (U) (X) := bv_or_elim
        (by calc bv_eq (U) (u₁) = bv_eq (u₁) (U) := bv_eq_symm
              _ ≤ bv_eq (u₁) (U) ⊓ mem (u₁) (X) := le_inf le_rfl (h₁ ▸ le_top)
              _ ≤ mem (U) (X) := subst_congr_mem_left)
        (by calc bv_eq (U) (u₂) = bv_eq (u₂) (U) := bv_eq_symm
              _ ≤ bv_eq (u₂) (U) ⊓ mem (u₂) (X) := le_inf le_rfl (h₂ ▸ le_top)
              _ ≤ mem (U) (X) := subst_congr_mem_left)


include h_partition in
lemma two_term_mixture_subset_top (H : a₁ = bSet.subset (u₂) (u₁)) :
    ⊤ ≤ bSet.subset (u₂) ((two_term_mixture a₁ a₂ h_anti u₁ u₂)) := by
  set U := two_term_mixture a₁ a₂ h_anti u₁ u₂
  have mixing := mixing_lemma_two_term a₁ a₂ h_anti u₁ u₂
  have h_eq₁ : a₁ ≤ bv_eq (u₁) (U) := mixing.1.trans (le_of_eq bv_eq_symm)
  have h_eq₂ : a₂ ≤ bv_eq (u₂) (U) := mixing.2.trans (le_of_eq bv_eq_symm)
  rw [subset_unfold', le_iInf_iff]
  intro w
  rw [← deduction, top_inf_eq]
  
  
  have h_mem_u₂_le_u₁ : a₁ ⊓ mem (w) (u₂) ≤ mem (w) (u₁) := by
    have hsub : (bSet.subset (u₂) (u₁)) ⊓ mem (w) (u₂) ≤ mem (w) (u₁) := by
      rw [subset_unfold']
      exact le_trans (le_inf (inf_le_left.trans (iInf_le _ w)) inf_le_right) bv_imp_elim
    rw [H]; exact hsub
  
  calc mem (w) (u₂)
      = (a₁ ⊔ a₂) ⊓ mem (w) (u₂) := by rw [h_partition, top_inf_eq]
    _ = a₁ ⊓ mem (w) (u₂) ⊔ a₂ ⊓ mem (w) (u₂) := inf_sup_right a₁ a₂ _
    _ ≤ mem (w) (U) :=
        sup_le
          
          (le_trans (le_inf (inf_le_left.trans h_eq₁) h_mem_u₂_le_u₁) subst_congr_mem_right)
          
          (le_trans (le_inf (inf_le_left.trans h_eq₂) inf_le_right) subst_congr_mem_right)

end mixing_corollaries




lemma core_aux_lemma (ϕ : bSet 𝔹 → 𝔹) (h_congr : ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y)
    (h_definite : (⨆ (w : bSet 𝔹), ϕ w) = ⊤) (v : bSet 𝔹) :
    ∃ u : bSet 𝔹, ϕ u = ⊤ ∧ ϕ v = bv_eq (u) (v) := by
  obtain ⟨w, H_w⟩ := maximum_principle ϕ h_congr
  have H_w_eq : ϕ w = ⊤ := by rw [← H_w, h_definite]
  set b := ϕ v with hb
  have h_inf : b ⊓ bᶜ = ⊥ := inf_compl_eq_bot
  set U := two_term_mixture b bᶜ h_inf v w with hU
  have mixing := mixing_lemma_two_term b bᶜ h_inf v w
  
  have hm1 : b ≤ bv_eq (U) (v) := mixing.1
  have hm2 : bᶜ ≤ bv_eq (U) (w) := mixing.2
  have h_U_eq_v : bv_eq (U) (v) = bv_eq (v) (U) := bv_eq_symm
  have h_U_eq_w : bv_eq (U) (w) = bv_eq (w) (U) := bv_eq_symm
  have h_phi_U : ϕ U = ⊤ := by
    apply top_unique; rw [← sup_compl_eq_top]; apply sup_le
    · exact (le_inf (hm1.trans (le_of_eq h_U_eq_v)) le_rfl).trans (h_congr v U)
    · exact (le_inf (hm2.trans (le_of_eq h_U_eq_w)) (H_w_eq ▸ le_top)).trans (h_congr w U)
  refine ⟨U, h_phi_U, ?_⟩
  apply le_antisymm
  · 
    exact hm1
  · 
    have := h_congr U v; rw [h_phi_U, inf_top_eq] at this; exact this


lemma core_aux_lemma2 (ϕ ψ : bSet 𝔹 → 𝔹) (h_congrϕ : ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y)
    (h_congrψ : ∀ x y, bv_eq (x) (y) ⊓ ψ x ≤ ψ y) (h_sub : ∀ u, ϕ u = ⊤ → ψ u = ⊤)
    (h_definite : (⨆ (w : bSet 𝔹), ϕ w) = ⊤) :
    (⨅ (x : bSet 𝔹), imp (ϕ x) (ψ x)) = ⊤ := by
  apply top_unique; apply le_iInf; intro x
  rw [← deduction, top_inf_eq]
  obtain ⟨u, h₁, h₂⟩ := core_aux_lemma ϕ h_congrϕ h_definite x
  have hψu : ψ u = ⊤ := h_sub u h₁
  
  rw [h₂]
  calc bv_eq (u) (x)
      = bv_eq (u) (x) ⊓ ψ u := by rw [hψu, inf_top_eq]
    _ ≤ ψ x := h_congrψ u x



section smallness'
variable {α : Type u} (ϕ' : bSet 𝔹 → α)


@[simp] noncomputable def fiber_lift' (b : ϕ' '' Set.univ) :
    { x : bSet 𝔹 // ϕ' x = b.val } :=
  Classical.indefiniteDescription (fun a : bSet 𝔹 => ϕ' a = b.val) (by
    obtain ⟨x, _, hx⟩ := b.2; exact ⟨x, hx⟩)

end smallness'



section cores


abbrev pullback_eq_rel {α β : Type*} (f : α → β) (E : β → β → Prop) :
    α → α → Prop :=
  fun a₁ a₂ => E (f a₁) (f a₂)


def core {α : Type u} (u : bSet 𝔹) (S : α → bSet 𝔹) : Prop :=
  (∀ x : α, mem (S x) (u) = ⊤) ∧
  (∀ y : bSet 𝔹, mem (y) (u) = ⊤ → ∃! x_y : α, bv_eq (y) (S x_y) = ⊤)


noncomputable def core_witness {α : Type u} {u : bSet 𝔹} {S : α → bSet 𝔹}
    (h_core : core u S) (x : bSet 𝔹) (h_X : mem (x) (u) = ⊤) :
    Σ' (x_y : α), bv_eq (x) (S x_y) = ⊤ := by
  have h := h_core.2 x h_X
  exact ⟨h.choose, h.choose_spec.1⟩


lemma core_inj {α : Type u} (u : bSet 𝔹) (S : α → bSet 𝔹) (h_core : core u S) :
    Function.Injective S := by
  intro x y H
  have h_left₁ := h_core.1 x
  have he := h_core.2 (S x) h_left₁
  obtain ⟨w1, H1, H2⟩ := he
  have hSxSy : bv_eq (S x) (S y) = ⊤ := by
    have : S y = S x := H.symm; rw [this]; exact bv_eq_refl (S x)
  have Q2 : y = w1 := H2 y hSxSy
  have Q3 : x = w1 := H2 x (bv_eq_refl (S x))
  exact Q3.trans Q2.symm


lemma core_inj' {α : Type u} {u : bSet 𝔹} {S : α → bSet 𝔹} (h_core : core u S) :
    ∀ a b : α, bv_eq (S a) (S b) = ⊤ → a = b := by
  intro x y H
  have h_left₁ := h_core.1 x
  obtain ⟨w1, H1, H2⟩ := h_core.2 (S x) h_left₁
  have Q2 : y = w1 := H2 y H
  have Q3 : x = w1 := H2 x (bv_eq_refl (S x))
  exact Q3.trans Q2.symm


def core.mk_ϕ (u : bSet 𝔹) : bSet 𝔹 → (u.type → 𝔹) :=
  fun x => fun a => u.bval a ⊓ bv_eq (x) (u.func a)


lemma core.mk_ϕ_inj (u : bSet 𝔹) (x y : bSet 𝔹)
    (h₁ : mem (x) (u) = ⊤) (h₂ : mem (y) (u) = ⊤) (H : core.mk_ϕ u x = core.mk_ϕ u y) :
    bv_eq (x) (y) = ⊤ := by
  
  have H' := congr_fun H  
  simp only [core.mk_ϕ] at H'
  
  apply top_unique
  
  
  rw [← h₁, mem_unfold]
  apply iSup_le; intro a
  
  
  calc u.bval a ⊓ bv_eq (x) (u.func a)
      ≤ bv_eq (x) (u.func a) ⊓ bv_eq (u.func a) (y) := by
          apply le_inf inf_le_right
          
          calc u.bval a ⊓ bv_eq (x) (u.func a)
              = u.bval a ⊓ bv_eq (y) (u.func a) := H' a
            _ ≤ bv_eq (y) (u.func a) := inf_le_right
            _ = bv_eq (u.func a) (y) := bv_eq_symm
    _ ≤ bv_eq (x) (y) := bv_eq_trans


noncomputable def core.S' (u : bSet 𝔹) : (core.mk_ϕ u '' Set.univ) → bSet 𝔹 :=
  fun x => (fiber_lift' (core.mk_ϕ u) x).val


def core.α_S'' (u : bSet 𝔹) : Type u :=
  { i : core.mk_ϕ u '' Set.univ // mem (core.S' u i) (u) = ⊤ }


noncomputable def core.S'' (u : bSet 𝔹) : core.α_S'' u → bSet 𝔹 :=
  fun x => core.S' u x.val


lemma core.S'_spec (u : bSet 𝔹) (x : core.mk_ϕ u '' Set.univ) :
    core.mk_ϕ u (core.S' u x) = x.val :=
  (fiber_lift' (core.mk_ϕ u) x).2


def core.bv_eq_top : bSet 𝔹 → bSet 𝔹 → Prop :=
  fun x₁ x₂ => bv_eq (x₁) (x₂) = ⊤


def core.bv_eq_top_setoid : Setoid (bSet 𝔹) where
  r := core.bv_eq_top
  iseqv := {
    refl := fun _ => bv_eq_refl _
    symm := fun h => by simp only [core.bv_eq_top] at *; rwa [bv_eq_symm]
    trans := fun h1 h2 => by
      simp only [core.bv_eq_top] at *
      exact top_unique (le_trans (by rw [h1, h2]; simp) bv_eq_trans)
  }


instance core.S''_setoid (u : bSet 𝔹) : Setoid (core.α_S'' u) where
  r := pullback_eq_rel (core.S'' u) core.bv_eq_top
  iseqv := {
    refl := fun x => bv_eq_refl _
    symm := fun h => by simp only [pullback_eq_rel, core.bv_eq_top] at *; rwa [bv_eq_symm]
    trans := fun h1 h2 => by
      simp only [pullback_eq_rel, core.bv_eq_top] at *
      exact top_unique (le_trans (by rw [h1, h2]; simp) bv_eq_trans)
  }


noncomputable def core.mk_aux (u : bSet 𝔹) :
    (Quotient (@core.S''_setoid 𝔹 _ u)) → bSet 𝔹 :=
  fun x => (core.S'' u) (Quotient.out x)


private def image_mk {α β : Type*} {f : α → β} (a : α) : f '' Set.univ :=
  ⟨f a, Set.mem_image_of_mem _ (Set.mem_univ _)⟩


lemma core.mk (u : bSet 𝔹) : ∃ α : Type u, ∃ S : α → bSet 𝔹, core u S := by
  
  refine ⟨Quotient (@core.S''_setoid 𝔹 _ u), core.mk_aux u, ?_, ?_⟩
  · 
    intro x
    
    
    exact (Quotient.out x).property
  · 
    intro y H_y
    
    let y' := core.S' u (image_mk y)
    
    have H_y' : core.mk_ϕ u y = core.mk_ϕ u y' := (core.S'_spec u (image_mk y)).symm
    
    have H_y'2 : mem (y') (u) = ⊤ := by
      simp only [mem_unfold]
      apply top_unique
      rw [← H_y, mem_unfold]
      apply iSup_le; intro a
      
      have := congr_fun H_y' a
      simp only [core.mk_ϕ] at this
      rw [this]; exact le_iSup (fun i => u.bval i ⊓ bv_eq (y') (u.func i)) a
    
    let y_q : core.α_S'' u := ⟨image_mk y, H_y'2⟩
    
    let y'' := core.mk_aux u ⟦y_q⟧
    
    have H_y'' : bv_eq (y'') (y') = ⊤ := by
      
      
      
      
      exact Quotient.mk_out y_q
    
    have H₃ : bv_eq (y) (y') = ⊤ := core.mk_ϕ_inj u y y' H_y H_y'2 H_y'
    
    have H₁ : bv_eq (y) (y'') = ⊤ := by
      apply top_unique
      calc (⊤ : 𝔹) ≤ bv_eq (y) (y') ⊓ bv_eq (y') (y'') := by
              rw [H₃, show bv_eq (y') (y'') = ⊤ from by rw [bv_eq_symm]; exact H_y'']; simp
        _ ≤ bv_eq (y) (y'') := bv_eq_trans
    
    refine ⟨⟦y_q⟧, H₁, ?_⟩
    
    intro i H_y'''
    
    suffices h : bv_eq (core.mk_aux u i) (y') = ⊤ by
      
      have hiy'' : bv_eq (core.mk_aux u i) (y'') = ⊤ := by
        apply top_unique
        calc (⊤ : 𝔹) ≤ bv_eq (core.mk_aux u i) (y') ⊓ bv_eq (y') (y'') := by
                rw [h, show bv_eq (y') (y'') = ⊤ from by rw [bv_eq_symm]; exact H_y'']; simp
          _ ≤ bv_eq (core.mk_aux u i) (y'') := bv_eq_trans
      
      
      
      
      have hrel : (core.S''_setoid u).r
          (@Quotient.out _ (core.S''_setoid u) i)
          (@Quotient.out _ (core.S''_setoid u) ⟦y_q⟧) := by
        
        
        show core.bv_eq_top (core.S'' u _) (core.S'' u _)
        simp only [core.bv_eq_top, core.S'', core.mk_aux] at hiy'' ⊢
        exact hiy''
      have heq : ⟦(@Quotient.out _ (core.S''_setoid u) i)⟧ =
                 ⟦(@Quotient.out _ (core.S''_setoid u) ⟦y_q⟧)⟧ :=
        Quotient.sound hrel
      rw [Quotient.out_eq, Quotient.out_eq] at heq
      exact heq
    
    apply top_unique
    rw [show (⊤ : 𝔹) = bv_eq (core.mk_aux u i) (y) ⊓ bv_eq (y) (y') by
      rw [show bv_eq (core.mk_aux u i) (y) = ⊤ by rw [bv_eq_symm]; exact H_y''', H₃]; simp]
    exact bv_eq_trans



def bSet_of_core_set {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} (h : core u S)
    (C : Set α) : bSet 𝔹 :=
  ⟨C, fun x => S x, fun _ => ⊤⟩


def bSet_of_core {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} (h : core u S) : bSet 𝔹 :=
  bSet_of_core_set h Set.univ


@[simp]  lemma of_core_type {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} {h : core u S}
    {C : Set α} : (bSet_of_core_set h C).type = C := rfl


@[simp]  lemma of_core_bval {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} {h : core u S}
    {C : Set α} {i : C} : (bSet_of_core_set h C).bval i = ⊤ := rfl


lemma of_core_mem {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} {h : core u S}
    {C : Set α} {i : C} : ⊤ ≤ mem ((bSet_of_core_set h C).func i) (u) :=
  top_le_iff.mpr (h.1 _)



def subset' {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} (h : core u S) : α → α → Prop :=
  fun a₁ a₂ => bSet.subset (S a₁) (S a₂) = ⊤


def subset'_partial_order {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} (h : core u S) :
    PartialOrder α where
  le := subset' h
  le_refl := by intro a; simp [subset', bv_eq_refl]
  le_trans := by
    intro a b c
    simp only [subset']
    intro h₁ h₂
    rw [eq_top_iff] at h₁ h₂ ⊢
    exact subset_trans' h₁ h₂
  le_antisymm := by
    intro a b H₁ H₂
    apply core_inj' h
    simp only [subset'] at H₁ H₂
    rw [eq_top_iff] at H₁ H₂ ⊢
    exact subset_ext H₁ H₂



lemma subset'_trans {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} {h : core u S} {a b c : α}
    (hab : subset' h a b) (hbc : subset' h b c) : subset' h a c := by
  simp only [subset'] at *
  rw [eq_top_iff] at *
  exact subset_trans' hab hbc


lemma subset'_unfold {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} {h : core u S} {a₁ a₂ : α} :
    subset' h a₁ a₂ ↔ bSet.subset (S a₁) (S a₂) = ⊤ := Iff.rfl


abbrev exists_mem (x : bSet 𝔹) : 𝔹 := ⨆ (y : bSet 𝔹), mem (y) (x)


abbrev not_empty (x : bSet 𝔹) : 𝔹 := (bv_eq (x) (∅))ᶜ


lemma exists_mem_of_nonempty (u : bSet 𝔹) {Γ : 𝔹} (H : Γ ≤ (bv_eq (u) (∅))ᶜ) : Γ ≤ ⨆ x, mem (x) (u) := by
  apply le_trans H
  simp [eq_empty]
  intro x
  apply bv_use (u.func x)
  apply mem_mk'


lemma nonempty_of_exists_mem (u : bSet 𝔹) {Γ : 𝔹} (H : Γ ≤ (⨆ x, mem (x) (u))) : Γ ≤ (bv_eq (u) (∅))ᶜ := by
  apply le_trans H
  simp [eq_empty]
  intro x
  rw [mem_unfold]
  apply bv_Or_elim
  intro i
  apply bv_use i
  apply inf_le_left


lemma nonempty_iff_exists_mem {u : bSet 𝔹} {Γ : 𝔹} : Γ ≤ (bv_eq (u) (∅))ᶜ ↔ Γ ≤ ⨆ x, mem (x) (u) :=
  ⟨fun H => exists_mem_of_nonempty _ H, fun H => nonempty_of_exists_mem _ H⟩


lemma empty_iff_forall_not_mem {u : bSet 𝔹} {Γ : 𝔹} :
    Γ ≤ bv_eq (u) (∅) ↔ Γ ≤ ⨅ x, (mem (x) (u))ᶜ := by
  
  
  have h_eq : (bv_eq (u) (∅) : 𝔹) = ⨅ x, (mem (x) (u))ᶜ := by
    have h_compl : (bv_eq (u) (∅) : 𝔹)ᶜ = ⨆ x, mem (x) (u) :=
      le_antisymm (nonempty_iff_exists_mem.mp le_rfl)
                  (nonempty_iff_exists_mem.mpr le_rfl)
    calc (bv_eq (u) (∅) : 𝔹) = ((bv_eq (u) (∅) : 𝔹)ᶜ)ᶜ := compl_compl _ |>.symm
      _ = (⨆ x, mem (x) (u))ᶜ := by rw [h_compl]
      _ = ⨅ x, (mem (x) (u))ᶜ := compl_iSup
  rw [h_eq]


lemma core_aux_lemma3 (u : bSet 𝔹) (h_nonempty : (bv_eq (u) (∅))ᶜ = ⊤) {α : Type u} (S : α → bSet 𝔹)
    (h_core : core u S) : ∀ x, ∃ y ∈ S '' Set.univ, bv_eq (x) (y) = mem (x) (u) := by
  intro x
  
  have h_congr : ∀ a b : bSet 𝔹, bv_eq (a) (b) ⊓ mem (a) (u) ≤ mem (b) (u) :=
    fun a b => subst_congr_mem_left
  have h_definite : (⨆ (w : bSet 𝔹), mem (w) (u)) = ⊤ :=
    top_unique (le_trans (h_nonempty ▸ le_rfl) (exists_mem_of_nonempty u le_rfl))
  obtain ⟨y, h₁, h₂⟩ := core_aux_lemma (fun z => mem (z) (u)) h_congr h_definite x
  
  
  obtain ⟨y', H_y'_eq, -⟩ := h_core.2 y h₁
  
  refine ⟨S y', Set.mem_image_of_mem _ (Set.mem_univ _), ?_⟩
  
  
  
  
  
  have h_rw : bv_eq (x) (S y') = bv_eq (x) (y) := by
    apply bv_rw H_y'_eq (fun z => bv_eq (x) (z))
    intro a b
    rw [inf_comm]; exact bv_eq_trans
  rw [h_rw, bv_eq_symm, h₂]


lemma core_mem_of_mem_image {u y : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} (h_core : core u S) :
    y ∈ S '' Set.univ → mem (y) (u) = ⊤ := by
  rintro ⟨a, -, rfl⟩
  exact h_core.1 a

end cores

section check_names





@[simp]  def check : PSet.{u} → bSet 𝔹
  | ⟨α, A⟩ => ⟨α, fun a => check (A a), fun _ => ⊤⟩




@[simp]  lemma check_type {α : Type u} {A : α → PSet} :
    (check (PSet.mk α A) : bSet 𝔹).type = α := rfl


@[simp]  lemma check_type_iInf {α : Type u} {A : α → PSet} {s : α → 𝔹} :
    (⨅ (a : (check (PSet.mk α A) : bSet 𝔹).type), s a) = (⨅ (a : α), s a : 𝔹) :=
  rfl


@[simp]  lemma check_type_iSup {α : Type u} {A : α → PSet} {s : α → 𝔹} :
    (⨆ (a : (check (PSet.mk α A) : bSet 𝔹).type), s a) = (⨆ (a : α), s a : 𝔹) :=
  rfl




@[simp]  lemma check_type' {x : PSet.{u}} :
    (check x : bSet 𝔹).type = x.Type := by
  cases x; simp [check]


@[simp]  lemma check_type'_set {x : PSet} :
    Set (check x : bSet 𝔹).type = Set (x.Type) := by
  cases x; simp [check]


@[simp] abbrev check_cast {x : PSet} (i : (check x : bSet 𝔹).type) : x.Type :=
  cast check_type' i


@[simp] abbrev check_cast_symm {x : PSet} (i : x.Type) : (check x : bSet 𝔹).type :=
  cast check_type'.symm i


@[simp] abbrev check_cast_set {x : PSet} (S : Set (check x : bSet 𝔹).type) :
    Set (x.Type) :=
  cast check_type'_set S


lemma check_func {x : PSet} {i} :
    (check x : bSet 𝔹).func i = check (x.Func (check_cast i)) := by
  cases x; rfl


lemma check_unfold {x : PSet.{u}} :
    (check x : bSet 𝔹) = bSet.mk x.Type (fun i => check (x.Func i)) (fun _ => ⊤) := by
  cases x; rfl


@[simp]  lemma check_bval_top (x : PSet) {i} : (check x : bSet 𝔹).bval i = ⊤ := by
  cases x; rfl


@[simp]  lemma check_bval_mk {α : Type u} {A : α → PSet} {i} :
    (check (PSet.mk α A) : bSet 𝔹).bval i = (⊤ : 𝔹) := rfl


@[simp]  lemma check_empty_eq_empty : check (∅ : PSet) = (∅ : bSet 𝔹) := by
  
  
  
  
  show bSet.mk PEmpty (fun i => check (PEmpty.elim i)) (fun _ => ⊤) =
       bSet.mk PEmpty PEmpty.elim PEmpty.elim
  congr 1 <;> funext i <;> exact i.elim


@[simp]  lemma mem_top_of_bval_top {u : bSet 𝔹} {i : u.type} (H_top : u.bval i = ⊤) :
    mem (u.func i) (u) = ⊤ := by
  apply top_unique; rw [← H_top]; apply mem_mk'


@[simp]  lemma check_mem_top {x : PSet} {i : (check x : bSet 𝔹).type} :
    mem ((check x : bSet 𝔹).func i) (check x) = ⊤ :=
  mem_top_of_bval_top (check_bval_top x)


@[simp]  lemma mem_check_of_mem {x : PSet} {i : x.Type} {Γ : 𝔹} :
    Γ ≤ mem (check (x.Func i)) (check x) := by
  rw [mem_unfold]
  apply bv_use (check_cast_symm i)
  simp only [true_and, le_inf_iff, le_top, check_cast_symm, check_bval_top]
  convert bv_refl
  cases x; rfl


lemma check_bv_eq_top_of_equiv {x y : PSet} (h : PSet.Equiv x y) :
    bv_eq ((check x : bSet 𝔹)) (check y) = (⊤ : 𝔹) := by
  induction x generalizing y with
  | mk α A ih =>
  cases y with
  | mk β B =>
  rw [check_unfold, check_unfold, bv_eq]
  apply top_unique
  apply le_inf
  · apply le_iInf; intro a
    rw [← deduction, top_inf_eq]
    obtain ⟨b, hb⟩ := h.1 a
    exact le_iSup_of_le b (le_inf le_top (le_of_eq (ih a hb).symm))
  · apply le_iInf; intro b
    rw [← deduction, top_inf_eq]
    obtain ⟨a, ha⟩ := h.2 b
    exact le_iSup_of_le a (le_inf le_top (le_of_eq (ih a ha).symm))


lemma check_bv_eq {x y : PSet} {Γ : 𝔹} (H : PSet.Equiv x y) :
    (Γ : 𝔹) ≤ bv_eq (check x) (check y) := by
  exact le_trans le_top (by rw [top_le_iff]; exact check_bv_eq_top_of_equiv H)


lemma check_eq {x y : PSet} {Γ : 𝔹} (H : PSet.Equiv x y) :
    (Γ : 𝔹) ≤ bv_eq (check x) (check y) :=
  check_bv_eq H


lemma check_bv_eq_bot_of_not_equiv {x y : PSet} (H : ¬ PSet.Equiv x y) :
    bv_eq ((check x : bSet 𝔹)) (check y) = (⊥ : 𝔹) := by
  induction x generalizing y with
  | mk α A ih =>
  cases y with
  | mk β B =>
  rw [check_unfold, check_unfold, bv_eq]
  apply bot_unique
  rcases PSet.not_equiv H with ⟨a, ha⟩ | ⟨b, hb⟩
  · 
    apply inf_le_left.trans; apply iInf_le_of_le a
    simp only [imp, compl_top, bot_sup_eq]
    apply iSup_le; intro b; simp only [top_inf_eq]
    exact le_of_eq (@ih a (B b) (ha b))
  · 
    apply inf_le_right.trans; apply iInf_le_of_le b
    simp only [imp, compl_top, bot_sup_eq]
    apply iSup_le; intro a; simp only [top_inf_eq]
    exact le_of_eq (@ih a (B b) (hb a))


lemma check_bv_eq_dichotomy (x y : PSet) :
    bv_eq ((check x : bSet 𝔹)) (check y) = (⊤ : 𝔹) ∨ bv_eq ((check x : bSet 𝔹)) (check y) = (⊥ : 𝔹) := by
  classical
  by_cases h : PSet.Equiv x y
  · left; exact check_bv_eq_top_of_equiv h
  · right; exact check_bv_eq_bot_of_not_equiv h


lemma check_bv_eq_iff {x y : PSet} :
    PSet.Equiv x y ↔ bv_eq ((check x : bSet 𝔹)) (check y) = (⊤ : 𝔹) := by
  constructor
  · exact check_bv_eq_top_of_equiv
  · intro h
    classical
    by_contra hne
    have hbot : bv_eq ((check x : bSet 𝔹)) (check y) = (⊥ : 𝔹) := check_bv_eq_bot_of_not_equiv hne
    rw [hbot] at h; exact absurd h (by simp)


lemma not_check_bv_eq_iff {x y : PSet} :
    ¬ PSet.Equiv x y ↔ bv_eq ((check x : bSet 𝔹)) (check y) = (⊥ : 𝔹) :=
  ⟨check_bv_eq_bot_of_not_equiv,
   fun (H : bv_eq ((check x : bSet 𝔹)) (check y) = (⊥ : 𝔹)) hE =>
     by have := check_bv_eq_top_of_equiv (𝔹 := 𝔹) hE; rw [this] at H; simp at H⟩


lemma check_not_eq {x y : PSet.{u}} (H : ¬ PSet.Equiv x y) {Γ : 𝔹} :
    Γ ≤ (bv_eq ((check x : bSet 𝔹)) (check y))ᶜ := by
  have : bv_eq ((check x : bSet 𝔹)) (check y) = (⊥ : 𝔹) := check_bv_eq_bot_of_not_equiv H
  rw [this]; simp


lemma check_bv_eq_nonzero_iff_eq_top {x y : PSet} :
    (⊥ : 𝔹) < bv_eq (check x) (check y) ↔ bv_eq ((check x : bSet 𝔹)) (check y) = (⊤ : 𝔹) :=
  ⟨fun H => by
    rcases @check_bv_eq_dichotomy 𝔹 _ x y with h | h
    · exact h
    · rw [h] at H; exact absurd H (lt_irrefl _),
   fun H => by rw [H]; exact nontrivial_bot_lt_top⟩


lemma check_eq_reflect {x y : PSet} {Γ : 𝔹} (H_lt : ⊥ < Γ)
    (H_mem : Γ ≤ bv_eq (check x) (check y)) : PSet.Equiv x y :=
  check_bv_eq_iff.mpr (check_bv_eq_nonzero_iff_eq_top.mp (lt_of_lt_of_le H_lt H_mem))


@[simp]  lemma check_insert (a b : PSet) :
    check (PSet.insert a b) = (bSet.insert1 (check a) (check b) : bSet 𝔹) := by
  cases a with | mk α A => cases b with | mk β B =>
  
  
  
  
  
  
  
  
  simp only [PSet.insert, bSet.insert1, bSet.insert, check, PSet.mk_type, PSet.mk_func]
  congr 1
  · funext o; cases o <;> rfl
  · funext o; cases o <;> rfl


lemma mem_check_witness {y x : PSet.{u}} {Γ : 𝔹} (h_nonzero : ⊥ < Γ)
    (H : Γ ≤ mem (check y) (check x)) : ∃ i : x.Type, Γ ≤ bv_eq (check y) (check (x.Func i)) := by
  rw [mem_unfold] at H
  simp only [check_bval_top, top_inf_eq, check_func] at H
  
  obtain ⟨i, hi⟩ := supr_eq_Gamma_max h_nonzero H (h_bounded := fun a H_neg => by
    rcases @check_bv_eq_dichotomy 𝔹 _ y (x.Func (check_cast a)) with h | h
    · exact absurd (h ▸ le_top) H_neg
    · exact h)
  exact ⟨check_cast i, hi⟩


lemma check_mem_iff {x y : PSet} :
    x ∈ y ↔ mem ((check x : bSet 𝔹)) (check y) = (⊤ : 𝔹) := by
  constructor
  · intro H
    cases y
    rename_i β B
    rw [← top_le_iff]
    simp only [PSet.mem_iff] at H
    obtain ⟨b, hb⟩ := H
    apply bv_use b
    exact le_inf (by simp) (check_bv_eq hb)
  · intro H
    cases y
    rename_i β B
    rw [← top_le_iff] at H
    obtain ⟨i, hi⟩ := mem_check_witness (by simp) H
    have hi' : bv_eq ((check x : bSet 𝔹)) (check (B i)) = ⊤ := by rwa [top_le_iff] at hi
    exact ⟨i, check_bv_eq_iff.mpr hi'⟩


lemma not_check_mem_iff {x y : PSet} :
    x ∉ y ↔ mem ((check x : bSet 𝔹)) (check y) = (⊥ : 𝔹) := by
  constructor
  · intro H
    
    have H' : ∀ b : y.Type, ¬ PSet.Equiv x (y.Func b) := fun b hE => H ⟨b, hE⟩
    rw [← le_bot_iff, mem_unfold, iSup_le_iff]
    intro i
    simp only [check_bval_top, check_func, top_inf_eq]
    exact le_of_eq (check_bv_eq_bot_of_not_equiv (H' (check_cast i)))
  · intro H h_mem
    have htop := @check_mem_iff 𝔹 _ x y |>.mp h_mem
    rw [H] at htop
    exact absurd htop (by simp)


lemma check_not_mem {x y : PSet} : x ∉ y → ∀ {Γ : 𝔹}, Γ ≤ mem (check x) (check y) → Γ ≤ ⊥ := by
  intro H
  have H' : mem ((check x : bSet 𝔹)) (check y) = ⊥ := not_check_mem_iff.mp H
  intros Γ HΓ
  rwa [← H']


lemma check_mem_dichotomy (x y : PSet) :
    mem ((check x : bSet 𝔹)) (check y) = (⊤ : 𝔹) ∨ mem ((check x : bSet 𝔹)) (check y) = (⊥ : 𝔹) := by
  classical
  by_cases h : x ∈ y
  · left; exact check_mem_iff.mp h
  · right; exact not_check_mem_iff.mp h


lemma check_mem_nonzero_iff_eq_top {x y : PSet} :
    (⊥ : 𝔹) < mem ((check x : bSet 𝔹)) (check y) ↔ mem ((check x : bSet 𝔹)) (check y) = (⊤ : 𝔹) := by
  constructor
  · intro H
    rcases @check_mem_dichotomy 𝔹 _ x y with h | h
    · exact h
    · rw [h] at H; exact absurd H (lt_irrefl _)
  · intro H; simp [H]


lemma check_mem_reflect {x y : PSet} {Γ : 𝔹} (H_lt : ⊥ < Γ)
    (H_mem : Γ ≤ mem ((check x : bSet 𝔹)) (check y)) : x ∈ y :=
  check_mem_iff.mpr (check_mem_nonzero_iff_eq_top.mp (lt_of_lt_of_le H_lt H_mem))


@[simp]  lemma check_mem {x y : PSet} {Γ : 𝔹} (h_mem : x ∈ y) :
    (Γ : 𝔹) ≤ mem (check x) (check y) := by
  rw [mem_unfold]
  cases y
  rename_i β B
  simp only [PSet.mem_iff] at h_mem
  obtain ⟨w, hw⟩ := h_mem
  apply bv_use w
  apply le_inf
  · simp
  · exact check_bv_eq hw


@[simp]  lemma check_subset_of_subset {x y : PSet} (h_subset : x ⊆ y) :
    (⊤ : 𝔹) ≤ bSet.subset (check x) (check y) := by
  rw [subset_unfold]
  apply le_iInf; intro j
  simp only [check_bval_top, top_imp, check_func]
  
  obtain ⟨b, hb⟩ := h_subset (check_cast j)
  exact check_mem ⟨b, hb⟩


lemma check_subset {x y : PSet} {Γ : 𝔹} (h_subset : x ⊆ y) :
    Γ ≤ bSet.subset (check x) (check y) :=
  le_trans le_top (check_subset_of_subset h_subset)


lemma check_not_subset {x y : PSet} (H : ¬ x ⊆ y) {Γ} :
    (Γ : 𝔹) ≤ (bSet.subset (check x) (check y))ᶜ := by
  
  
  have H' : ∃ a : x.Type, x.Func a ∉ y := by
    by_contra h
    push_neg at h
    exact H (fun a => h a)
  obtain ⟨a, h_notmem⟩ := H'
  
  have h_bot : mem ((check (x.Func a) : bSet 𝔹)) (check y) = ⊥ :=
    not_check_mem_iff.mp h_notmem
  
  have h_sub_bot : bSet.subset (check x) (check y) = (⊥ : 𝔹) := by
    rw [← le_bot_iff, subset_unfold]
    apply le_trans (iInf_le _ (check_cast_symm a))
    simp only [check_bval_top, top_imp, check_func, check_cast, check_cast_symm,
               cast_cast, cast_eq]
    rw [h_bot]
  rw [h_sub_bot, compl_bot]
  exact le_top


@[simp]  lemma check_exists_mem {y : PSet} (H_exists_mem : ∃ z, z ∈ y) {Γ : 𝔹} :
    Γ ≤ exists_mem (check y) := by
  obtain ⟨z, hz⟩ := H_exists_mem
  apply bv_use (check z)
  simp [check_mem hz]


lemma instantiate_existential_over_check_aux {ϕ : bSet 𝔹 → 𝔹} (H_congr : B_ext ϕ)
    (x : PSet) {Γ} (H_nonzero : ⊥ < Γ) (H_ex : Γ ≤ ⨆ y, (mem (y) (check x) ⊓ ϕ y)) :
    ∃ i : x.Type, ⊥ < (ϕ (check (x.Func i)) ⊓ Γ) := by
  
  
  
  
  have h_cong : ∀ a b : bSet 𝔹, bv_eq (a) (b) ⊓ ϕ a ≤ ϕ b := H_congr
  rw [← @bounded_exists _ _ (check x) ϕ h_cong] at H_ex
  simp only [check_bval_top, top_inf_eq, check_func] at H_ex
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr H_nonzero H_ex
  exact ⟨check_cast i, by rwa [inf_comm]⟩


noncomputable def instantiate_existential_over_check
    {ϕ : bSet 𝔹 → 𝔹} (H_congr : B_ext ϕ) (x : PSet) {Γ}
    (H_nonzero : ⊥ < Γ) (H_ex : Γ ≤ ⨆ y, (mem (y) (check x) ⊓ ϕ y)) : x.Type :=
  Classical.choose (instantiate_existential_over_check_aux H_congr x H_nonzero H_ex)


lemma instantiate_existential_over_check_spec {ϕ : bSet 𝔹 → 𝔹} (H_congr : B_ext ϕ)
    (x : PSet) {Γ} (H_nonzero : ⊥ < Γ) (H_ex : Γ ≤ ⨆ y, (mem (y) (check x) ⊓ ϕ y)) :
    ⊥ < (ϕ (check (x.Func (instantiate_existential_over_check H_congr x H_nonzero H_ex))) ⊓ Γ) :=
  Classical.choose_spec (instantiate_existential_over_check_aux H_congr x H_nonzero H_ex)


lemma instantiate_existential_over_check_spec₂ (ϕ : bSet 𝔹 → 𝔹) (H_congr : B_ext ϕ)
    (x : PSet) {Γ} (H_nonzero : ⊥ < Γ) (H_ex : Γ ≤ ⨆ y, (mem (y) (check x) ⊓ ϕ y)) :
    ⊥ < ϕ (check (x.Func (instantiate_existential_over_check H_congr x H_nonzero H_ex))) :=
  bot_lt_resolve_right H_nonzero (instantiate_existential_over_check_spec H_congr x H_nonzero H_ex)



lemma eq_check_of_mem_check {Γ : 𝔹} (h_nonzero : ⊥ < Γ) {x : PSet.{u}} {y : bSet 𝔹}
    (H_mem : Γ ≤ mem (y) (check x)) :
    ∃ (i : x.Type) (Γ' : 𝔹) (_ : ⊥ < Γ') (_ : Γ' ≤ Γ), Γ' ≤ bv_eq (y) (check (x.Func i)) := by
  let ϕ : bSet 𝔹 → 𝔹 := fun z => bv_eq (y) (z)
  have H_congr : B_ext ϕ := B_ext_bv_eq_right (x := y)
  have H_ex : Γ ≤ ⨆ z, mem (z) (check x) ⊓ ϕ z := by
    apply bv_use y; exact le_inf H_mem bv_refl
  let i : x.Type := instantiate_existential_over_check H_congr x h_nonzero H_ex
  exact ⟨i, ϕ (check (x.Func i)) ⊓ Γ,
         instantiate_existential_over_check_spec H_congr x h_nonzero H_ex,
         inf_le_right,
         inf_le_left⟩


lemma eq_check_of_mem_check₂ {Γ : 𝔹} (h_nonzero : ⊥ < Γ) (x : PSet.{u}) (y : bSet 𝔹)
    (H_mem : Γ ≤ mem (y) (check x)) : ∃ i : x.Type, ⊥ < bv_eq (y) (check (x.Func i)) := by
  obtain ⟨i, Γ', HΓ'₁, HΓ'₂, HΓ'₃⟩ := eq_check_of_mem_check h_nonzero H_mem
  exact ⟨i, lt_of_lt_of_le HΓ'₁ HΓ'₃⟩

end check_names




noncomputable def collect.func
    (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, bv_eq (x) (y) ⊓ ϕ z x ≤ ϕ z y)
    (u : bSet 𝔹) : u.type → bSet 𝔹 :=
  Classical.choose (Classical.axiomOfChoice
    (AE_convert u.func u.bval ϕ (by intro z; intro xv yv; exact h_congr_right xv yv z)))


noncomputable def collect
    (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, bv_eq (x) (y) ⊓ ϕ z x ≤ ϕ z y)
    (h_congr_left : ∀ x y z, bv_eq (x) (y) ⊓ ϕ x z ≤ ϕ y z)
    (u : bSet 𝔹) : bSet 𝔹 :=
  ⟨u.type, collect.func ϕ h_congr_right u, u.bval⟩

lemma collect.func_spec
    (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, bv_eq (x) (y) ⊓ ϕ z x ≤ ϕ z y)
    (h_congr_left : ∀ x y z, bv_eq (x) (y) ⊓ ϕ x z ≤ ϕ y z)
    (u : bSet 𝔹) (Γ : 𝔹)
    (H : Γ ≤ ⨅ (j : u.type), imp (u.bval j) (⨆ (z : bSet 𝔹), ϕ (u.func j) z)) :
    Γ ≤ ⨅ (x : u.type), imp (u.bval x) (ϕ (u.func x) (collect.func ϕ h_congr_right u x)) := by
  apply le_iInf; intro i
  rw [← deduction]
  have hspec := Classical.choose_spec (Classical.axiomOfChoice
    (AE_convert u.func u.bval ϕ (by intro z; intro xv yv; exact h_congr_right xv yv z)))
  specialize hspec i
  have hΓ_imp : Γ ≤ imp (u.bval i) (ϕ (u.func i) _) := le_trans H hspec
  rwa [← deduction] at hΓ_imp


lemma collect_spec₁
    (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, bv_eq (x) (y) ⊓ ϕ z x ≤ ϕ z y)
    (h_congr_left : ∀ x y z, bv_eq (x) (y) ⊓ ϕ x z ≤ ϕ y z)
    (u : bSet 𝔹) {Γ : 𝔹}
    (H_AE : Γ ≤ ⨅ i : u.type, imp (u.bval i) (⨆ w, ϕ (u.func i) w)) :
    Γ ≤ ⨅ (z : bSet 𝔹), imp (mem (z) (u)) (⨆ w, mem (w) (collect ϕ h_congr_right h_congr_left u) ⊓ ϕ z w) := by
  apply le_iInf; intro z
  rw [← deduction]
  
  rw [mem_unfold, inf_iSup_eq]
  apply iSup_le; intro i
  
  apply le_iSup_of_le (collect.func ϕ h_congr_right u i)
  apply le_inf
  · 
    
    
    apply @mem_mk'' 𝔹 _ (collect ϕ h_congr_right h_congr_left u) i
    exact inf_le_right.trans inf_le_left
  · 
    
    
    
    have hϕi := poset_yoneda_inv (Γ ⊓ u.bval i) bv_imp_elim
      (le_inf (inf_le_left.trans (collect.func_spec ϕ h_congr_right h_congr_left u Γ H_AE |>.trans
        (iInf_le _ i))) inf_le_right)
    
    have hΓbval : Γ ⊓ (u.bval i ⊓ bv_eq (z) (u.func i)) ≤ Γ ⊓ u.bval i :=
      inf_le_inf_left _ inf_le_left
    have hbval : Γ ⊓ (u.bval i ⊓ bv_eq (z) (u.func i)) ≤ ϕ (u.func i) (collect.func ϕ h_congr_right u i) :=
      hΓbval.trans hϕi
    
    have heq_sym : Γ ⊓ (u.bval i ⊓ bv_eq (z) (u.func i)) ≤ bv_eq (u.func i) (z) := by
      calc Γ ⊓ (u.bval i ⊓ bv_eq (z) (u.func i)) ≤ bv_eq (z) (u.func i) := inf_le_right.trans inf_le_right
        _ ≤ bv_eq (u.func i) (z) := le_of_eq bv_eq_symm
    exact le_trans (le_inf heq_sym hbval) (h_congr_left (u.func i) z _)


lemma collect_spec₂
    (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, bv_eq (x) (y) ⊓ ϕ z x ≤ ϕ z y)
    (h_congr_left : ∀ x y z, bv_eq (x) (y) ⊓ ϕ x z ≤ ϕ y z)
    (u : bSet 𝔹) {Γ : 𝔹}
    (H_AE : Γ ≤ ⨅ i : u.type, imp (u.bval i) (⨆ w, ϕ (u.func i) w)) :
    Γ ≤ ⨅ (w : bSet 𝔹), imp (mem (w) (collect ϕ h_congr_right h_congr_left u)) (⨆ z, mem (z) (u) ⊓ ϕ z w) := by
  apply le_iInf; intro w
  rw [← deduction]
  
  
  
  rw [mem_unfold (v := collect ϕ h_congr_right h_congr_left u), inf_iSup_eq]
  apply iSup_le; intro i
  
  apply le_iSup_of_le (u.func i)
  apply le_inf
  · 
    apply @mem_mk'' 𝔹 _ u i
    exact inf_le_right.trans inf_le_left
  · 
    
    have hϕi := poset_yoneda_inv (Γ ⊓ u.bval i) bv_imp_elim
      (le_inf (inf_le_left.trans (collect.func_spec ϕ h_congr_right h_congr_left u Γ H_AE |>.trans
        (iInf_le _ i))) inf_le_right)
    
    
    
    have hbval : Γ ⊓ (u.bval i ⊓ bv_eq (w) (collect.func ϕ h_congr_right u i)) ≤
        ϕ (u.func i) (collect.func ϕ h_congr_right u i) :=
      (inf_le_inf_left _ inf_le_left).trans hϕi
    have heq_sym : Γ ⊓ (u.bval i ⊓ bv_eq (w) (collect.func ϕ h_congr_right u i)) ≤
        bv_eq (collect.func ϕ h_congr_right u i) (w) :=
      (inf_le_right.trans inf_le_right).trans (le_of_eq bv_eq_symm)
    exact le_trans (le_inf heq_sym hbval) (h_congr_right _ _ _)



theorem bSet_axiom_of_collection (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, bv_eq (x) (y) ⊓ ϕ z x ≤ ϕ z y)
    (h_congr_left : ∀ x y z, bv_eq (x) (y) ⊓ ϕ x z ≤ ϕ y z) :
    ⊤ ≤ ⨅ u, imp ((⨅ x, imp (mem (x) (u)) (⨆ y, ϕ x y))) (⨆ v, (⨅ w, imp (mem (w) (u)) (⨆ w', mem (w') (v) ⊓ ϕ w w')) ⊓
      ⨅ w', imp (mem (w') (v)) (⨆ w, mem (w) (u) ⊓ ϕ w w')) := by
  apply le_iInf; intro u
  rw [← deduction, top_inf_eq]
  
  apply le_iSup_of_le (collect ϕ h_congr_right h_congr_left u)
  
  have H_AE : (⨅ x, imp (mem (x) (u)) (⨆ y, ϕ x y)) ≤
      ⨅ (i : u.type), imp (u.bval i) (⨆ (w : bSet 𝔹), ϕ (u.func i) w) := by
    apply le_iInf; intro i
    rw [← deduction]
    calc (⨅ x, imp (mem (x) (u)) (⨆ y, ϕ x y)) ⊓ u.bval i
        ≤ (imp (mem (u.func i) (u)) (⨆ y, ϕ (u.func i) y)) ⊓ u.bval i :=
          inf_le_inf_right _ (iInf_le _ (u.func i))
      _ ≤ (imp (mem (u.func i) (u)) (⨆ y, ϕ (u.func i) y)) ⊓ (mem (u.func i) (u)) :=
          inf_le_inf_left _ (mem_mk'' le_rfl)
      _ ≤ ⨆ w, ϕ (u.func i) w := bv_imp_elim
  apply le_inf
  · exact collect_spec₁ ϕ h_congr_right h_congr_left u H_AE
  · exact collect_spec₂ ϕ h_congr_right h_congr_left u H_AE



def bv_union (u : bSet 𝔹) : bSet 𝔹 :=
  ⟨Σ (i : u.type), (u.func i).type,
   fun x => (u.func x.1).func x.2,
   fun x => ⨆ (y : u.type), u.bval y ⊓ mem ((u.func x.1).func x.2) (u.func y)⟩


lemma bv_union_spec (u : bSet 𝔹) : ⊤ ≤ ⨅ (x : bSet 𝔹),
    (imp (mem (x) (bv_union u)) (⨆ (y : u.type), u.bval y ⊓ mem (x) (u.func y))) ⊓
    (imp ((⨆ (y : u.type), u.bval y ⊓ mem (x) (u.func y))) (mem (x) (bv_union u))) := by
  apply le_iInf; intro x
  apply le_inf
  · 
    rw [← deduction, top_inf_eq, mem_unfold (v := bv_union u)]
    
    
    apply iSup_le; intro ⟨a, i⟩
    
    
    
    change (⨆ y, u.bval y ⊓ mem ((u.func a).func i) (u.func y)) ⊓ bv_eq (x) ((u.func a).func i) ≤ _
    rw [iSup_inf_eq]
    apply iSup_le; intro y
    apply le_iSup_of_le y
    
    apply le_inf (inf_le_left.trans inf_le_left)
    
    exact poset_yoneda_inv _ subst_congr_mem_left
      (le_inf (by rw [← bv_eq_symm]; exact inf_le_right) (inf_le_left.trans inf_le_right))
  · 
    rw [← deduction, top_inf_eq, mem_unfold (v := bv_union u)]
    apply iSup_le; intro y
    rw [mem_unfold, inf_iSup_eq]
    apply iSup_le; intro j
    apply le_iSup_of_le ⟨y, j⟩
    
    change _ ≤ (⨆ z, u.bval z ⊓ mem ((u.func y).func j) (u.func z)) ⊓ bv_eq (x) ((u.func y).func j)
    apply le_inf
    · apply le_iSup_of_le y
      apply le_inf inf_le_left
      exact le_trans (inf_le_right.trans inf_le_left) (mem_mk'' le_rfl)
    · exact inf_le_right.trans inf_le_right


lemma bv_union_spec' (u : bSet 𝔹) {Γ : 𝔹} : Γ ≤ ⨅ (x : bSet 𝔹),
    (imp (mem (x) (bv_union u)) (⨆ y, mem (y) (u) ⊓ mem (x) (y))) ⊓
    (imp ((⨆ y, mem (y) (u) ⊓ mem (x) (y))) (mem (x) (bv_union u))) := by
  apply le_iInf; intro x
  have hspec := bv_union_spec u |>.trans (iInf_le _ x)
  
  have h_fwd_raw : mem (x) (bv_union u) ≤ ⨆ i, u.bval i ⊓ mem (x) (u.func i) :=
    le_trans (le_inf (le_top.trans (hspec.trans inf_le_left)) le_rfl) bv_imp_elim
  have h_bwd_raw : (⨆ i, u.bval i ⊓ mem (x) (u.func i)) ≤ mem (x) (bv_union u) :=
    le_trans (le_inf (le_top.trans (hspec.trans inf_le_right)) le_rfl) bv_imp_elim
  rw [@bounded_exists _ _ u (fun z => mem (x) (z)) (h_congr := fun a b => subst_congr_mem_right)] at h_fwd_raw h_bwd_raw
  apply le_inf
  · exact le_top.trans (le_of_eq (imp_top_iff_le.mpr h_fwd_raw).symm)
  · exact le_top.trans (le_of_eq (imp_top_iff_le.mpr h_bwd_raw).symm)

lemma bv_union_spec_split (u : bSet 𝔹) {Γ : 𝔹} (x : bSet 𝔹) :
    (Γ ≤ mem (x) (bv_union u)) ↔ (Γ ≤ ⨆ y, mem (y) (u) ⊓ mem (x) (y)) := by
  have hspec := bv_union_spec' u (Γ := Γ) |>.trans (iInf_le _ x)
  constructor
  · intro H
    exact poset_yoneda_inv Γ bv_imp_elim (le_inf (hspec.trans inf_le_left) H)
  · intro H
    exact poset_yoneda_inv Γ bv_imp_elim (le_inf (hspec.trans inf_le_right) H)

lemma mem_bv_union_iff {u : bSet 𝔹} {Γ : 𝔹} {x : bSet 𝔹} :
    (Γ ≤ mem (x) (bv_union u)) ↔ (Γ ≤ ⨆ y, mem (y) (u) ⊓ mem (x) (y)) :=
  bv_union_spec_split u x



lemma bv_union_spec'' (u : bSet 𝔹) : ⊤ ≤ ⨅ (x : bSet 𝔹), imp ((mem (x) (u))) ((bSet.subset (x) (bv_union u))) := by
  apply le_iInf; intro x
  rw [← deduction, top_inf_eq, subset_unfold']
  apply le_iInf; intro v
  rw [← deduction]
  
  rw [bv_union_spec_split]
  
  exact le_iSup_of_le x (le_inf inf_le_left inf_le_right)

lemma bv_union_congr {x y : bSet 𝔹} {Γ : 𝔹} (H_eq : Γ ≤ bv_eq (x) (y)) :
    Γ ≤ bv_eq (bv_union x) (bv_union y) := by
  
  have aux : ∀ (a b : bSet 𝔹) (H : Γ ≤ bv_eq (a) (b)) (z w : bSet 𝔹),
      Γ ⊓ (mem (w) (a) ⊓ mem (z) (w)) ≤ mem (w) (b) ⊓ mem (z) (w) := fun a b H z w =>
    le_inf
      (le_trans (le_inf (inf_le_left.trans H) (inf_le_right.trans inf_le_left)) subst_congr_mem_right)
      (inf_le_right.trans inf_le_right)
  apply mem_ext
  · apply le_iInf; intro z
    rw [← deduction]
    
    have hx : mem (z) (bv_union x) = ⨆ w, mem (w) (x) ⊓ mem (z) (w) :=
      le_antisymm ((bv_union_spec_split x z (Γ := mem (z) (bv_union x))).mp le_rfl)
                  ((bv_union_spec_split x z (Γ := ⨆ w, mem (w) (x) ⊓ mem (z) (w))).mpr le_rfl)
    have hy : mem (z) (bv_union y) = ⨆ w, mem (w) (y) ⊓ mem (z) (w) :=
      le_antisymm ((bv_union_spec_split y z (Γ := mem (z) (bv_union y))).mp le_rfl)
                  ((bv_union_spec_split y z (Γ := ⨆ w, mem (w) (y) ⊓ mem (z) (w))).mpr le_rfl)
    rw [hx, hy, inf_iSup_eq]
    exact iSup_le fun w => le_iSup_of_le w (aux x y H_eq z w)
  · apply le_iInf; intro z
    rw [← deduction]
    have hx : mem (z) (bv_union x) = ⨆ w, mem (w) (x) ⊓ mem (z) (w) :=
      le_antisymm ((bv_union_spec_split x z (Γ := mem (z) (bv_union x))).mp le_rfl)
                  ((bv_union_spec_split x z (Γ := ⨆ w, mem (w) (x) ⊓ mem (z) (w))).mpr le_rfl)
    have hy : mem (z) (bv_union y) = ⨆ w, mem (w) (y) ⊓ mem (z) (w) :=
      le_antisymm ((bv_union_spec_split y z (Γ := mem (z) (bv_union y))).mp le_rfl)
                  ((bv_union_spec_split y z (Γ := ⨆ w, mem (w) (y) ⊓ mem (z) (w))).mpr le_rfl)
    rw [hy, hx, inf_iSup_eq]
    exact iSup_le fun w => le_iSup_of_le w
      (aux y x (H_eq.trans (le_of_eq bv_eq_symm)) z w)

@[simp]  lemma B_congr_bv_union : B_congr (bv_union : bSet 𝔹 → bSet 𝔹) :=
  fun H => bv_union_congr H


theorem bSet_axiom_of_union : (⨅ (u : bSet 𝔹), (⨆ v, ⨅ x,
    (biimp (mem (x) (v)) ((⨆ (y : u.type), u.bval y ⊓ mem (x) (u.func y)))))) = ⊤ := by
  apply top_unique
  apply le_iInf; intro u
  apply le_iSup_of_le (bv_union u)
  apply le_iInf; intro x
  exact le_trans le_top (bv_union_spec u) |>.trans (iInf_le _ x)


@[simp]  def set_of_indicator {u : bSet 𝔹} (f : u.type → 𝔹) : bSet 𝔹 :=
  ⟨u.type, u.func, f⟩

@[simp]  lemma set_of_indicator_type {u : bSet 𝔹} {f : u.type → 𝔹} :
    (set_of_indicator f).type = u.type := rfl

@[simp]  lemma set_of_indicator_func {u : bSet 𝔹} {f : u.type → 𝔹}
    {i : (set_of_indicator f).type} :
    (set_of_indicator f).func i = u.func i := rfl

@[simp]  lemma set_of_indicator_bval {u : bSet 𝔹} {f : u.type → 𝔹}
    {i : (set_of_indicator f).type} :
    (set_of_indicator f).bval i = f i := rfl


def bv_powerset (u : bSet 𝔹) : bSet 𝔹 :=
  ⟨u.type → 𝔹,
   fun (f : u.type → 𝔹) => (⟨u.type, u.func, f⟩ : bSet 𝔹),
   fun (f : u.type → 𝔹) => bSet.subset ((⟨u.type, u.func, f⟩ : bSet 𝔹)) (u)⟩









private lemma bv_powerset_mem_unfold {u x : bSet 𝔹} :
    mem (x) (bv_powerset u) =
    ⨆ f : u.type → 𝔹, (bSet.subset (set_of_indicator (u := u) f) (u)) ⊓ bv_eq (x) (set_of_indicator (u := u) f) := by
  rw [mem_unfold]
  rfl

lemma bv_powerset_spec {u x : bSet 𝔹} {Γ : 𝔹} : Γ ≤ bSet.subset (x) (u) ↔ Γ ≤ mem (x) ((bv_powerset u)) := by
  rw [bv_powerset_mem_unfold]
  constructor
  · 
    intro H
    
    apply bv_use (fun j => mem (u.func j) (x))
    apply le_inf
    · 
      
      rw [subset_unfold]
      simp only [set_of_indicator_bval, set_of_indicator_func]
      apply le_iInf; intro j; rw [← deduction]
      
      
      have hspec : Γ ≤ imp (mem (u.func j) (x)) (mem (u.func j) (u)) :=
        le_trans H (by rw [subset_unfold']; exact iInf_le _ (u.func j))
      exact le_trans (le_inf (le_trans inf_le_left hspec) inf_le_right) bv_imp_elim
    · 
      apply mem_ext
      · 
        apply le_iInf; intro z; rw [← deduction]
        
        
        rw [mem_unfold (v := set_of_indicator (u := u) (fun j => mem (u.func j) (x)))]
        simp only [set_of_indicator_bval, set_of_indicator_func]
        
        
        have hmem_u : Γ ⊓ mem (z) (x) ≤ mem (z) (u) := by
          have : Γ ≤ imp (mem (z) (x)) (mem (z) (u)) :=
            le_trans H (by rw [subset_unfold']; exact iInf_le _ z)
          exact le_trans (le_inf (le_trans inf_le_left this) inf_le_right) bv_imp_elim
        
        calc Γ ⊓ mem (z) (x)
            ≤ (Γ ⊓ mem (z) (x)) ⊓ (mem (z) (u)) := le_inf le_rfl hmem_u
          _ = (Γ ⊓ mem (z) (x)) ⊓ ⨆ j, u.bval j ⊓ bv_eq (z) (u.func j) := by rw [← mem_unfold]
          _ = ⨆ j, (Γ ⊓ mem (z) (x)) ⊓ (u.bval j ⊓ bv_eq (z) (u.func j)) := by
              rw [inf_iSup_eq]
          _ ≤ ⨆ j, (mem (u.func j) (x)) ⊓ bv_eq (z) (u.func j) := by
              apply iSup_le; intro j; apply le_iSup_of_le j
              apply le_inf
              · 
                have : (Γ ⊓ mem (z) (x)) ⊓ (u.bval j ⊓ bv_eq (z) (u.func j)) ≤
                       mem (z) (x) ⊓ bv_eq (z) (u.func j) :=
                  le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
                exact le_trans this (by rw [inf_comm]; exact subst_congr_mem_left)
              · exact inf_le_right.trans inf_le_right
      · 
        
        apply le_iInf; intro z; rw [← deduction]
        
        
        rw [mem_unfold (v := set_of_indicator (u := u) (fun j => mem (u.func j) (x)))]
        simp only [set_of_indicator_bval, set_of_indicator_func]
        
        rw [inf_iSup_eq]
        apply iSup_le; intro j
        
        calc Γ ⊓ (mem (u.func j) (x) ⊓ bv_eq (z) (u.func j))
            ≤ mem (u.func j) (x) ⊓ bv_eq (z) (u.func j) := inf_le_right
          _ ≤ bv_eq (u.func j) (z) ⊓ mem (u.func j) (x) :=
              le_inf (inf_le_right.trans (le_of_eq bv_eq_symm)) inf_le_left
          _ ≤ mem (z) (x) := subst_congr_mem_left
  · 
    intro H
    apply le_trans H
    apply iSup_le; intro f
    
    exact le_trans (le_inf inf_le_left inf_le_right) subst_congr_subset_left

lemma mem_powerset_iff {u x : bSet 𝔹} {Γ : 𝔹} : Γ ≤ mem (x) ((bv_powerset u)) ↔ Γ ≤ bSet.subset (x) (u) :=
  bv_powerset_spec.symm




private lemma bSet_axiom_of_powerset_slice (u : bSet 𝔹) :
    (⊤ : 𝔹) ≤ ⨆ (v : bSet 𝔹), ⨅ (x : bSet 𝔹), biimp (mem (x) (v)) (bSet.subset (x) (u)) := by
  apply le_iSup_of_le (bv_powerset u)
  apply le_iInf; intro x
  simp only [biimp]
  apply le_inf
  · 
    rw [← deduction, top_inf_eq]
    exact bv_powerset_spec.mpr le_rfl
  · 
    rw [← deduction, top_inf_eq]
    exact bv_powerset_spec.mp le_rfl

theorem bSet_axiom_of_powerset :
    (⨅ (u : bSet 𝔹), ⨆ (v : bSet 𝔹), ⨅ (x : bSet 𝔹),
      (biimp ((mem (x) (v))) ((bSet.subset (x) (u))))) = ⊤ :=
  
  top_unique (le_iInf bSet_axiom_of_powerset_slice)


lemma bv_powerset_congr {Γ : 𝔹} {x y : bSet 𝔹} (H : Γ ≤ bv_eq (x) (y)) :
    Γ ≤ bv_eq (bv_powerset x) (bv_powerset y) := by
  apply mem_ext
  · 
    apply le_iInf; intro z; rw [← deduction]
    
    
    have hz_sub_x : Γ ⊓ mem (z) (bv_powerset x) ≤ bSet.subset (z) (x) :=
      le_trans inf_le_right (bv_powerset_spec.mpr le_rfl)
    
    have hz_sub_y : Γ ⊓ mem (z) (bv_powerset x) ≤ bSet.subset (z) (y) :=
      le_trans (le_inf hz_sub_x (le_trans inf_le_left H)) subst_congr_subset_right
    
    exact bv_powerset_spec.mp hz_sub_y
  · 
    apply le_iInf; intro z; rw [← deduction]
    have hz_sub_y : Γ ⊓ mem (z) (bv_powerset y) ≤ bSet.subset (z) (y) :=
      le_trans inf_le_right (bv_powerset_spec.mpr le_rfl)
    have Hy : Γ ≤ bv_eq (y) (x) := le_trans H (le_of_eq bv_eq_symm)
    have hz_sub_x : Γ ⊓ mem (z) (bv_powerset y) ≤ bSet.subset (z) (x) :=
      le_trans (le_inf hz_sub_y (le_trans inf_le_left Hy)) subst_congr_subset_right
    exact bv_powerset_spec.mp hz_sub_x


@[simp]  lemma set_of_indicator_mem.mk {x : bSet 𝔹} {i : x.type} {χ : x.type → 𝔹} {Γ : 𝔹}
    (H_Γ : Γ ≤ χ i) : Γ ≤ mem (x.func i) (set_of_indicator χ) := by
  rw [mem_unfold]
  apply bv_use i
  exact le_inf H_Γ bv_refl


@[simp]  lemma set_of_indicator_subset {x : bSet 𝔹} {χ : x.type → 𝔹} {Γ : 𝔹}
    (H_χ : ∀ i, χ i ≤ x.bval i) : Γ ≤ bSet.subset (set_of_indicator χ) (x) := by
  rw [subset_unfold']
  apply le_iInf; intro z
  rw [← deduction]
  
  apply le_trans inf_le_right
  
  simp only [mem_unfold, set_of_indicator_bval, set_of_indicator_func]
  apply iSup_le; intro i
  apply le_iSup_of_le i
  exact inf_le_inf_right _ (H_χ i)


@[simp] abbrev subset.mk {u : bSet 𝔹} (χ : u.type → 𝔹) : bSet 𝔹 :=
  set_of_indicator (fun i => χ i ⊓ u.bval i)

@[simp]  lemma subset.mk_subset {u : bSet 𝔹} {χ : u.type → 𝔹} {Γ : 𝔹} :
    Γ ≤ bSet.subset (subset.mk χ) (u) := by
  apply set_of_indicator_subset; intro i; simp

lemma check_set_of_indicator_subset {x : PSet} {χ : (check x).type → 𝔹} {Γ : 𝔹} :
    Γ ≤ bSet.subset (set_of_indicator χ) (check x) :=
  set_of_indicator_subset (fun i => by rw [check_bval_top]; exact le_top)


lemma mem_set_of_indicator_iff {x : bSet 𝔹} {χ : x.type → 𝔹} {z : bSet 𝔹} {Γ : 𝔹}
    (H_χ : ∀ i, χ i ≤ x.bval i) :
    Γ ≤ mem (z) (set_of_indicator χ) ↔ Γ ≤ ⨆ (i : x.type), bv_eq (z) (x.func i) ⊓ χ i := by
  
  rw [mem_unfold]
  simp only [set_of_indicator_bval, set_of_indicator_func]
  constructor <;> intro H <;> apply le_trans H <;> apply iSup_le <;> intro i <;>
    apply le_iSup_of_le i <;> simp [inf_comm]


lemma mem_subset.mk_iff {x : bSet 𝔹} {χ : x.type → 𝔹} {z : bSet 𝔹} {Γ : 𝔹} :
    Γ ≤ mem (z) (subset.mk χ) ↔ Γ ≤ ⨆ (i : x.type), bv_eq (z) (x.func i) ⊓ (χ i ⊓ x.bval i) :=
  mem_set_of_indicator_iff (by simp)



lemma mem_subset.mk_iff₂ {x : bSet 𝔹} {χ : x.type → 𝔹} {z : bSet 𝔹} {Γ : 𝔹} :
    Γ ≤ mem (z) (subset.mk χ) ↔ Γ ≤ ⨆ (i : x.type), x.bval i ⊓ (bv_eq (z) (x.func i) ⊓ χ i) := by
  rw [mem_subset.mk_iff]
  
  have heq : (⨆ i : x.type, bv_eq (z) (x.func i) ⊓ (χ i ⊓ x.bval i)) =
             (⨆ i : x.type, x.bval i ⊓ (bv_eq (z) (x.func i) ⊓ χ i)) :=
    iSup_congr fun i => by rw [← inf_assoc, inf_comm (bv_eq (z) (x.func i) ⊓ χ i)]
  rw [heq]

@[simp]  lemma mem_of_mem_subset.mk {x : bSet 𝔹} {χ : x.type → 𝔹} {z : bSet 𝔹} {Γ : 𝔹}
    (Hz : Γ ≤ mem (z) (subset.mk χ)) : Γ ≤ mem (z) (x) :=
  mem_of_mem_subset subset.mk_subset Hz



lemma check_mem_set_of_indicator_iff {x : PSet}
    (H_inj : ∀ i₁ i₂ : x.Type, PSet.Equiv (x.Func i₁) (x.Func i₂) → i₁ = i₂)
    (i : x.Type) {χ : (check x).type → 𝔹} :
    (∀ {Γ : 𝔹}, Γ ≤ mem (check (x.Func i)) (set_of_indicator χ)) ↔
    (∀ {Γ : 𝔹}, Γ ≤ χ (cast check_type'.symm i)) := by
  
  
  cases x with | mk α A =>
  
  
  constructor
  · 
    intro H Γ
    
    rw [mem_unfold] at H
    simp only [set_of_indicator_bval, set_of_indicator_func, check_func, check_cast] at H
    
    apply le_trans H
    apply iSup_le; intro j
    classical
    by_cases hj : j = i
    · subst hj; exact inf_le_left
    · have hne : ¬ PSet.Equiv (A i) (A j) := fun heq =>
        hj (H_inj i j heq).symm
      have hbot : bv_eq ((check (A i) : bSet 𝔹)) (check (A j)) = ⊥ :=
        check_bv_eq_bot_of_not_equiv hne
      
      change χ j ⊓ bv_eq ((check (A i) : bSet 𝔹)) (check (A j)) ≤ χ i
      simp [hbot]
  · 
    intro H Γ
    rw [mem_unfold]
    simp only [set_of_indicator_bval, set_of_indicator_func, check_func, check_cast]
    apply bv_use i
    exact le_inf H bv_refl


lemma subset_of_pointwise_bounded {Γ : 𝔹} {x : bSet 𝔹} {p p' : x.type → 𝔹}
    (H_bd : ∀ i : x.type, p i ≤ p' i) : Γ ≤ bSet.subset (set_of_indicator p) (set_of_indicator p') := by
  rw [subset_unfold]
  apply le_iInf; intro j
  rw [← deduction]
  
  
  
  apply le_iSup_of_le j
  exact le_inf (le_trans inf_le_right (H_bd j)) bv_refl


lemma pointwise_bounded_of_check_subset_check {x : PSet} {p₁ p₂ : (check x).type → 𝔹}
    (H_inj : ∀ i₁ i₂ : x.Type, PSet.Equiv (x.Func i₁) (x.Func i₂) → i₁ = i₂)
    (H_eq : ∀ {Γ : 𝔹}, Γ ≤ bSet.subset (set_of_indicator p₁) (set_of_indicator p₂)) :
    ∀ i, p₁ i ≤ p₂ i := by
  intro i
  
  have hle : p₁ i ≤ bSet.subset (set_of_indicator p₁) (set_of_indicator p₂) := H_eq
  
  rw [subset_unfold] at hle
  simp only [set_of_indicator_bval, set_of_indicator_func] at hle
  
  have himp : p₁ i ≤ imp (p₁ i) (mem ((check x).func i) (set_of_indicator p₂)) :=
    le_trans hle (iInf_le _ i)
  
  have hmem : p₁ i ≤ mem ((check x).func i) (set_of_indicator p₂) :=
    le_trans (le_inf himp le_rfl) bv_imp_elim
  
  rw [mem_unfold] at hmem
  simp only [set_of_indicator_bval, set_of_indicator_func] at hmem
  
  dsimp only [set_of_indicator] at hmem
  simp only [check_func] at hmem
  
  
  calc p₁ i ≤ ⨆ j, p₂ j ⊓ bv_eq (check (x.Func (check_cast i))) ((check (x.Func (check_cast j)) : bSet 𝔹)) := hmem
    _ ≤ p₂ i := by
        apply iSup_le; intro j
        classical
        by_cases hj : check_cast j = check_cast i
        · have hjj : j = i := by
            simp only [check_cast, cast_inj] at hj; exact hj
          subst hjj; simp
        · have hne : ¬ PSet.Equiv (x.Func (check_cast i)) (x.Func (check_cast j)) := fun heq =>
            hj (H_inj (check_cast i) (check_cast j) heq).symm
          rw [check_bv_eq_bot_of_not_equiv hne]; simp


lemma pointwise_eq_of_eq_set_of_indicator {x : PSet} {p₁ p₂ : (check x).type → 𝔹}
    (H_inj : ∀ i₁ i₂ : x.Type, PSet.Equiv (x.Func i₁) (x.Func i₂) → i₁ = i₂)
    (H_eq : ∀ {Γ : 𝔹}, Γ ≤ bv_eq (set_of_indicator p₁) (set_of_indicator p₂)) :
    ∀ i, p₁ i = p₂ i := by
  intro i
  apply le_antisymm
  · apply pointwise_bounded_of_check_subset_check H_inj
    intro Γ
    exact le_trans (H_eq (Γ := Γ)) (by rw [bv_eq_unfold]; exact inf_le_left)
  · apply pointwise_bounded_of_check_subset_check H_inj
    intro Γ
    exact le_trans (H_eq (Γ := Γ)) (by rw [bv_eq_unfold]; exact inf_le_right)


lemma set_of_indicator_eq_iff_pointwise_eq {x : PSet} {p₁ p₂ : (check x).type → 𝔹}
    (H_inj : ∀ i₁ i₂ : x.Type, PSet.Equiv (x.Func i₁) (x.Func i₂) → i₁ = i₂) :
    (∀ {Γ : 𝔹}, Γ ≤ bv_eq (set_of_indicator p₁) (set_of_indicator p₂)) ↔ ∀ i, p₁ i = p₂ i := by
  constructor
  · intro H_eq
    exact pointwise_eq_of_eq_set_of_indicator H_inj H_eq
  · intro H_eq Γ
    simp [show p₁ = p₂ from funext H_eq]


section infinity

private def ω' := PSet.omega

@[simp]  lemma check_omega_type : (check ω' : bSet 𝔹).type = ULift ℕ := rfl
@[simp]  lemma check_omega_func :
    (check ω' : bSet 𝔹).func = fun x => check (PSet.ofNat x.down) := rfl


@[simp] abbrev axiom_of_infinity_spec (u : bSet 𝔹) : 𝔹 :=
  (mem (∅) (u)) ⊓ (⨅ (i_x : u.type), ⨆ (i_y : u.type), mem (u.func i_x) (u.func i_y))

abbrev contains_empty (u : bSet 𝔹) : 𝔹 := mem (∅) (u)

abbrev contains_succ (u : bSet 𝔹) : 𝔹 :=
  ⨅ (i_x : u.type), ⨆ (i_y : u.type), mem (u.func i_x) (u.func i_y)

lemma infinity_of_empty_succ {u : bSet 𝔹} {c : 𝔹} (h₁ : c ≤ contains_empty u)
    (h₂ : c ≤ contains_succ u) : c ≤ axiom_of_infinity_spec u :=
  le_inf h₁ h₂

lemma contains_empty_check_omega : (⊤ : 𝔹) ≤ contains_empty (check ω') := by
  simp only [contains_empty]
  
  have h : (∅ : bSet 𝔹) = (check ω').func ⟨0⟩ := by
    simp only [check_omega_func]
    
    norm_cast
    simp [show PSet.ofNat 0 = ∅ from rfl, check_empty_eq_empty]
  rw [h, top_le_iff]
  exact check_mem_top

lemma contains_succ_check_omega : (⊤ : 𝔹) ≤ contains_succ (check ω') := by
  simp only [contains_succ]
  apply le_iInf; intro ⟨n⟩
  apply le_iSup_of_le ⟨n + 1⟩
  simp only [check_omega_func]
  
  apply le_trans le_top; rw [top_le_iff]
  have hmem := @PSet.ofNat_mem_of_lt n (n + 1) (Nat.lt_succ_self n)
  rcases hmem with ⟨i, hi⟩
  
  apply top_unique
  have h_eq : bv_eq (check (PSet.ofNat n)) (check ((PSet.ofNat (n + 1)).Func i)) = (⊤ : 𝔹) :=
    check_bv_eq_top_of_equiv hi
  have h_mem : (⊤ : 𝔹) ≤ mem (check ((PSet.ofNat (n + 1)).Func i)) (check (PSet.ofNat (n + 1))) :=
    mem_check_of_mem
  calc ⊤
      = bv_eq (check (PSet.ofNat n)) (check ((PSet.ofNat (n + 1)).Func i)) ⊓
          mem (check ((PSet.ofNat (n + 1)).Func i)) (check (PSet.ofNat (n + 1))) := by
          rw [h_eq, top_inf_eq, top_le_iff.mp h_mem]
    _ ≤ mem (check (PSet.ofNat n)) (check (PSet.ofNat (n + 1))) := by
          rw [show bv_eq (check (PSet.ofNat n)) (check ((PSet.ofNat (n + 1)).Func i)) =
              bv_eq (check ((PSet.ofNat (n + 1)).Func i)) (check (PSet.ofNat n)) from bv_eq_symm]
          exact subst_congr_mem_left

theorem bSet_axiom_of_infinity : (⨆ (u : bSet 𝔹), axiom_of_infinity_spec u) = ⊤ := by
  apply top_unique
  apply bv_use (check ω')
  exact infinity_of_empty_succ contains_empty_check_omega contains_succ_check_omega


abbrev omega : bSet 𝔹 := check ω'

@[simp]  lemma omega_type : (omega : bSet 𝔹).type = ULift ℕ := rfl


abbrev of_nat : ℕ → bSet 𝔹 := fun n => check (PSet.ofNat n)

@[simp]  lemma omega_func {k : (omega : bSet 𝔹).type} :
    (omega : bSet 𝔹).func k = of_nat (k : ULift ℕ).down := rfl

lemma omega_definite {n : ℕ} {Γ : 𝔹} : Γ ≤ mem (of_nat n) (omega) := by
  suffices h : mem (of_nat n) (omega) = (⊤ : 𝔹) by
    exact le_trans le_top (by rwa [top_le_iff])
  apply top_unique
  induction n with
  | zero => apply bv_use (ULift.up 0); simp
  | succ k _ => apply bv_use (ULift.up (k + 1)); simp

lemma of_nat_mem_omega {n : ℕ} {Γ : 𝔹} : Γ ≤ mem (of_nat n) (omega) := omega_definite

instance has_zero_bSet : Zero (bSet 𝔹) := ⟨of_nat 0⟩
instance has_one_bSet : One (bSet 𝔹) := ⟨of_nat 1⟩

abbrev two : bSet 𝔹 := of_nat 2


lemma zero_eq_empty {Γ : 𝔹} : Γ ≤ bv_eq ((0 : bSet 𝔹)) (∅) := by
  change Γ ≤ bv_eq (of_nat 0) (∅)
  rw [← check_empty_eq_empty]
  exact check_bv_eq (by rfl)


private lemma of_nat_mem_of_nat_succ (n : ℕ) : mem ((of_nat n : bSet 𝔹)) (of_nat (n + 1)) = ⊤ := by
  show mem (check (PSet.ofNat n)) (check (PSet.ofNat (n + 1))) = (⊤ : 𝔹)
  have hmem := @PSet.ofNat_mem_of_lt n (n + 1) (Nat.lt_succ_self n)
  rcases hmem with ⟨i, hi⟩
  apply top_unique
  have h_eq : bv_eq (check (PSet.ofNat n)) (check ((PSet.ofNat (n + 1)).Func i)) = (⊤ : 𝔹) :=
    check_bv_eq_top_of_equiv hi
  have h_mem : (⊤ : 𝔹) ≤ mem (check ((PSet.ofNat (n + 1)).Func i)) (check (PSet.ofNat (n + 1))) :=
    @mem_check_of_mem 𝔹 _ (PSet.ofNat (n + 1)) i (Γ := ⊤)
  calc ⊤
      = bv_eq (check (PSet.ofNat n)) (check ((PSet.ofNat (n + 1)).Func i)) ⊓
          mem (check ((PSet.ofNat (n + 1)).Func i)) (check (PSet.ofNat (n + 1))) := by
            rw [h_eq, top_inf_eq, top_le_iff.mp h_mem]
    _ ≤ mem (check (PSet.ofNat n)) (check (PSet.ofNat (n + 1))) := by
          rw [show bv_eq (check (PSet.ofNat n)) (check ((PSet.ofNat (n + 1)).Func i)) =
              bv_eq (check ((PSet.ofNat (n + 1)).Func i)) (check (PSet.ofNat n)) from bv_eq_symm]
          exact subst_congr_mem_left

@[simp]  lemma zero_mem_one {Γ : 𝔹} : Γ ≤ mem ((0 : bSet 𝔹)) ((1 : bSet 𝔹)) := by
  apply le_trans le_top; rw [top_le_iff]
  exact of_nat_mem_of_nat_succ 0




lemma forall_empty {Γ : 𝔹} {ϕ : bSet 𝔹 → 𝔹} : Γ ≤ ⨅ x, imp (mem (x) (∅)) (ϕ x) := by
  apply le_iInf; intro x
  rw [← deduction]
  exact le_trans (bot_of_mem_empty inf_le_right) bot_le

@[simp]  lemma omega_bval {k : (omega : bSet 𝔹).type} : (omega : bSet 𝔹).bval k = ⊤ := rfl


theorem bSet_axiom_of_infinity' :
    (⊤ : 𝔹) ≤ (mem (∅) (omega)) ⊓ (⨅ x, imp (mem (x) (omega)) (⨆ y, mem (y) (omega) ⊓ mem (x) (y))) := by
  apply le_inf
  · exact contains_empty_check_omega
  · 
    
    
    
    apply le_iInf; intro x
    rw [← deduction, top_inf_eq]
    
    
    rw [mem_unfold]; simp only [omega_bval, omega_func, top_inf_eq]
    apply iSup_le; intro ⟨k⟩
    
    apply le_iSup_of_le (of_nat (k + 1))
    apply le_inf
    · 
      exact le_trans le_top omega_definite
    · 
      
      have h_kmem : mem ((of_nat k : bSet 𝔹)) (of_nat (k + 1)) = ⊤ := of_nat_mem_of_nat_succ k
      calc bv_eq (x) (of_nat k)
          = bv_eq (of_nat k) (x) := bv_eq_symm
        _ ≤ bv_eq (of_nat k) (x) ⊓ mem ((of_nat k : bSet 𝔹)) (of_nat (k + 1)) :=
            le_inf le_rfl (h_kmem ▸ le_top)
        _ ≤ mem (x) (of_nat (k + 1)) := subst_congr_mem_left



end infinity


theorem bSet_epsilon_induction (ϕ : bSet 𝔹 → 𝔹) (h_congr : ∀ x y, bv_eq (x) (y) ⊓ ϕ x ≤ ϕ y) :
    imp ((⨅ (x : bSet 𝔹), imp ((⨅ (y : bSet 𝔹), imp (mem (y) (x)) (ϕ y))) (ϕ x))) ((⨅ (z : bSet 𝔹), ϕ z)) = ⊤ := by
  apply top_unique; rw [← deduction, top_inf_eq]
  
  apply le_iInf; intro z
  
  induction z with
  | mk α A B ih =>
  
  
  
  have h_bdd : (⨅ (y : bSet 𝔹), imp (mem (y) (mk α A B)) (ϕ y)) =
               ⨅ (i : α), (imp (B i) (ϕ (A i))) := by
    rw [← bounded_forall (h_congr := h_congr)]
    simp [func, bval]
  
  have h_inner : (⨅ (x : bSet 𝔹), imp ((⨅ (y : bSet 𝔹), imp (mem (y) (x)) (ϕ y))) (ϕ x)) ≤
                 ⨅ (i : α), (imp (B i) (ϕ (A i))) := by
    apply le_iInf; intro i
    
    rw [← deduction]
    exact inf_le_left.trans (ih i)
  
  apply bv_have (h_bdd.symm ▸ h_inner)
  
  
  calc (⨅ (x : bSet 𝔹), imp ((⨅ y, imp (mem (y) (x)) (ϕ y))) (ϕ x)) ⊓
       (⨅ (y : bSet 𝔹), imp (mem (y) (mk α A B)) (ϕ y))
      ≤ (imp ((⨅ y, imp (mem (y) (mk α A B)) (ϕ y))) (ϕ (mk α A B))) ⊓
        (⨅ y, imp (mem (y) (mk α A B)) (ϕ y)) := by
          apply inf_le_inf_right
          apply iInf_le_of_le (mk α A B); rfl
    _ ≤ ϕ (mk α A B) := bv_imp_elim

lemma epsilon_induction {Γ : 𝔹} (ϕ : bSet 𝔹 → 𝔹) (h_congr : B_ext ϕ)
    (H_ih : ∀ x, Γ ≤ imp ((⨅ (y : bSet 𝔹), imp (mem (y) (x)) (ϕ y))) (ϕ x)) :
    ∀ z, Γ ≤ ϕ z := by
  
  have h_eps := bSet_epsilon_induction ϕ h_congr
  
  have h_le : (⨅ (x : bSet 𝔹), imp ((⨅ (y : bSet 𝔹), imp (mem (y) (x)) (ϕ y))) (ϕ x)) ≤
              (⨅ (z : bSet 𝔹), ϕ z) := by
    
    
    have hle : (⊤ : 𝔹) ≤ imp ((⨅ (x : bSet 𝔹), imp ((⨅ y, imp (mem (y) (x)) (ϕ y))) (ϕ x))) (⨅ z, ϕ z) :=
      h_eps ▸ le_refl _
    have := deduction.mpr hle
    rwa [top_inf_eq] at this
  intro z
  have H_a : Γ ≤ ⨅ (x : bSet 𝔹), imp ((⨅ (y : bSet 𝔹), imp (mem (y) (x)) (ϕ y))) (ϕ x) :=
    le_iInf (fun x => H_ih x)
  exact le_trans H_a (le_trans h_le (iInf_le _ z))

 protected noncomputable def rec_on' {C : bSet 𝔹 → Sort*} (y : bSet 𝔹)
    (IH : ∀ (x : bSet 𝔹), (∀ (a : x.type), C (x.func a)) → C x) : C y := by
  induction y with
  | mk α A B ih => exact IH ⟨α, A, B⟩ ih

 protected noncomputable def rec' {C : bSet 𝔹 → Sort*}
    (IH : ∀ (x : bSet 𝔹), (∀ (a : x.type), C (x.func a)) → C x) : ∀ (y : bSet 𝔹), C y :=
  fun y => bSet.rec_on' y IH



private lemma regularity_aux_top (x : bSet 𝔹) :
    (⊤ : 𝔹) ≤ ⨅ u, imp (mem (x) (u)) ((⨆ y, mem (y) (u) ⊓ (⨅ z', imp (mem (z') (u)) ((mem (z') (y))ᶜ)))) := by
  induction x using bSet.rec' with
  | _ x IH =>
    
    
    have IH_spec : ∀ (a : x.type) (u' : bSet 𝔹),
        mem (x.func a) (u') ≤ ⨆ y, mem (y) (u') ⊓ (⨅ z', imp (mem (z') (u')) ((mem (z') (y))ᶜ)) := fun a u' =>
      le_trans
        (le_inf (le_trans le_top (le_trans (IH a) (iInf_le _ u'))) le_rfl)
        bv_imp_elim
    apply le_iInf; intro u
    rw [← deduction, top_inf_eq]
    
    
    set P := ⨅ (z' : bSet 𝔹), imp (mem (z') (u)) ((mem (z') (x))ᶜ) with hP_def
    
    calc mem (x) (u)
        = mem (x) (u) ⊓ (P ⊔ Pᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (mem (x) (u) ⊓ P) ⊔ (mem (x) (u) ⊓ Pᶜ) := inf_sup_left (a := mem (x) (u)) (b := P) (c := Pᶜ)
      _ ≤ ⨆ y, mem (y) (u) ⊓ (⨅ z', imp (mem (z') (u)) ((mem (z') (y))ᶜ)) := by
          apply sup_le
          · 
            
            apply le_iSup_of_le x
            exact le_inf inf_le_left inf_le_right
          · 
            
            rw [show Pᶜ = ⨆ (z' : bSet 𝔹), mem (z') (u) ⊓ mem (z') (x) by
              simp only [hP_def, compl_iInf, neg_imp, compl_compl]]
            rw [inf_iSup_eq]
            
            apply iSup_le; intro z'
            
            rw [mem_unfold (v := x), inf_iSup_eq, inf_iSup_eq]
            apply iSup_le; intro a
            
            
            have h_mem : mem (x) (u) ⊓ (mem (z') (u) ⊓ (x.bval a ⊓ bv_eq (z') (x.func a))) ≤ mem (x.func a) (u) :=
              calc mem (x) (u) ⊓ (mem (z') (u) ⊓ (x.bval a ⊓ bv_eq (z') (x.func a)))
                  ≤ mem (z') (u) ⊓ bv_eq (z') (x.func a) :=
                    le_inf (inf_le_right.trans inf_le_left)
                           (inf_le_right.trans inf_le_right |>.trans inf_le_right)
                _ ≤ mem (x.func a) (u) := by rw [inf_comm]; exact subst_congr_mem_left
            exact le_trans h_mem (IH_spec a u)

lemma regularity_aux (x : bSet 𝔹) {Γ : 𝔹} :
    Γ ≤ ⨅ u, imp (mem (x) (u)) ((⨆ y, mem (y) (u) ⊓ (⨅ z', imp (mem (z') (u)) ((mem (z') (y))ᶜ)))) :=
  le_trans le_top (regularity_aux_top x)

theorem bSet_axiom_of_regularity (x : bSet 𝔹) {Γ : 𝔹} (H : Γ ≤ (bv_eq (x) (∅))ᶜ) :
    Γ ≤ ⨆ y, mem (y) (x) ⊓ (⨅ z', imp (mem (z') (x)) ((mem (z') (y))ᶜ)) := by
  
  have H_nonempty : Γ ≤ ⨆ u, mem (u) (x) := nonempty_iff_exists_mem.mp H
  
  
  have h_each : ∀ u : bSet 𝔹, mem (u) (x) ≤ ⨆ y, mem (y) (x) ⊓ (⨅ z', imp (mem (z') (x)) ((mem (z') (y))ᶜ)) := fun u =>
    le_trans
      (le_inf (le_trans le_top (le_trans (regularity_aux_top u) (iInf_le _ x))) le_rfl)
      bv_imp_elim
  exact le_trans H_nonempty (iSup_le h_each)


abbrev bv_exists_unique (ϕ : bSet 𝔹 → 𝔹) : 𝔹 :=
  ⨆ (x : bSet 𝔹), ⨅ (y : bSet 𝔹), imp (ϕ y) (bv_eq (y) (x))


section zorns_lemma

lemma B_ext_subset_or_subset_left (y : bSet 𝔹) : B_ext (fun x => bSet.subset (x) (y) ⊔ bSet.subset (y) (x)) :=
  B_ext_sup (h₁ := B_ext_subset_left) (h₂ := B_ext_subset_right (x := y))
lemma B_ext_subset_or_subset_right (x : bSet 𝔹) : B_ext (fun y => bSet.subset (x) (y) ⊔ bSet.subset (y) (x)) :=
  B_ext_sup (h₁ := B_ext_subset_right (x := x)) (h₂ := B_ext_subset_left (y := x))

lemma forall_forall_reindex (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h₁ : ∀ x, B_ext (fun y => ϕ x y))
    (h₂ : ∀ y, B_ext (fun x => ϕ x y)) (C : bSet 𝔹) :
    (⨅ (i₁ : C.type), (imp (C.bval i₁) (⨅ (i₂ : C.type), (imp (C.bval i₂) (ϕ (C.func i₁) (C.func i₂)))))) =
    ⨅ (w₁ : bSet 𝔹), ⨅ (w₂ : bSet 𝔹), imp (mem (w₁) (C) ⊓ mem (w₂) (C)) (ϕ w₁ w₂) := by
  
  have imp_iInf : ∀ (a : 𝔹) (f : bSet 𝔹 → 𝔹), (imp (a) (⨅ w, f w)) = ⨅ w, imp (a) (f w) := by
    intro a f; simp only [imp, sup_iInf_eq]
  
  simp_rw [fun w₁ => @bounded_forall _ _ C (fun w₂ => ϕ w₁ w₂) (h_congr := fun a b => h₁ w₁ a b)]
  
  
  have h_cong_outer : ∀ (a b : bSet 𝔹), bv_eq (a) (b) ⊓ (⨅ w₂, imp (mem (w₂) (C)) (ϕ a w₂)) ≤
      ⨅ w₂, imp (mem (w₂) (C)) (ϕ b w₂) := by
    intro a b; apply le_iInf; intro w₂
    apply le_trans (inf_le_inf_left _ (iInf_le _ w₂))
    rw [← deduction]
    calc (bv_eq (a) (b) ⊓ (imp (mem (w₂) (C)) (ϕ a w₂))) ⊓ mem (w₂) (C)
        ≤ bv_eq (a) (b) ⊓ ((imp (mem (w₂) (C)) (ϕ a w₂)) ⊓ mem (w₂) (C)) :=
          le_inf (inf_le_left.trans inf_le_left) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      _ ≤ bv_eq (a) (b) ⊓ ϕ a w₂ := inf_le_inf_left _ bv_imp_elim
      _ ≤ ϕ b w₂ := h₂ w₂ a b
  rw [@bounded_forall _ _ C (fun w₁ => ⨅ w₂, imp (mem (w₂) (C)) (ϕ w₁ w₂)) (h_congr := h_cong_outer)]
  
  
  simp_rw [imp_iInf, curry_uncurry]

private def zorn_chain_hyp (X : bSet 𝔹) : 𝔹 :=
  ⨅ y, imp ((bSet.subset (y) (X) ⊓ ⨅ (w₁ : bSet 𝔹), ⨅ (w₂ : bSet 𝔹),
    imp (mem (w₁) (y) ⊓ mem (w₂) (y)) ((bSet.subset (w₁) (w₂) ⊔ bSet.subset (w₂) (w₁))))) (mem (bv_union y) (X))

lemma subset'_inductive (X : bSet 𝔹)
    (H : ⊤ ≤ zorn_chain_hyp X)
    {α : Type u} {S : α → bSet 𝔹} (h_core : core X S) :
    haveI := subset'_partial_order h_core
    ∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c := by
  haveI hPO := subset'_partial_order h_core
  intro C C_chain
  
  
  
  set C' := bSet_of_core_set h_core C with hC'_def
  
  have H_internal_chain : (⊤ : 𝔹) ≤
      ⨅ (i₁ : C'.type), (imp (C'.bval i₁) (⨅ (i₂ : C'.type), (imp (C'.bval i₂) ((bSet.subset (C'.func i₁) (C'.func i₂) ⊔ bSet.subset (C'.func i₂) (C'.func i₁)))))) := by
    apply le_iInf; intro ⟨i₁, H₁⟩
    rw [show C'.bval ⟨i₁, H₁⟩ = ⊤ from rfl, top_imp]
    apply le_iInf; intro ⟨i₂, H₂⟩
    rw [show C'.bval ⟨i₂, H₂⟩ = ⊤ from rfl, top_imp]
    show (⊤ : 𝔹) ≤ bSet.subset (S i₁) (S i₂) ⊔ bSet.subset (S i₂) (S i₁)
    
    by_cases heq : i₁ = i₂
    · 
      subst heq
      apply le_sup_of_le_left
      exact le_of_eq (subset_self_eq_top (x := S i₁)).symm
    · 
      have hchain := C_chain H₁ H₂ heq
      cases hchain with
      | inl h =>
        apply le_sup_of_le_left
        exact le_of_eq (subset'_unfold.mp h).symm
      | inr h =>
        apply le_sup_of_le_right
        exact le_of_eq (subset'_unfold.mp h).symm
  
  have H_C'_sub_X : (⊤ : 𝔹) ≤ bSet.subset (C') (X) := by
    rw [hC'_def, subset_unfold]
    apply le_iInf; intro ⟨i, hi⟩
    rw [show (bSet_of_core_set h_core C).bval ⟨i, hi⟩ = ⊤ from rfl, top_imp]
    exact top_le_iff.mpr (h_core.1 i)
  
  
  
  
  have H_chain_quant : (⊤ : 𝔹) ≤ ⨅ (w₁ : bSet 𝔹), ⨅ (w₂ : bSet 𝔹),
      imp (mem (w₁) (C') ⊓ mem (w₂) (C')) ((bSet.subset (w₁) (w₂) ⊔ bSet.subset (w₂) (w₁))) := by
    rw [← forall_forall_reindex (fun x y => bSet.subset (x) (y) ⊔ bSet.subset (y) (x))
        (h₁ := fun x => B_ext_subset_or_subset_right x)
        (h₂ := fun y => B_ext_subset_or_subset_left y)]
    exact H_internal_chain
  
  have H_internal_ub_mem : (⊤ : 𝔹) ≤ mem (bv_union C') (X) := by
    apply bv_context_apply (le_trans H (iInf_le _ C'))
    exact le_inf H_C'_sub_X H_chain_quant
  
  have H_internal_ub_spec : ∀ i_w : C,
      (⊤ : 𝔹) ≤ bSet.subset (S i_w.val) (bv_union C') := by
    intro ⟨i_w, H_i_w⟩
    
    have hmem : (⊤ : 𝔹) ≤ mem (C'.func ⟨i_w, H_i_w⟩) (C') :=
      le_trans (le_of_eq (of_core_bval (i := ⟨i_w, H_i_w⟩)).symm)
               (mem_mk' C' ⟨i_w, H_i_w⟩)
    
    have hspec : (⊤ : 𝔹) ≤ imp (mem (C'.func ⟨i_w, H_i_w⟩) (C')) (bSet.subset (C'.func ⟨i_w, H_i_w⟩) (bv_union C')) :=
      (bv_union_spec'' C').trans (iInf_le _ (C'.func ⟨i_w, H_i_w⟩))
    exact le_trans (le_inf hspec hmem) bv_imp_elim
  
  have H_ub_mem : mem (bv_union C') (X) = ⊤ := top_unique H_internal_ub_mem
  obtain ⟨w, H_w⟩ := core_witness h_core (bv_union C') H_ub_mem
  
  refine ⟨w, fun x_w' H_x_w' => ?_⟩
  
  
  show subset' h_core x_w' w
  rw [subset'_unfold]
  apply top_unique
  
  have h_ub_spec : (⊤ : 𝔹) ≤ bSet.subset (S x_w') (bv_union C') :=
    H_internal_ub_spec ⟨x_w', H_x_w'⟩
  
  calc (⊤ : 𝔹) ≤ bSet.subset (S x_w') (bv_union C') ⊓ bv_eq (bv_union C') (S w) :=
          le_inf h_ub_spec (le_of_eq H_w.symm)
    _ ≤ bSet.subset (S x_w') (S w) := subst_congr_subset_right




theorem bSet_zorns_lemma (X : bSet 𝔹) (H_nonempty : (bv_eq (X) (∅))ᶜ = ⊤)
    (H : ⊤ ≤ zorn_chain_hyp X) :
    ⊤ ≤ ⨆ c, mem (c) (X) ⊓ ⨅ z, imp (mem (z) (X)) ((imp (bSet.subset (c) (z)) (bv_eq (c) (z)))) := by
  
  obtain ⟨α, S, h_core⟩ := core.mk X
  
  letI hPO := subset'_partial_order h_core
  have H_zorn := @zorn_le α hPO.toPreorder (subset'_inductive X H h_core)
  obtain ⟨c, H_c⟩ := H_zorn
  
  
  have H_c_in_X : mem (S c) (X) = ⊤ := h_core.1 c
  
  
  have aux : ∀ (a : α), mem (S a) (X) = ⊤ → bSet.subset (S c) (S a) ≤ bv_eq (S a) (S c) := by
    intro a H_a
    
    set p := bSet.subset (S c) (S a) with hp_def
    have h_anti : p ⊓ pᶜ = ⊥ := inf_compl_eq_bot
    have h_partition : p ⊔ pᶜ = ⊤ := sup_compl_eq_top
    set v := two_term_mixture p pᶜ h_anti (S a) (S c) with hv_def
    
    have claim_1 : mem (v) (X) = ⊤ :=
      two_term_mixture_mem_top X (S a) (S c) p pᶜ h_anti h_partition H_a H_c_in_X
    
    obtain ⟨z, H_z⟩ := core_witness h_core v claim_1
    
    have claim_3 : (⊤ : 𝔹) ≤ bSet.subset (S c) (v) :=
      two_term_mixture_subset_top (S a) (S c) p pᶜ h_anti h_partition hp_def
    
    have claim_4 : c ≤ z := by
      show subset' h_core c z
      rw [subset'_unfold]
      apply top_unique
      calc (⊤ : 𝔹) ≤ bSet.subset (S c) (v) ⊓ bv_eq (v) (S z) :=
              le_inf claim_3 (le_of_eq H_z.symm)
        _ ≤ bSet.subset (S c) (S z) := subst_congr_subset_right
    
    have claim_5 : bv_eq (S c) (S z) = ⊤ := by
      have hz_le_c : z ≤ c := H_c claim_4
      apply top_unique
      rw [eq_iff_subset_subset]
      apply le_inf
      · 
        exact le_of_eq (subset'_unfold.mp claim_4).symm
      · 
        exact le_of_eq (subset'_unfold.mp hz_le_c).symm
    
    have hSz_eq_Sc : bv_eq (S z) (S c) = ⊤ := by rw [bv_eq_symm]; exact claim_5
    have claim_6 : (⊤ : 𝔹) ≤ bv_eq (v) (S c) := by
      calc (⊤ : 𝔹) ≤ bv_eq (v) (S z) ⊓ bv_eq (S z) (S c) :=
              le_inf (le_of_eq H_z.symm) (le_of_eq hSz_eq_Sc.symm)
        _ ≤ bv_eq (v) (S c) := bv_eq_trans
    
    
    have mixing := mixing_lemma_two_term p pᶜ h_anti (S a) (S c)
    
    calc p ≤ bv_eq (v) (S a) := mixing.1
      _ = bv_eq (S a) (v) := bv_eq_symm
      _ ≤ bv_eq (S a) (S c) := by
          calc bv_eq (S a) (v) ≤ bv_eq (S a) (v) ⊓ bv_eq (v) (S c) :=
                  le_inf le_rfl (le_top.trans claim_6)
            _ ≤ bv_eq (S a) (S c) := bv_eq_trans
  
  apply bv_use (S c)
  rw [H_c_in_X, top_inf_eq]
  
  apply le_iInf; intro x
  rw [← deduction, top_inf_eq, ← deduction]
  
  
  obtain ⟨y, H₁_y, H₂_y⟩ := core_aux_lemma3 X H_nonempty S h_core x
  obtain ⟨a, -, rfl⟩ := H₁_y  
  
  
  
  
  
  
  
  have H₂_y_le : mem (x) (X) ≤ bv_eq (x) (S a) := le_of_eq H₂_y.symm
  have h_Sc_sub_Sa : mem (x) (X) ⊓ bSet.subset (S c) (x) ≤ bSet.subset (S c) (S a) :=
    calc mem (x) (X) ⊓ bSet.subset (S c) (x)
        ≤ bv_eq (x) (S a) ⊓ bSet.subset (S c) (x) :=
            le_inf (inf_le_left.trans H₂_y_le) inf_le_right
      _ ≤ bSet.subset (S c) (S a) := by
            rw [inf_comm]; exact subst_congr_subset_right
  have h_Sa_eq_Sc : bSet.subset (S c) (S a) ≤ bv_eq (S a) (S c) :=
    aux a (core_mem_of_mem_image h_core ⟨a, Set.mem_univ _, rfl⟩)
  calc mem (x) (X) ⊓ bSet.subset (S c) (x)
      ≤ bv_eq (x) (S a) ⊓ bv_eq (S a) (S c) := by
          apply le_inf
          · exact inf_le_left.trans H₂_y_le
          · exact h_Sc_sub_Sa.trans h_Sa_eq_Sc
    _ ≤ bv_eq (x) (S c) := bv_eq_trans
    _ = bv_eq (S c) (x) := bv_eq_symm

end zorns_lemma


section comprehension
variable (ϕ : bSet 𝔹 → 𝔹) (x : bSet 𝔹) (H_congr : B_ext ϕ)

abbrev comprehend : bSet 𝔹 := subset.mk (fun i : x.type => ϕ (x.func i))

lemma mem_comprehend_iff : ∀ {z : bSet 𝔹} {Γ : 𝔹}, Γ ≤ mem (z) (comprehend ϕ x) ↔
    Γ ≤ ⨆ (i : x.type), x.bval i ⊓ (bv_eq (z) (x.func i) ⊓ (fun i : x.type => ϕ (x.func i)) i) := by
  intros; exact mem_subset.mk_iff₂

include H_congr in
lemma mem_comprehend_iff₂ : ∀ {z : bSet 𝔹} {Γ : 𝔹}, Γ ≤ mem (z) (comprehend ϕ x) ↔
    Γ ≤ ⨆ w, mem (w) (x) ⊓ (bv_eq (z) (w) ⊓ ϕ w) := by
  intro z Γ
  rw [mem_comprehend_iff]
  
  
  have h_cong : ∀ a b : bSet 𝔹, bv_eq (a) (b) ⊓ (bv_eq (z) (a) ⊓ ϕ a) ≤ bv_eq (z) (b) ⊓ ϕ b := by
    intro a b
    apply le_inf
    · 
      calc bv_eq (a) (b) ⊓ (bv_eq (z) (a) ⊓ ϕ a)
          ≤ bv_eq (a) (b) ⊓ bv_eq (z) (a) := inf_le_inf_left _ inf_le_left
        _ = bv_eq (z) (a) ⊓ bv_eq (a) (b) := by rw [inf_comm]
        _ ≤ bv_eq (z) (b) := bv_eq_trans
    · exact le_trans (inf_le_inf_left _ inf_le_right) (H_congr a b)
  rw [← @bounded_exists _ _ x (fun w => bv_eq (z) (w) ⊓ ϕ w) (h_congr := h_cong)]

include H_congr in
lemma B_congr_comprehend : B_congr (fun x : bSet 𝔹 => comprehend ϕ x) := by
  intro a b Γ H_eq
  apply mem_ext
  · 
    apply le_iInf; intro z; rw [← deduction]
    
    
    have ha : mem (z) (comprehend ϕ a) = ⨆ w, mem (w) (a) ⊓ (bv_eq (z) (w) ⊓ ϕ w) :=
      le_antisymm ((mem_comprehend_iff₂ ϕ a H_congr (Γ := _)).mp le_rfl)
                  ((mem_comprehend_iff₂ ϕ a H_congr (Γ := _)).mpr le_rfl)
    have hb : mem (z) (comprehend ϕ b) = ⨆ w, mem (w) (b) ⊓ (bv_eq (z) (w) ⊓ ϕ w) :=
      le_antisymm ((mem_comprehend_iff₂ ϕ b H_congr (Γ := _)).mp le_rfl)
                  ((mem_comprehend_iff₂ ϕ b H_congr (Γ := _)).mpr le_rfl)
    rw [ha, hb, inf_iSup_eq]
    apply iSup_le; intro w; apply le_iSup_of_le w
    
    apply le_inf
    · calc Γ ⊓ (mem (w) (a) ⊓ (bv_eq (z) (w) ⊓ ϕ w))
          ≤ Γ ⊓ mem (w) (a) := inf_le_inf_left _ inf_le_left
        _ ≤ bv_eq (a) (b) ⊓ mem (w) (a) := inf_le_inf_right _ H_eq
        _ ≤ mem (w) (b) := subst_congr_mem_right
    · exact le_trans (inf_le_inf_left _ inf_le_right) inf_le_right
  · apply le_iInf; intro z; rw [← deduction]
    have ha : mem (z) (comprehend ϕ a) = ⨆ w, mem (w) (a) ⊓ (bv_eq (z) (w) ⊓ ϕ w) :=
      le_antisymm ((mem_comprehend_iff₂ ϕ a H_congr (Γ := _)).mp le_rfl)
                  ((mem_comprehend_iff₂ ϕ a H_congr (Γ := _)).mpr le_rfl)
    have hb : mem (z) (comprehend ϕ b) = ⨆ w, mem (w) (b) ⊓ (bv_eq (z) (w) ⊓ ϕ w) :=
      le_antisymm ((mem_comprehend_iff₂ ϕ b H_congr (Γ := _)).mp le_rfl)
                  ((mem_comprehend_iff₂ ϕ b H_congr (Γ := _)).mpr le_rfl)
    rw [hb, ha, inf_iSup_eq]
    apply iSup_le; intro w; apply le_iSup_of_le w
    
    apply le_inf
    · calc Γ ⊓ (mem (w) (b) ⊓ (bv_eq (z) (w) ⊓ ϕ w))
          ≤ Γ ⊓ mem (w) (b) := inf_le_inf_left _ inf_le_left
        _ ≤ bv_eq (b) (a) ⊓ mem (w) (b) := inf_le_inf_right _ (H_eq.trans (le_of_eq bv_eq_symm))
        _ ≤ mem (w) (a) := subst_congr_mem_right
    · exact le_trans (inf_le_inf_left _ inf_le_right) inf_le_right

variable {ϕ} {H_congr}

lemma comprehend_subset {Γ : 𝔹} : Γ ≤ bSet.subset (comprehend ϕ x) (x) := by
  exact subset.mk_subset

variable (ϕ) (H_congr)

include H_congr in

lemma bSet_axiom_of_comprehension {Γ : 𝔹} :
    Γ ≤ ⨆ y, (bSet.subset (y) (x) ⊓ ⨅ z, (biimp ((mem (z) (y))) ((mem (z) (x) ⊓ ϕ z)))) := by
  apply bv_use (comprehend ϕ x)
  apply le_inf
  · exact @comprehend_subset 𝔹 _ ϕ x Γ
  · apply le_iInf; intro z
    rw [bv_biimp_iff]
    intro Γ' _
    constructor
    · intro H
      
      
      have hsupr := (mem_comprehend_iff₂ ϕ x H_congr (Γ := Γ')).mp H
      
      apply le_trans (a := Γ') hsupr
      apply iSup_le; intro w
      
      have hmem : mem (w) (x) ⊓ (bv_eq (z) (w) ⊓ ϕ w) ≤ mem (w) (x) := inf_le_left
      have heq : mem (w) (x) ⊓ (bv_eq (z) (w) ⊓ ϕ w) ≤ bv_eq (z) (w) := inf_le_right.trans inf_le_left
      have hϕ : mem (w) (x) ⊓ (bv_eq (z) (w) ⊓ ϕ w) ≤ ϕ w := inf_le_right.trans inf_le_right
      exact le_inf
        (bv_rw' (H := heq) (h_congr := B_ext_mem_left (y := x)) (H_new := hmem))
        (bv_rw' (H := heq) (h_congr := H_congr) (H_new := hϕ))
    · intro H
      
      
      apply (mem_comprehend_iff₂ ϕ x H_congr (Γ := Γ')).mpr
      apply le_iSup_of_le z
      exact le_inf (H.trans inf_le_left) (le_inf bv_refl (H.trans inf_le_right))

end comprehension


def dom : ∀ _ : bSet 𝔹, PSet.{u}
  | ⟨α, A, _⟩ => ⟨α, fun i => dom (A i)⟩

abbrev check_shadow : bSet 𝔹 → bSet 𝔹 := fun x => check (dom x)

lemma check_shadow_type {x : bSet 𝔹} : (check_shadow x).type = x.type := by
  cases x; rfl

abbrev check_shadow_cast {x : bSet 𝔹} : (check_shadow x).type → x.type :=
  cast check_shadow_type

abbrev check_shadow_cast_symm {x : bSet 𝔹} : x.type → (check_shadow x).type :=
  cast check_shadow_type.symm


lemma dom_check : ∀ {x : PSet.{u}}, dom (check x : bSet 𝔹) = x := by
  intro x
  induction x with
  | mk α A ih => simp [dom, check, ih]

lemma dom_left_inv_check : Function.LeftInverse dom (check : PSet.{u} → bSet 𝔹) :=
  fun x => dom_check

lemma check_injective : Function.Injective (check : PSet.{u} → bSet 𝔹) :=
  Function.LeftInverse.injective dom_left_inv_check

end bSet
