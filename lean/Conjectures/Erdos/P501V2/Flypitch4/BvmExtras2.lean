import Conjectures.Erdos.P501V2.Flypitch4.BvmExtras

open Lattice

universe u

namespace bSet





section lemmas
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹] {Γ : 𝔹}


lemma prod_subset {x₁ x₂ y₁ y₂ : bSet 𝔹} (H_sub₁ : Γ ≤ bSet.subset (x₁) (x₂)) (H_sub₂ : Γ ≤ bSet.subset (y₁) (y₂)) :
    Γ ≤ bSet.subset (prod x₁ y₁) (prod x₂ y₂) := by
  rw [subset_unfold']
  apply le_iInf; intro pr; rw [← deduction]
  
  set ctx := Γ ⊓ mem (pr) (prod x₁ y₁)
  have hmem : ctx ≤ mem (pr) (prod x₁ y₁) := inf_le_right
  obtain ⟨v, Hv, w, Hw, H_eq⟩ := mem_prod_iff₂.mp hmem
  apply mem_prod_iff₂.mpr
  exact ⟨v, mem_of_mem_subset (inf_le_left.trans H_sub₁) Hv,
         w, mem_of_mem_subset (inf_le_left.trans H_sub₂) Hw, H_eq⟩


lemma prod_subset_left {x₁ x₂ y : bSet 𝔹} (H_sub : Γ ≤ bSet.subset (x₁) (x₂)) :
    Γ ≤ bSet.subset (prod x₁ y) (prod x₂ y) :=
  prod_subset H_sub subset_self


lemma prod_subset_right {x y₁ y₂ : bSet 𝔹} (H_sub : Γ ≤ bSet.subset (y₁) (y₂)) :
    Γ ≤ bSet.subset (prod x y₁) (prod x y₂) :=
  prod_subset subset_self H_sub

end lemmas





section inj_inverse_surj
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹] {x y f : bSet 𝔹} {Γ : 𝔹}
  (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f)


lemma inj_inverse.is_total_surj (H_surj : Γ ≤ is_surj x y f) :
    Γ ≤ is_total y x (inj_inverse H_func H_inj) := by
  have heq := bv_symm (image_eq_codomain_of_surj H_surj)
  
  
  apply bv_rw' heq (ϕ := fun z => is_total z x (inj_inverse H_func H_inj))
  · exact B_ext_iInf (h := fun w => B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const))
  · exact inj_inverse_is_total H_func H_inj


lemma inj_inverse.is_function_surj (H_surj : Γ ≤ is_surj x y f) :
    Γ ≤ is_function y x (inj_inverse H_func H_inj) := by
  have heq := bv_symm (image_eq_codomain_of_surj H_surj)
  apply bv_rw' heq (ϕ := fun z => is_function z x (inj_inverse H_func H_inj))
  · exact B_ext_is_function_left
  · exact inj_inverse_is_function H_func H_inj


lemma inj_inverse.is_surj_surj (H_surj : Γ ≤ is_surj x y f) :
    Γ ≤ is_surj y x (inj_inverse H_func H_inj) := by
  
  
  
  apply bv_rw' (bv_symm (image_eq_codomain_of_surj H_surj))
          (ϕ := fun z => is_surj z x (inj_inverse H_func H_inj))
  · 
    
    exact B_ext_iInf (h := fun _ =>
      B_ext_imp (h₁ := B_ext_const) (h₂ :=
        B_ext_iSup (h := fun w => B_ext_inf B_ext_mem_right B_ext_const)))
  · exact inj_inverse_is_surj H_func H_inj

end inj_inverse_surj





section Ord
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹] {Γ : 𝔹}


lemma subset_of_mem_Ord {x y : bSet 𝔹} {Γ : 𝔹} (H_mem : Γ ≤ mem (x) (y)) (H_Ord : Γ ≤ Ord y) :
    Γ ≤ bSet.subset (x) (y) :=
  subset_of_mem_transitive (H_Ord.trans inf_le_right) H_mem


lemma mem_of_mem_Ord {x y z : bSet 𝔹} {Γ : 𝔹} (H_mem : Γ ≤ mem (x) (y)) (H_mem' : Γ ≤ mem (y) (z))
    (H_ord₂ : Γ ≤ Ord z) : Γ ≤ mem (x) (z) :=
  mem_of_mem_subset (subset_of_mem_Ord H_mem' H_ord₂) H_mem


lemma transitive_union {u : bSet 𝔹} {Γ : 𝔹} (Hu : Γ ≤ ⨅ z, imp (mem (z) (u)) (is_transitive z)) :
    Γ ≤ is_transitive (bv_union u) := by
  unfold is_transitive
  apply le_iInf; intro x; rw [← deduction]
  set ctx := Γ ⊓ mem (x) (bv_union u)
  have hmem : ctx ≤ mem (x) (bv_union u) := inf_le_right
  rw [mem_bv_union_iff] at hmem
  obtain ⟨y, Hy⟩ := exists_convert hmem (B_ext_inf B_ext_mem_left B_ext_mem_right)
  have Hy_u : ctx ≤ mem (y) (u) := Hy.trans inf_le_left
  have Hx_y : ctx ≤ mem (x) (y) := Hy.trans inf_le_right
  have Hy_trans : ctx ≤ is_transitive y :=
    le_trans (le_inf (inf_le_left.trans (Hu.trans (iInf_le _ y))) Hy_u) bv_imp_elim
  have Hx_sub_y : ctx ≤ bSet.subset (x) (y) :=
    le_trans (le_inf (Hy_trans.trans (iInf_le _ x)) Hx_y) bv_imp_elim
  rw [subset_unfold']
  apply le_iInf; intro w; rw [← deduction]
  rw [mem_bv_union_iff]
  apply le_iSup_of_le y
  apply le_inf
  · exact inf_le_left.trans Hy_u
  · rw [subset_unfold'] at Hx_sub_y
    exact le_trans (le_inf (inf_le_left.trans (Hx_sub_y.trans (iInf_le _ w))) inf_le_right)
      bv_imp_elim


lemma transitive_binary_inter {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y) :
    Γ ≤ is_transitive (bSet.binary_inter (x) (y)) := by
  unfold is_transitive
  apply le_iInf; intro z; rw [← deduction]
  set ctx := Γ ⊓ mem (z) (bSet.binary_inter (x) (y))
  have hmem : ctx ≤ mem (z) (bSet.binary_inter (x) (y)) := inf_le_right
  have Hz_x : ctx ≤ mem (z) (x) := (mem_binary_inter_iff.mp hmem).1
  have Hz_y : ctx ≤ mem (z) (y) := (mem_binary_inter_iff.mp hmem).2
  rw [subset_unfold']
  apply le_iInf; intro w; rw [← deduction]
  apply mem_binary_inter_iff.mpr
  constructor
  · have Hx_trans : ctx ≤ is_transitive x := inf_le_left.trans (H₁.trans inf_le_right)
    have hsub : ctx ≤ bSet.subset (z) (x) :=
      le_trans (le_inf (Hx_trans.trans (iInf_le _ z)) Hz_x) bv_imp_elim
    rw [subset_unfold'] at hsub
    exact le_trans (le_inf (inf_le_left.trans (hsub.trans (iInf_le _ w))) inf_le_right)
      bv_imp_elim
  · have Hy_trans : ctx ≤ is_transitive y := inf_le_left.trans (H₂.trans inf_le_right)
    have hsub : ctx ≤ bSet.subset (z) (y) :=
      le_trans (le_inf (Hy_trans.trans (iInf_le _ z)) Hz_y) bv_imp_elim
    rw [subset_unfold'] at hsub
    exact le_trans (le_inf (inf_le_left.trans (hsub.trans (iInf_le _ w))) inf_le_right)
      bv_imp_elim


lemma epsilon_trichotomy_binary_inter {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) :
    Γ ≤ epsilon_trichotomy (bSet.binary_inter (x) (y)) := by
  unfold epsilon_trichotomy
  apply le_iInf; intro w; rw [← deduction]
  apply le_iInf; intro z; rw [← deduction]
  set ctx := Γ ⊓ mem (w) (bSet.binary_inter (x) (y)) ⊓ mem (z) (bSet.binary_inter (x) (y))
  have hw_inter : ctx ≤ mem (w) (bSet.binary_inter (x) (y)) := inf_le_left.trans inf_le_right
  have hz_inter : ctx ≤ mem (z) (bSet.binary_inter (x) (y)) := inf_le_right
  have Hw_x : ctx ≤ mem (w) (x) := (mem_binary_inter_iff.mp hw_inter).1
  have Hz_x : ctx ≤ mem (z) (x) := (mem_binary_inter_iff.mp hz_inter).1
  exact epsilon_trichotomy_of_Ord Hw_x Hz_x (inf_le_left.trans (inf_le_left.trans H₁))


lemma epsilon_well_founded_binary_inter {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) :
    Γ ≤ epsilon_well_founded (bSet.binary_inter (x) (y)) := by
  rw [epsilon_well_founded]
  apply le_iInf; intro w; rw [← deduction, ← deduction]
  
  
  
  set ctx := Γ ⊓ bSet.subset (w) (bSet.binary_inter (x) (y)) ⊓ (bv_eq (w) (∅))ᶜ
  have Hw_sub_x : ctx ≤ bSet.subset (w) (x) :=
    subset_trans' (inf_le_left.trans inf_le_right) binary_inter_subset_left
  have Hw_ne : ctx ≤ (bv_eq (w) (∅))ᶜ := inf_le_right
  
  have Hewf : ctx ≤ epsilon_well_founded x :=
    inf_le_left.trans (inf_le_left.trans
      (le_trans H₁ (inf_le_left.trans inf_le_right)))
  
  have Hewf_w : ctx ≤ imp (bSet.subset (w) (x)) ((imp ((bv_eq (w) (∅))ᶜ) (⨆ y, mem (y) (w) ⊓ (⨅ z', imp (mem (z') (w)) ((mem (z') (y))ᶜ))))) :=
    le_trans Hewf (iInf_le _ w)
  have h1 : ctx ≤ imp ((bv_eq (w) (∅))ᶜ) (⨆ y, mem (y) (w) ⊓ (⨅ z', imp (mem (z') (w)) ((mem (z') (y))ᶜ))) :=
    le_trans (le_inf Hewf_w Hw_sub_x) bv_imp_elim
  exact le_trans (le_inf h1 Hw_ne) bv_imp_elim


lemma Ord_binary_inter {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y) :
    Γ ≤ Ord (binary_inter x y) := by
  unfold Ord epsilon_well_orders
  apply le_inf
  · apply le_inf
    · exact epsilon_trichotomy_binary_inter H₁
    · exact epsilon_well_founded_binary_inter H₁
  · exact transitive_binary_inter H₁ H₂





section compl

def compl (x y : bSet 𝔹) : bSet 𝔹 := comprehend (fun z => (mem (z) (y))ᶜ) x


lemma compl_subset {x y : bSet 𝔹} {Γ : 𝔹} : Γ ≤ bSet.subset (compl x y) (x) :=
  subset.mk_subset


lemma mem_compl_iff {x y : bSet 𝔹} {z : bSet 𝔹} {Γ : 𝔹} :
    Γ ≤ mem (z) (compl x y) ↔ (Γ ≤ mem (z) (x) ∧ Γ ≤ (mem (z) (y))ᶜ) := by
  unfold compl
  have H_congr : ∀ a b : bSet 𝔹, bv_eq (a) (b) ⊓ (mem (a) (y))ᶜ ≤ (mem (b) (y))ᶜ := by
    intro a b
    simp only [← imp_bot]; rw [← deduction]
    have h_ba : bv_eq (a) (b) ⊓ (imp (mem (a) (y)) (⊥)) ⊓ mem (b) (y) ≤ bv_eq (b) (a) := by
      rw [bv_eq_symm]; exact inf_le_left.trans inf_le_left
    have h_by : bv_eq (a) (b) ⊓ (imp (mem (a) (y)) (⊥)) ⊓ mem (b) (y) ≤ mem (b) (y) := inf_le_right
    have h_ay : bv_eq (a) (b) ⊓ (imp (mem (a) (y)) (⊥)) ⊓ mem (b) (y) ≤ mem (a) (y) :=
      bv_rw'' h_ba h_by B_ext_mem_left
    have h_nay : bv_eq (a) (b) ⊓ (imp (mem (a) (y)) (⊥)) ⊓ mem (b) (y) ≤ imp (mem (a) (y)) (⊥) :=
      inf_le_left.trans inf_le_right
    exact le_trans (le_inf h_nay h_ay) bv_imp_elim
  rw [mem_comprehend_iff₂ _ _ H_congr]
  constructor
  · intro H
    obtain ⟨w, Hw⟩ := exists_convert H (B_ext_inf B_ext_mem_left
      (B_ext_inf B_ext_bv_eq_right (B_ext_neg (h := B_ext_mem_left))))
    have Hw_mem : Γ ≤ mem (w) (x) := Hw.trans inf_le_left
    have Hw_eq : Γ ≤ bv_eq (z) (w) := Hw.trans (inf_le_right.trans inf_le_left)
    have Hw_nmem : Γ ≤ (mem (w) (y))ᶜ := Hw.trans (inf_le_right.trans inf_le_right)
    constructor
    · exact bv_rw'' (bv_symm Hw_eq) Hw_mem B_ext_mem_left
    · simp only [← imp_bot] at Hw_nmem ⊢; rw [← deduction] at Hw_nmem ⊢
      have : Γ ⊓ mem (z) (y) ≤ mem (w) (y) :=
        bv_rw'' (inf_le_left.trans Hw_eq) inf_le_right B_ext_mem_left
      exact le_trans (le_inf inf_le_left this) Hw_nmem
  · intro ⟨H_mem, H_nmem⟩
    apply le_iSup_of_le z
    exact le_inf H_mem (le_inf bv_refl H_nmem)

end compl


lemma compl_empty_of_subset {x y : bSet 𝔹} {Γ : 𝔹} (H_sub : Γ ≤ bSet.subset (x) (y)) :
    Γ ≤ bv_eq (compl x y) (∅) := by
  apply mem_ext
  · apply le_iInf; intro w; rw [← deduction]
    have hmem : Γ ⊓ mem (w) (compl x y) ≤ mem (w) (compl x y) := inf_le_right
    have ⟨Hw_x, Hw_ny⟩ := mem_compl_iff.mp hmem
    have Hw_y : Γ ⊓ mem (w) (compl x y) ≤ mem (w) (y) :=
      mem_of_mem_subset (inf_le_left.trans H_sub) Hw_x
    exact bv_exfalso (bv_absurd (mem (w) (y)) Hw_y Hw_ny)
  · apply le_iInf; intro w; rw [← deduction]
    exact bv_exfalso (bot_of_mem_empty inf_le_right)


lemma nonempty_compl_of_ne {x y : bSet 𝔹} {Γ : 𝔹} (H_ne : Γ ≤ (bv_eq (x) (y))ᶜ) :
    Γ ≤ ((bv_eq (compl x y) (∅))ᶜ) ⊔ ((bv_eq (compl y x) (∅))ᶜ) := by
  
  rw [eq_iff_subset_subset, compl_inf] at H_ne
  
  
  
  
  
  
  
  
  
  
  have compl_empty_imp_sub : ∀ (a b : bSet 𝔹) (Γ' : 𝔹),
      Γ' ≤ bv_eq (compl a b) (∅) → Γ' ≤ bSet.subset (a) (b) := by
    intro a b Γ' H
    rw [subset_unfold']
    apply le_iInf; intro z; rw [← deduction]
    
    set ctx' := Γ' ⊓ mem (z) (a)
    rw [← disjoint_compl_right_iff, disjoint_iff]
    apply le_antisymm _ bot_le
    have h1 : ctx' ⊓ (mem (z) (b))ᶜ ≤ mem (z) (compl a b) :=
      mem_compl_iff.mpr ⟨inf_le_left.trans inf_le_right, inf_le_right⟩
    have h2 : ctx' ⊓ (mem (z) (b))ᶜ ≤ bv_eq (compl a b) (∅) := inf_le_left.trans (inf_le_left.trans H)
    exact bv_exfalso (bot_of_mem_empty (bv_rw'' h2 h1 B_ext_mem_right))
  
  have h_left : (bSet.subset (x) (y))ᶜ ⊓ Γ ≤ (bv_eq (compl x y) (∅))ᶜ ⊔ (bv_eq (compl y x) (∅))ᶜ := by
    apply bv_or_left
    
    conv_rhs => rw [← imp_bot]
    rw [← deduction]
    
    have hce : (bSet.subset (x) (y))ᶜ ⊓ Γ ⊓ bv_eq (compl x y) (∅) ≤ bv_eq (compl x y) (∅) := inf_le_right
    have hsub := compl_empty_imp_sub x y _ hce
    have hn : (bSet.subset (x) (y))ᶜ ⊓ Γ ⊓ bv_eq (compl x y) (∅) ≤ (bSet.subset (x) (y))ᶜ := inf_le_left.trans inf_le_left
    exact bv_absurd (bSet.subset (x) (y)) hsub hn
  have h_right : (bSet.subset (y) (x))ᶜ ⊓ Γ ≤ (bv_eq (compl x y) (∅))ᶜ ⊔ (bv_eq (compl y x) (∅))ᶜ := by
    apply bv_or_right
    conv_rhs => rw [← imp_bot]
    rw [← deduction]
    have hce : (bSet.subset (y) (x))ᶜ ⊓ Γ ⊓ bv_eq (compl y x) (∅) ≤ bv_eq (compl y x) (∅) := inf_le_right
    have hsub := compl_empty_imp_sub y x _ hce
    have hn : (bSet.subset (y) (x))ᶜ ⊓ Γ ⊓ bv_eq (compl y x) (∅) ≤ (bSet.subset (y) (x))ᶜ := inf_le_left.trans inf_le_left
    exact bv_absurd (bSet.subset (y) (x)) hsub hn
  exact le_trans (le_inf H_ne le_rfl) (bv_or_elim_left h_left h_right)

lemma Ord.lt_of_ne_and_le {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y)
    (H_ne : Γ ≤ (bv_eq (x) (y))ᶜ) (H_le : Γ ≤ bSet.subset (x) (y)) : Γ ≤ mem (x) (y) := by
  
  
  have H_cxy := compl_empty_of_subset H_le
  have H_compl_ne : Γ ≤ (bv_eq (compl y x) (∅))ᶜ := by
    have H_both := nonempty_compl_of_ne H_ne
    have h1 : (bv_eq (compl x y) (∅))ᶜ ⊓ Γ ≤ (bv_eq (compl y x) (∅))ᶜ :=
      bv_exfalso (bv_absurd _ (inf_le_right.trans H_cxy) inf_le_left)
    have h2 : (bv_eq (compl y x) (∅))ᶜ ⊓ Γ ≤ (bv_eq (compl y x) (∅))ᶜ := inf_le_left
    exact le_trans (le_inf H_both le_rfl) (bv_or_elim_left h1 h2)
  
  have H_reg := bSet_axiom_of_regularity (compl y x) H_compl_ne
  
  have H_Bext : B_ext (fun u : bSet 𝔹 =>
      mem (u) (compl y x) ⊓ (⨅ z', imp (mem (z') (compl y x)) ((mem (z') (u))ᶜ))) := by
    apply B_ext_inf B_ext_mem_left
    apply B_ext_iInf; intro z'
    simp only [← imp_bot]
    exact B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const))
  obtain ⟨u, Hu⟩ := exists_convert H_reg H_Bext
  
  have Hu_mem : Γ ≤ mem (u) (compl y x) := Hu.trans inf_le_left
  have Hu_min : Γ ≤ ⨅ z', imp (mem (z') (compl y x)) ((mem (z') (u))ᶜ) := Hu.trans inf_le_right
  
  have ⟨Hu_y, Hu_nx⟩ := mem_compl_iff.mp Hu_mem
  
  
  have Hx_sub_u : Γ ≤ bSet.subset (x) (u) := by
    rw [subset_unfold']
    apply le_iInf; intro a; rw [← deduction]
    set ctx := Γ ⊓ mem (a) (x)
    have Ha_x : ctx ≤ mem (a) (x) := inf_le_right
    have Ha_y : ctx ≤ mem (a) (y) := mem_of_mem_subset (inf_le_left.trans H_le) Ha_x
    
    have H_tri := epsilon_trichotomy_of_Ord Ha_y (inf_le_left.trans Hu_y)
                    (inf_le_left.trans H₂)
    
    
    have hcase1 : (bv_eq (a) (u)) ⊓ ctx ≤ mem (a) (u) := by
      have heq : (bv_eq (a) (u)) ⊓ ctx ≤ bv_eq (a) (u) := inf_le_left
      have ha_x : (bv_eq (a) (u)) ⊓ ctx ≤ mem (a) (x) := inf_le_right.trans Ha_x
      
      have hu_x : (bv_eq (a) (u)) ⊓ ctx ≤ mem (u) (x) :=
        bv_rw'' heq ha_x B_ext_mem_left
      exact bv_exfalso (bv_absurd (mem (u) (x)) hu_x (inf_le_right.trans (inf_le_left.trans Hu_nx)))
    
    have hcase2 : (mem (a) (u)) ⊓ ctx ≤ mem (a) (u) := inf_le_left
    
    have hcase3 : (mem (u) (a)) ⊓ ctx ≤ mem (a) (u) := by
      have Hua : (mem (u) (a)) ⊓ ctx ≤ mem (u) (a) := inf_le_left
      have ha_x2 : (mem (u) (a)) ⊓ ctx ≤ mem (a) (x) := inf_le_right.trans Ha_x
      
      have hu_x : (mem (u) (a)) ⊓ ctx ≤ mem (u) (x) :=
        mem_of_mem_Ord Hua ha_x2 (inf_le_right.trans (inf_le_left.trans H₁))
      exact bv_exfalso (bv_absurd (mem (u) (x)) hu_x (inf_le_right.trans (inf_le_left.trans Hu_nx)))
    
    have h12 : (bv_eq (a) (u) ⊔ mem (a) (u)) ⊓ ctx ≤ mem (a) (u) := bv_or_elim_left hcase1 hcase2
    have hfinal := bv_or_elim_left h12 hcase3
    
    exact le_trans (le_inf H_tri le_rfl) hfinal
  
  have Hu_sub_x : Γ ≤ bSet.subset (u) (x) := by
    rw [subset_unfold']
    apply le_iInf; intro a; rw [← deduction]
    set ctx := Γ ⊓ mem (a) (u)
    have Ha_u : ctx ≤ mem (a) (u) := inf_le_right
    
    
    rw [← disjoint_compl_right_iff, disjoint_iff]
    apply le_antisymm _ bot_le
    
    
    
    have Ha_y : ctx ⊓ (mem (a) (x))ᶜ ≤ mem (a) (y) := by
      have hu_y : ctx ⊓ (mem (a) (x))ᶜ ≤ mem (u) (y) := inf_le_left.trans (inf_le_left.trans Hu_y)
      have ha_u : ctx ⊓ (mem (a) (x))ᶜ ≤ mem (a) (u) := inf_le_left.trans Ha_u
      exact mem_of_mem_Ord ha_u hu_y (inf_le_left.trans (inf_le_left.trans H₂))
    have Ha_compl : ctx ⊓ (mem (a) (x))ᶜ ≤ mem (a) (compl y x) :=
      mem_compl_iff.mpr ⟨Ha_y, inf_le_right⟩
    
    have Ha_nu : ctx ⊓ (mem (a) (x))ᶜ ≤ (mem (a) (u))ᶜ := by
      
      have h1 : ctx ⊓ (mem (a) (x))ᶜ ≤ ctx := inf_le_left
      have h2 : ctx ≤ ⨅ z', imp (mem (z') (compl y x)) ((mem (z') (u))ᶜ) :=
        inf_le_left.trans Hu_min
      have h3 : ctx ⊓ (mem (a) (x))ᶜ ≤ imp (mem (a) (compl y x)) ((mem (a) (u))ᶜ) :=
        (h1.trans h2).trans (iInf_le _ a)
      exact le_trans (le_inf h3 Ha_compl) bv_imp_elim
    exact bv_absurd (mem (a) (u)) (inf_le_left.trans Ha_u) Ha_nu
  
  have H_eq : Γ ≤ bv_eq (x) (u) := by
    rw [eq_iff_subset_subset]
    exact le_inf Hx_sub_u Hu_sub_x
  exact bv_rw'' (bv_symm H_eq) Hu_y B_ext_mem_left


lemma Ord.le_or_le {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y) :
    Γ ≤ bSet.subset (x) (y) ⊔ bSet.subset (y) (x) := by
  
  
  set w := bSet.binary_inter (x) (y)
  have w_Ord : Γ ≤ Ord w := Ord_binary_inter H₁ H₂
  
  have hdiag : Γ ≤ bv_eq (w) (x) ⊔ bv_eq (w) (y) := by
    
    rw [← disjoint_compl_right_iff, disjoint_iff]
    apply le_antisymm _ bot_le
    
    set ctx := Γ ⊓ (bv_eq (w) (x) ⊔ bv_eq (w) (y))ᶜ
    
    have hne_x : ctx ≤ (bv_eq (w) (x))ᶜ := inf_le_right.trans (compl_le_compl le_sup_left)
    
    have hne_y : ctx ≤ (bv_eq (w) (y))ᶜ := inf_le_right.trans (compl_le_compl le_sup_right)
    
    have hw_x : ctx ≤ mem (w) (x) :=
      Ord.lt_of_ne_and_le (inf_le_left.trans w_Ord) (inf_le_left.trans H₁)
        hne_x (inf_le_left.trans binary_inter_subset_left)
    
    have hw_y : ctx ≤ mem (w) (y) :=
      Ord.lt_of_ne_and_le (inf_le_left.trans w_Ord) (inf_le_left.trans H₂)
        hne_y (inf_le_left.trans binary_inter_subset_right)
    
    exact bot_of_mem_self' (mem_binary_inter_iff.mpr ⟨hw_x, hw_y⟩)
  
  have h1 : bv_eq (w) (x) ⊓ Γ ≤ bSet.subset (x) (y) ⊔ bSet.subset (y) (x) := by
    apply bv_or_left
    
    have hw_sub : bv_eq (w) (x) ⊓ Γ ≤ bSet.subset (w) (y) := inf_le_right.trans binary_inter_subset_right
    exact bv_rw'' (ϕ := fun v => bSet.subset (v) (y)) inf_le_left hw_sub B_ext_subset_left
  have h2 : bv_eq (w) (y) ⊓ Γ ≤ bSet.subset (x) (y) ⊔ bSet.subset (y) (x) := by
    apply bv_or_right
    
    have hw_sub : bv_eq (w) (y) ⊓ Γ ≤ bSet.subset (w) (x) := inf_le_right.trans binary_inter_subset_left
    exact bv_rw'' (ϕ := fun v => bSet.subset (v) (x)) inf_le_left hw_sub B_ext_subset_left
  exact le_trans (le_inf hdiag le_rfl) (bv_or_elim_left h1 h2)


lemma Ord.trichotomy {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y) :
    Γ ≤ bv_eq (x) (y) ⊔ mem (x) (y) ⊔ mem (y) (x) := by
  have h_lor := Ord.le_or_le H₁ H₂
  
  have hL : (bSet.subset (x) (y)) ⊓ Γ ≤ bv_eq (x) (y) ⊔ mem (x) (y) ⊔ mem (y) (x) := by
    set ctx := bSet.subset (x) (y) ⊓ Γ
    have h_eq : (bv_eq (x) (y)) ⊓ ctx ≤ bv_eq (x) (y) ⊔ mem (x) (y) ⊔ mem (y) (x) :=
      le_sup_of_le_left (le_sup_of_le_left inf_le_left)
    have h_ne : (bv_eq (x) (y))ᶜ ⊓ ctx ≤ bv_eq (x) (y) ⊔ mem (x) (y) ⊔ mem (y) (x) :=
      le_sup_of_le_left (le_sup_of_le_right
        (Ord.lt_of_ne_and_le (inf_le_right.trans (inf_le_right.trans H₁))
          (inf_le_right.trans (inf_le_right.trans H₂))
          inf_le_left (inf_le_right.trans inf_le_left)))
    calc ctx = (bv_eq (x) (y) ⊔ (bv_eq (x) (y))ᶜ) ⊓ ctx := by rw [sup_compl_eq_top, top_inf_eq]
         _ = (bv_eq (x) (y)) ⊓ ctx ⊔ (bv_eq (x) (y))ᶜ ⊓ ctx := by rw [inf_sup_right]
         _ ≤ _ := sup_le h_eq h_ne
  have hR : (bSet.subset (y) (x)) ⊓ Γ ≤ bv_eq (x) (y) ⊔ mem (x) (y) ⊔ mem (y) (x) := by
    set ctx := bSet.subset (y) (x) ⊓ Γ
    have h_eq : (bv_eq (x) (y)) ⊓ ctx ≤ bv_eq (x) (y) ⊔ mem (x) (y) ⊔ mem (y) (x) :=
      le_sup_of_le_left (le_sup_of_le_left inf_le_left)
    have h_ne : (bv_eq (x) (y))ᶜ ⊓ ctx ≤ bv_eq (x) (y) ⊔ mem (x) (y) ⊔ mem (y) (x) := by
      
      apply le_sup_of_le_right
      have hne_yx : (bv_eq (x) (y))ᶜ ⊓ ctx ≤ (bv_eq (y) (x))ᶜ := by
        
        conv_rhs => rw [← imp_bot]
        rw [← deduction]
        exact bv_absurd (bv_eq (x) (y)) (bv_symm inf_le_right) (inf_le_left.trans inf_le_left)
      exact Ord.lt_of_ne_and_le (inf_le_right.trans (inf_le_right.trans H₂))
        (inf_le_right.trans (inf_le_right.trans H₁))
        hne_yx (inf_le_right.trans inf_le_left)
    calc ctx = (bv_eq (x) (y) ⊔ (bv_eq (x) (y))ᶜ) ⊓ ctx := by rw [sup_compl_eq_top, top_inf_eq]
         _ = (bv_eq (x) (y)) ⊓ ctx ⊔ (bv_eq (x) (y))ᶜ ⊓ ctx := by rw [inf_sup_right]
         _ ≤ _ := sup_le h_eq h_ne
  exact le_trans (le_inf h_lor le_rfl) (bv_or_elim_left hL hR)


lemma Ord.eq_iff_not_mem {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y) :
    Γ ≤ bv_eq (x) (y) ↔ (Γ ≤ (mem (x) (y))ᶜ ∧ Γ ≤ (mem (y) (x))ᶜ) := by
  constructor
  · 
    intro H
    constructor
    · 
      conv_rhs => rw [← imp_bot]
      rw [← deduction]
      
      exact bot_of_mem_self' (bv_rw'' (ϕ := fun v => mem (v) (y))
        (inf_le_left.trans H) inf_le_right B_ext_mem_left)
    · conv_rhs => rw [← imp_bot]
      rw [← deduction]
      
      exact bot_of_mem_self' (bv_rw'' (ϕ := fun v => mem (v) (x))
        (inf_le_left.trans (bv_symm H)) inf_le_right B_ext_mem_left)
  · 
    intro ⟨H₁', H₂'⟩
    have H_tri := Ord.trichotomy H₁ H₂
    
    
    have h1 : (bv_eq (x) (y)) ⊓ Γ ≤ bv_eq (x) (y) := inf_le_left
    have h2 : (mem (x) (y)) ⊓ Γ ≤ bv_eq (x) (y) :=
      bv_exfalso (bv_absurd (mem (x) (y)) inf_le_left (inf_le_right.trans H₁'))
    have h3 : (mem (y) (x)) ⊓ Γ ≤ bv_eq (x) (y) :=
      bv_exfalso (bv_absurd (mem (y) (x)) inf_le_left (inf_le_right.trans H₂'))
    exact le_trans (le_inf H_tri le_rfl) (bv_or_elim_left (bv_or_elim_left h1 h2) h3)


lemma Ord.eq_of_not_mem {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y)
    (H_nmem₁ : Γ ≤ (mem (x) (y))ᶜ) (H_nmem₂ : Γ ≤ (mem (y) (x))ᶜ) : Γ ≤ bv_eq (x) (y) := by
  rw [Ord.eq_iff_not_mem H₁ H₂]; exact ⟨H_nmem₁, H_nmem₂⟩


lemma eq_iff_not_mem_of_Ord {x y z : bSet 𝔹} {Γ : 𝔹} (H_mem₁ : Γ ≤ mem (x) (z)) (H_mem₂ : Γ ≤ mem (y) (z))
    (H_ord : Γ ≤ Ord z) : Γ ≤ bv_eq (x) (y) ↔ (Γ ≤ (mem (x) (y))ᶜ ∧ Γ ≤ (mem (y) (x))ᶜ) :=
  Ord.eq_iff_not_mem (Ord_of_mem_Ord H_mem₁ H_ord) (Ord_of_mem_Ord H_mem₂ H_ord)


lemma Ord.le_iff_lt_or_eq {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y) :
    Γ ≤ bSet.subset (x) (y) ↔ (Γ ≤ mem (x) (y) ⊔ bv_eq (x) (y)) := by
  constructor
  · 
    intro H
    have h_eq : (bv_eq (x) (y)) ⊓ Γ ≤ mem (x) (y) ⊔ bv_eq (x) (y) := le_sup_of_le_right inf_le_left
    have h_ne : (bv_eq (x) (y))ᶜ ⊓ Γ ≤ mem (x) (y) ⊔ bv_eq (x) (y) :=
      le_sup_of_le_left (Ord.lt_of_ne_and_le (inf_le_right.trans H₁) (inf_le_right.trans H₂)
        inf_le_left (inf_le_right.trans H))
    calc Γ = (bv_eq (x) (y) ⊔ (bv_eq (x) (y))ᶜ) ⊓ Γ := by rw [sup_compl_eq_top, top_inf_eq]
         _ = (bv_eq (x) (y)) ⊓ Γ ⊔ (bv_eq (x) (y))ᶜ ⊓ Γ := by rw [inf_sup_right]
         _ ≤ _ := sup_le h_eq h_ne
  · 
    intro H
    have h1 : (mem (x) (y)) ⊓ Γ ≤ bSet.subset (x) (y) := subset_of_mem_Ord inf_le_left (inf_le_right.trans H₂)
    have h2 : (bv_eq (x) (y)) ⊓ Γ ≤ bSet.subset (x) (y) :=
      
      bv_rw'' (ϕ := fun v => bSet.subset (x) (v)) inf_le_left (inf_le_right.trans subset_self)
        B_ext_subset_right
    exact le_trans (le_inf H le_rfl) (bv_or_elim_left h1 h2)


lemma Ord.lt_of_not_le {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y) :
    Γ ≤ (bSet.subset (x) (y))ᶜ → Γ ≤ mem (y) (x) := by
  intro H_not_le
  
  
  have H_tri := Ord.trichotomy H₁ H₂
  
  have h1 : (bv_eq (x) (y)) ⊓ Γ ≤ mem (y) (x) := by
    have hsub : (bv_eq (x) (y)) ⊓ Γ ≤ bSet.subset (x) (y) :=
      bv_rw'' (ϕ := fun v => bSet.subset (x) (v)) inf_le_left (inf_le_right.trans subset_self)
        B_ext_subset_right
    exact bv_exfalso (bv_absurd _ hsub (inf_le_right.trans H_not_le))
  
  have h2 : (mem (x) (y)) ⊓ Γ ≤ mem (y) (x) := by
    have hsub : (mem (x) (y)) ⊓ Γ ≤ bSet.subset (x) (y) :=
      subset_of_mem_Ord inf_le_left (inf_le_right.trans H₂)
    exact bv_exfalso (bv_absurd _ hsub (inf_le_right.trans H_not_le))
  
  have h3 : (mem (y) (x)) ⊓ Γ ≤ mem (y) (x) := inf_le_left
  exact le_trans (le_inf H_tri le_rfl) (bv_or_elim_left (bv_or_elim_left h1 h2) h3)


lemma Ord.resolve_lt {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y) :
    Γ ≤ (mem (x) (y))ᶜ → Γ ≤ mem (y) (x) ⊔ bv_eq (y) (x) := by
  intro H_not_mem
  
  
  have H_tri := Ord.trichotomy H₁ H₂
  have h1 : (bv_eq (x) (y)) ⊓ Γ ≤ mem (y) (x) ⊔ bv_eq (y) (x) :=
    le_sup_of_le_right (bv_symm inf_le_left)
  have h2 : (mem (x) (y)) ⊓ Γ ≤ mem (y) (x) ⊔ bv_eq (y) (x) :=
    bv_exfalso (bv_absurd (mem (x) (y)) inf_le_left (inf_le_right.trans H_not_mem))
  have h3 : (mem (y) (x)) ⊓ Γ ≤ mem (y) (x) ⊔ bv_eq (y) (x) := le_sup_of_le_left inf_le_left
  exact le_trans (le_inf H_tri le_rfl) (bv_or_elim_left (bv_or_elim_left h1 h2) h3)


lemma epsilon_trichotomy_of_sub_Ord {Γ : 𝔹} (u : bSet 𝔹)
    (H_ord : Γ ≤ ⨅ x, imp (mem (x) (u)) (Ord x)) :
    Γ ≤ (⨅ y, imp (mem (y) (u)) ((⨅ z, imp (mem (z) (u)) ((bv_eq (y) (z) ⊔ mem (y) (z) ⊔ mem (z) (y)))))) := by
  apply le_iInf; intro y; rw [← deduction]
  apply le_iInf; intro z; rw [← deduction]
  
  
  have H₁ : Γ ⊓ mem (y) (u) ⊓ mem (z) (u) ≤ Ord y :=
    le_trans (le_inf
      (inf_le_left.trans (inf_le_left.trans (H_ord.trans (iInf_le _ y))))
      (inf_le_left.trans inf_le_right)) bv_imp_elim
  have H₂ : Γ ⊓ mem (y) (u) ⊓ mem (z) (u) ≤ Ord z :=
    le_trans (le_inf
      (inf_le_left.trans (inf_le_left.trans (H_ord.trans (iInf_le _ z))))
      inf_le_right) bv_imp_elim
  exact Ord.trichotomy H₁ H₂


lemma epsilon_wf_of_sub_Ord {Γ : 𝔹} (u : bSet 𝔹) :
    Γ ≤ (⨅ x, imp (bSet.subset (x) (u)) ((imp ((bv_eq (x) (∅))ᶜ) (⨆ y, mem (y) (x) ⊓ (⨅ z', imp (mem (z') (x)) ((mem (z') (y))ᶜ)))))) := by
  apply le_iInf; intro x; rw [← deduction, ← deduction]
  exact bSet_axiom_of_regularity x inf_le_right


def exists_two (η : bSet 𝔹) : 𝔹 :=
  (⨅ x, imp (mem (x) (η)) (⨆ z, mem (z) (η) ⊓ (mem (x) (z) ⊔ mem (z) (x))))


@[simp]  lemma B_ext_exists_two : B_ext (exists_two : bSet 𝔹 → 𝔹) := by
  unfold B_ext exists_two
  exact B_ext_iInf (h := fun x =>
    B_ext_imp (h₁ := B_ext_mem_right) (h₂ :=
      B_ext_iSup (h := fun z => B_ext_inf B_ext_mem_right B_ext_const)))


lemma one_mem_of_not_zero_and_not_one {η : bSet 𝔹} {Γ : 𝔹} (H_ord : Γ ≤ Ord η)
    (H_not_zero : Γ ≤ (bv_eq (η) (0))ᶜ) (H_not_one : Γ ≤ (bv_eq (η) (1))ᶜ) : Γ ≤ mem (1) (η) := by
  have H_tri := Ord.trichotomy H_ord Ord_one
  have h_ne1 : Γ ≤ (bv_eq (η) (1))ᶜ := H_not_one
  have h_nmem1 : Γ ≤ (mem (η) ((1 : bSet 𝔹)))ᶜ := by
    simp only [← imp_bot]; rw [← deduction]
    have heq0 := eq_zero_of_mem_one (Γ := Γ ⊓ mem (η) (1)) inf_le_right
    exact bv_absurd _ heq0 (inf_le_left.trans H_not_zero)
  
  
  have h1 : bv_eq (η) (1) ⊓ Γ ≤ mem (1) (η) :=
    bv_exfalso (bv_absurd _ inf_le_left (inf_le_right.trans h_ne1))
  
  have h2 : mem (η) (1) ⊓ Γ ≤ mem (1) (η) :=
    bv_exfalso (bv_absurd _ inf_le_left (inf_le_right.trans h_nmem1))
  
  
  have h12 : (bv_eq (η) (1) ⊔ mem (η) (1)) ⊓ Γ ≤ mem (1) (η) := bv_or_elim_left h1 h2
  
  have h3 : mem (1) (η) ⊓ Γ ≤ mem (1) (η) := inf_le_left
  
  
  exact le_trans (le_inf H_tri le_rfl) (bv_or_elim_left h12 h3)


lemma exists_two_iff {η : bSet 𝔹} {Γ : 𝔹} (H_ord : Γ ≤ Ord η) :
    Γ ≤ exists_two η ↔ Γ ≤ (bv_eq (η) (1))ᶜ := by
  constructor
  · 
    intro H
    simp only [← imp_bot]; rw [← deduction]
    
    
    have h01 : Γ ⊓ bv_eq (η) (1) ≤ mem ((0 : bSet 𝔹)) (η) :=
      bv_rw'' (ϕ := fun v => mem ((0 : bSet 𝔹)) (v)) (bv_symm inf_le_right) zero_mem_one B_ext_mem_right
    unfold exists_two at H
    have h_spec : Γ ⊓ bv_eq (η) (1) ≤ ⨆ z, mem (z) (η) ⊓ (mem ((0 : bSet 𝔹)) (z) ⊔ mem (z) (0)) :=
      le_trans (le_inf (inf_le_left.trans (H.trans (iInf_le _ 0))) h01) bv_imp_elim
    obtain ⟨w, Hw⟩ := exists_convert h_spec
      (B_ext_inf B_ext_mem_left (B_ext_sup (h₁ := B_ext_mem_right) (h₂ := B_ext_mem_left)))
    have Hw_η : Γ ⊓ bv_eq (η) (1) ≤ mem (w) (η) := Hw.trans inf_le_left
    have Hw_or : Γ ⊓ bv_eq (η) (1) ≤ mem ((0 : bSet 𝔹)) (w) ⊔ mem (w) (0) := Hw.trans inf_le_right
    
    have Hw_eq0 : Γ ⊓ bv_eq (η) (1) ≤ bv_eq (w) (0) :=
      eq_zero_of_mem_one (bv_rw'' (ϕ := fun v => mem (w) (v)) inf_le_right Hw_η B_ext_mem_right)
    
    have hc1 : mem ((0 : bSet 𝔹)) (w) ⊓ (Γ ⊓ bv_eq (η) (1)) ≤ ⊥ :=
      bot_of_mem_self' (bv_rw'' (ϕ := fun v => mem ((0 : bSet 𝔹)) (v))
        (inf_le_right.trans Hw_eq0) inf_le_left B_ext_mem_right)
    
    have hc2 : mem (w) ((0 : bSet 𝔹)) ⊓ (Γ ⊓ bv_eq (η) (1)) ≤ ⊥ :=
      bv_exfalso (bot_of_mem_empty (bv_rw'' (ϕ := fun v => mem (w) (v))
        zero_eq_empty inf_le_left B_ext_mem_right))
    exact le_trans (le_inf Hw_or le_rfl) (bv_or_elim_left hc1 hc2)
  · 
    intro H_ne1
    unfold exists_two
    
    have h_zero : (bv_eq (η) (0)) ⊓ Γ ≤ ⨅ x, imp (mem (x) (η)) (⨆ z, mem (z) (η) ⊓ (mem (x) (z) ⊔ mem (z) (x))) := by
      
      apply bv_rw' (H := inf_le_left) (h_congr := B_ext_exists_two)
      apply bv_rw' (H := zero_eq_empty) (h_congr := B_ext_exists_two)
      exact forall_empty
    have h_nonzero : (bv_eq (η) (0))ᶜ ⊓ Γ ≤ ⨅ x, imp (mem (x) (η)) (⨆ z, mem (z) (η) ⊓ (mem (x) (z) ⊔ mem (z) (x))) := by
      have H_ord' : (bv_eq (η) (0))ᶜ ⊓ Γ ≤ Ord η := inf_le_right.trans H_ord
      have H_ne0 : (bv_eq (η) (0))ᶜ ⊓ Γ ≤ (bv_eq (η) (0))ᶜ := inf_le_left
      have H_ne1' : (bv_eq (η) (0))ᶜ ⊓ Γ ≤ (bv_eq (η) (1))ᶜ := inf_le_right.trans H_ne1
      have h1_mem : (bv_eq (η) (0))ᶜ ⊓ Γ ≤ mem ((1 : bSet 𝔹)) (η) :=
        one_mem_of_not_zero_and_not_one H_ord' H_ne0 H_ne1'
      apply le_iInf; intro z; rw [← deduction]
      
      set ctx := (bv_eq (η) (0))ᶜ ⊓ Γ ⊓ mem (z) (η)
      have Hz_η : ctx ≤ mem (z) (η) := inf_le_right
      have h1_η : ctx ≤ mem ((1 : bSet 𝔹)) (η) := inf_le_left.trans h1_mem
      have Hz_ord : ctx ≤ Ord z := Ord_of_mem_Ord Hz_η (inf_le_left.trans H_ord')
      
      have H_tri := Ord.trichotomy Hz_ord (inf_le_left.trans (inf_le_right.trans Ord_one))
      
      have hcase1 : (bv_eq (z) (1)) ⊓ ctx ≤ ⨆ w, mem (w) (η) ⊓ (mem (z) (w) ⊔ mem (w) (z)) := by
        apply le_iSup_of_le 0
        apply le_inf
        · 
          exact mem_of_mem_Ord
            (bv_rw'' (ϕ := fun v => mem ((0 : bSet 𝔹)) (v)) (bv_symm inf_le_left)
              zero_mem_one B_ext_mem_right)
            (inf_le_right.trans Hz_η)
            (inf_le_right.trans (inf_le_left.trans H_ord'))
        · 
          exact bv_or_right (bv_rw'' (ϕ := fun v => mem ((0 : bSet 𝔹)) (v))
            (bv_symm inf_le_left) zero_mem_one B_ext_mem_right)
      
      have hcase2 : (mem (z) (1)) ⊓ ctx ≤ ⨆ w, mem (w) (η) ⊓ (mem (z) (w) ⊔ mem (w) (z)) := by
        apply le_iSup_of_le 1
        exact le_inf (inf_le_right.trans h1_η) (bv_or_left inf_le_left)
      
      have hcase3 : (mem ((1 : bSet 𝔹)) (z)) ⊓ ctx ≤ ⨆ w, mem (w) (η) ⊓ (mem (z) (w) ⊔ mem (w) (z)) := by
        apply le_iSup_of_le 1
        exact le_inf (inf_le_right.trans h1_η) (bv_or_right inf_le_left)
      exact le_trans (le_inf H_tri le_rfl)
        (bv_or_elim_left (bv_or_elim_left hcase1 hcase2) hcase3)
    
    calc Γ = (bv_eq (η) (0) ⊔ (bv_eq (η) (0))ᶜ) ⊓ Γ := by rw [sup_compl_eq_top, top_inf_eq]
         _ = (bv_eq (η) (0)) ⊓ Γ ⊔ (bv_eq (η) (0))ᶜ ⊓ Γ := by rw [inf_sup_right]
         _ ≤ _ := sup_le h_zero h_nonzero

end Ord





section eps_iso
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]


abbrev strong_eps_hom (x y f : bSet 𝔹) : 𝔹 :=
  ⨅ z₁, imp (mem (z₁) (x)) (⨅ z₂, imp (mem (z₂) (x)) (⨅ w₁, imp (mem (w₁) (y)) (⨅ w₂, imp (mem (w₂) (y)) ((imp (mem (pair z₁ w₁) (f)) ((imp (mem (pair z₂ w₂) (f)) ((biimp (mem (z₁) (z₂)) (mem (w₁) (w₂)))))))))))


lemma strong_eps_hom_iff {x y f : bSet 𝔹} {Γ : 𝔹} :
    Γ ≤ strong_eps_hom x y f ↔
    ∀ {Γ'} (_H_le : Γ' ≤ Γ), ∀ z₁ (_Hz₁_mem : Γ' ≤ mem (z₁) (x)) (z₂) (_Hz₂_mem : Γ' ≤ mem (z₂) (x))
      (w₁) (_Hw₁_mem : Γ' ≤ mem (w₁) (y)) (w₂) (_Hw₂_mem : Γ' ≤ mem (w₂) (y))
      (_Hpr₁_mem : Γ' ≤ mem (pair z₁ w₁) (f)) (_Hpr₂_mem : Γ' ≤ mem (pair z₂ w₂) (f)),
      Γ' ≤ mem (z₁) (z₂) ↔ Γ' ≤ mem (w₁) (w₂) := by
  constructor
  · 
    intro H Γ' H_le z₁ Hz₁ z₂ Hz₂ w₁ Hw₁ w₂ Hw₂ Hpr₁ Hpr₂
    
    have H' := le_trans H_le H
    have h1 := le_trans H' (iInf_le _ z₁)
    have h2 := le_trans (le_inf h1 Hz₁) bv_imp_elim
    have h3 := le_trans h2 (iInf_le _ z₂)
    have h4 := le_trans (le_inf h3 Hz₂) bv_imp_elim
    have h5 := le_trans h4 (iInf_le _ w₁)
    have h6 := le_trans (le_inf h5 Hw₁) bv_imp_elim
    have h7 := le_trans h6 (iInf_le _ w₂)
    have h8 := le_trans (le_inf h7 Hw₂) bv_imp_elim
    have h9 := le_trans (le_inf h8 Hpr₁) bv_imp_elim
    have h10 := le_trans (le_inf h9 Hpr₂) bv_imp_elim
    rw [bv_biimp_iff] at h10
    exact h10 le_rfl
  · 
    intro H
    unfold strong_eps_hom
    apply le_iInf; intro z₁; rw [← deduction]
    apply le_iInf; intro z₂; rw [← deduction]
    apply le_iInf; intro w₁; rw [← deduction]
    apply le_iInf; intro w₂; rw [← deduction, ← deduction, ← deduction]
    
    
    rw [bv_biimp_iff]
    intro Γ'' H_Γ''
    apply H
    · 
      exact H_Γ''.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
        (inf_le_left.trans (inf_le_left.trans inf_le_left)))))
    · 
      exact H_Γ''.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
        (inf_le_left.trans (inf_le_left.trans inf_le_right)))))
    · 
      exact H_Γ''.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
        (inf_le_left.trans inf_le_right))))
    · 
      exact H_Γ''.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    · 
      exact H_Γ''.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    · 
      exact H_Γ''.trans (inf_le_left.trans inf_le_right)
    · 
      exact H_Γ''.trans inf_le_right


lemma strong_eps_hom_unfold {x y f : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ strong_eps_hom x y f) :
    ∀ z₁ (Hz₁_mem : Γ ≤ mem (z₁) (x)) (z₂) (Hz₂_mem : Γ ≤ mem (z₂) (x))
      (w₁) (Hw₁_mem : Γ ≤ mem (w₁) (y)) (w₂) (Hw₂_mem : Γ ≤ mem (w₂) (y))
      (Hpr₁_mem : Γ ≤ mem (pair z₁ w₁) (f)) (Hpr₂_mem : Γ ≤ mem (pair z₂ w₂) (f)),
      Γ ≤ mem (z₁) (z₂) ↔ Γ ≤ mem (w₁) (w₂) :=
    fun z₁ Hz₁ z₂ Hz₂ w₁ Hw₁ w₂ Hw₂ Hpr₁ Hpr₂ => by
  
  
  have h1 := le_trans H (iInf_le _ z₁)
  have h2 := le_trans (le_inf h1 Hz₁) bv_imp_elim
  have h3 := le_trans h2 (iInf_le _ z₂)
  have h4 := le_trans (le_inf h3 Hz₂) bv_imp_elim
  have h5 := le_trans h4 (iInf_le _ w₁)
  have h6 := le_trans (le_inf h5 Hw₁) bv_imp_elim
  have h7 := le_trans h6 (iInf_le _ w₂)
  have h8 := le_trans (le_inf h7 Hw₂) bv_imp_elim
  have h9 := le_trans (le_inf h8 Hpr₁) bv_imp_elim
  have h10 := le_trans (le_inf h9 Hpr₂) bv_imp_elim
  rw [bv_biimp_iff] at h10
  exact h10 le_rfl


def eps_iso (x y f : bSet 𝔹) : 𝔹 :=
  is_function x y f ⊓ (strong_eps_hom x y f) ⊓ is_surj x y f


lemma is_surj_of_eps_iso {x y f : bSet 𝔹} {Γ : 𝔹} (H_eps_iso : Γ ≤ eps_iso x y f) :
    Γ ≤ is_surj x y f :=
  le_trans H_eps_iso inf_le_right


lemma is_function_of_eps_iso {x y f : bSet 𝔹} {Γ : 𝔹} (H_eps_iso : Γ ≤ eps_iso x y f) :
    Γ ≤ is_function x y f :=
  le_trans H_eps_iso (inf_le_left.trans inf_le_left)


lemma strong_eps_hom_of_eps_iso {x y f : bSet 𝔹} {Γ : 𝔹} (H_eps_iso : Γ ≤ eps_iso x y f) :
    Γ ≤ strong_eps_hom x y f :=
  le_trans H_eps_iso (inf_le_left.trans inf_le_right)


lemma eps_iso_mem {x y f z₁ z₂ : bSet 𝔹} {Γ : 𝔹} (H₂ : Γ ≤ eps_iso x y f)
    (H_mem : Γ ≤ mem (z₁) (x)) (H_mem' : Γ ≤ mem (z₂) (x)) (H_mem'' : Γ ≤ mem (z₁) (z₂))
    {w₁} (H_mem''' : Γ ≤ mem (w₁) (y)) (H_mem_pr₁ : Γ ≤ mem (pair z₁ w₁) (f))
    {w₂} (H_mem'''' : Γ ≤ mem (w₂) (y)) (H_mem_pr₂ : Γ ≤ mem (pair z₂ w₂) (f)) : Γ ≤ mem (w₁) (w₂) :=
  (strong_eps_hom_unfold (strong_eps_hom_of_eps_iso H₂)
    z₁ H_mem z₂ H_mem' w₁ H_mem''' w₂ H_mem'''' H_mem_pr₁ H_mem_pr₂).mp H_mem''


lemma eps_iso_mem' {x y f z₁ z₂ : bSet 𝔹} {Γ : 𝔹} (H₂ : Γ ≤ eps_iso x y f)
    (H_mem : Γ ≤ mem (z₁) (x)) (H_mem' : Γ ≤ mem (z₂) (x))
    {w₁} (H_mem''' : Γ ≤ mem (w₁) (y)) (H_mem_pr₁ : Γ ≤ mem (pair z₁ w₁) (f))
    {w₂} (H_mem'''' : Γ ≤ mem (w₂) (y)) (H_mem_pr₂ : Γ ≤ mem (pair z₂ w₂) (f))
    (H_mem'' : Γ ≤ mem (w₁) (w₂)) : Γ ≤ mem (z₁) (z₂) :=
  (strong_eps_hom_unfold (strong_eps_hom_of_eps_iso H₂)
    z₁ H_mem z₂ H_mem' w₁ H_mem''' w₂ H_mem'''' H_mem_pr₁ H_mem_pr₂).mpr H_mem''


lemma eps_iso_not_mem {x y f z₁ z₂ : bSet 𝔹} {Γ : 𝔹} (H₂ : Γ ≤ eps_iso x y f)
    (H_mem : Γ ≤ mem (z₁) (x)) (H_mem' : Γ ≤ mem (z₂) (x)) (H_mem'' : Γ ≤ (mem (z₁) (z₂))ᶜ)
    {w₁} (H_mem''' : Γ ≤ mem (w₁) (y)) (H_mem_pr₁ : Γ ≤ mem (pair z₁ w₁) (f))
    {w₂} (H_mem'''' : Γ ≤ mem (w₂) (y)) (H_mem_pr₂ : Γ ≤ mem (pair z₂ w₂) (f)) : Γ ≤ (mem (w₁) (w₂))ᶜ := by
  simp only [← imp_bot]; rw [← deduction]
  set ctx' := Γ ⊓ mem (w₁) (w₂)
  have h_z12 : ctx' ≤ mem (z₁) (z₂) :=
    eps_iso_mem' (inf_le_left.trans H₂) (inf_le_left.trans H_mem) (inf_le_left.trans H_mem')
      (inf_le_left.trans H_mem''') (inf_le_left.trans H_mem_pr₁)
      (inf_le_left.trans H_mem'''') (inf_le_left.trans H_mem_pr₂) inf_le_right
  exact bv_absurd _ h_z12 (inf_le_left.trans H_mem'')


lemma eps_iso_not_mem' {x y f z₁ z₂ : bSet 𝔹} {Γ : 𝔹} (H₂ : Γ ≤ eps_iso x y f)
    (H_mem : Γ ≤ mem (z₁) (x)) (H_mem' : Γ ≤ mem (z₂) (x))
    {w₁} (H_mem''' : Γ ≤ mem (w₁) (y)) (H_mem_pr₁ : Γ ≤ mem (pair z₁ w₁) (f))
    {w₂} (H_mem'''' : Γ ≤ mem (w₂) (y)) (H_mem_pr₂ : Γ ≤ mem (pair z₂ w₂) (f))
    (H_mem'' : Γ ≤ (mem (w₁) (w₂))ᶜ) : Γ ≤ (mem (z₁) (z₂))ᶜ := by
  simp only [← imp_bot]; rw [← deduction]
  set ctx' := Γ ⊓ mem (z₁) (z₂)
  have h_w12 : ctx' ≤ mem (w₁) (w₂) :=
    eps_iso_mem (inf_le_left.trans H₂) (inf_le_left.trans H_mem) (inf_le_left.trans H_mem')
      inf_le_right (inf_le_left.trans H_mem''') (inf_le_left.trans H_mem_pr₁)
      (inf_le_left.trans H_mem'''') (inf_le_left.trans H_mem_pr₂)
  exact bv_absurd _ h_w12 (inf_le_left.trans H_mem'')


lemma eps_iso_inj_of_Ord {x y f : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y)
    (H₃ : Γ ≤ eps_iso x y f) : Γ ≤ is_inj f := by
  
  unfold is_inj
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction]
  
  set ctx := Γ ⊓ (mem (pair w₁ v₁) (f) ⊓ mem (pair w₂ v₂) (f) ⊓ bv_eq (v₁) (v₂))
  have H_func : ctx ≤ is_function x y f := inf_le_left.trans (is_function_of_eps_iso H₃)
  have H_pr₁ : ctx ≤ mem (pair w₁ v₁) (f) := inf_le_right.trans (inf_le_left.trans inf_le_left)
  have H_pr₂ : ctx ≤ mem (pair w₂ v₂) (f) := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have H_veq : ctx ≤ bv_eq (v₁) (v₂) := inf_le_right.trans inf_le_right
  have Hw₁_mem : ctx ≤ mem (w₁) (x) := mem_domain_of_is_function H_pr₁ H_func
  have Hw₂_mem : ctx ≤ mem (w₂) (x) := mem_domain_of_is_function H_pr₂ H_func
  have Hv₁_mem : ctx ≤ mem (v₁) (y) := mem_codomain_of_is_function H_pr₁ H_func
  have Hv₂_mem : ctx ≤ mem (v₂) (y) := mem_codomain_of_is_function H_pr₂ H_func
  have Hw₁_ord : ctx ≤ Ord w₁ := Ord_of_mem_Ord Hw₁_mem (inf_le_left.trans H₁)
  have Hw₂_ord : ctx ≤ Ord w₂ := Ord_of_mem_Ord Hw₂_mem (inf_le_left.trans H₁)
  
  
  have H_v₁_nmem_v₂ : ctx ≤ (mem (v₁) (v₂))ᶜ :=
    ((Ord.eq_iff_not_mem (Ord_of_mem_Ord Hv₁_mem (inf_le_left.trans H₂))
                         (Ord_of_mem_Ord Hv₂_mem (inf_le_left.trans H₂))).mp H_veq).1
  have H_v₂_nmem_v₁ : ctx ≤ (mem (v₂) (v₁))ᶜ :=
    ((Ord.eq_iff_not_mem (Ord_of_mem_Ord Hv₁_mem (inf_le_left.trans H₂))
                         (Ord_of_mem_Ord Hv₂_mem (inf_le_left.trans H₂))).mp H_veq).2
  have H_w₁_nmem_w₂ : ctx ≤ (mem (w₁) (w₂))ᶜ :=
    eps_iso_not_mem' (inf_le_left.trans H₃) Hw₁_mem Hw₂_mem Hv₁_mem H_pr₁ Hv₂_mem H_pr₂ H_v₁_nmem_v₂
  have H_w₂_nmem_w₁ : ctx ≤ (mem (w₂) (w₁))ᶜ :=
    eps_iso_not_mem' (inf_le_left.trans H₃) Hw₂_mem Hw₁_mem Hv₂_mem H_pr₂ Hv₁_mem H_pr₁ H_v₂_nmem_v₁
  exact Ord.eq_of_not_mem Hw₁_ord Hw₂_ord H_w₁_nmem_w₂ H_w₂_nmem_w₁


def eps_iso_inv {x y f : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y)
    (H₃ : Γ ≤ eps_iso x y f) : bSet 𝔹 :=
  inj_inverse (is_func'_of_is_function (is_function_of_eps_iso H₃))
    (eps_iso_inj_of_Ord H₁ H₂ H₃)


lemma eps_iso_inv_surj {x y f : bSet 𝔹} {Γ : 𝔹} {H₁ : Γ ≤ Ord x} {H₂ : Γ ≤ Ord y}
    {H₃ : Γ ≤ eps_iso x y f} : Γ ≤ is_surj y x (eps_iso_inv H₁ H₂ H₃) :=
  inj_inverse.is_surj_surj
    (H_func := is_func'_of_is_function (is_function_of_eps_iso H₃))
    (H_inj := eps_iso_inj_of_Ord H₁ H₂ H₃)
    (is_surj_of_eps_iso H₃)


lemma eps_iso_inv_is_function {x y f : bSet 𝔹} {Γ : 𝔹} {H₁ : Γ ≤ Ord x} {H₂ : Γ ≤ Ord y}
    {H₃ : Γ ≤ eps_iso x y f} : Γ ≤ is_function y x (eps_iso_inv H₁ H₂ H₃) :=
  inj_inverse.is_function_surj
    (H_func := is_func'_of_is_function (is_function_of_eps_iso H₃))
    (H_inj := eps_iso_inj_of_Ord H₁ H₂ H₃)
    (is_surj_of_eps_iso H₃)


lemma eps_iso_inv_strong_eps_hom {x y f : bSet 𝔹} {Γ : 𝔹} {H₁ : Γ ≤ Ord x} {H₂ : Γ ≤ Ord y}
    {H₃ : Γ ≤ eps_iso x y f} : Γ ≤ strong_eps_hom y x (eps_iso_inv H₁ H₂ H₃) := by
  have H_seh := strong_eps_hom_of_eps_iso H₃
  
  
  set H_func := is_func'_of_is_function (is_function_of_eps_iso H₃)
  set H_inj := eps_iso_inj_of_Ord H₁ H₂ H₃
  
  rw [strong_eps_hom_iff]
  intro Γ' H_le z₁ Hz₁_y z₂ Hz₂_y w₁ Hw₁_x w₂ Hw₂_x Hpr₁ Hpr₂
  
  
  have hpr₁ := (mem_inj_inverse_iff H_func H_inj).mp Hpr₁
  have hpr₂ := (mem_inj_inverse_iff H_func H_inj).mp Hpr₂
  
  
  
  
  have h_iff := (strong_eps_hom_iff.mp H_seh) H_le
    w₁ hpr₁.1 w₂ hpr₂.1 z₁ hpr₁.2.1 z₂ hpr₂.2.1 hpr₁.2.2 hpr₂.2.2
  
  exact h_iff.symm


lemma eps_iso_eps_iso_inv {x y f : bSet 𝔹} {Γ : 𝔹} {H₁ : Γ ≤ Ord x} {H₂ : Γ ≤ Ord y}
    {H₃ : Γ ≤ eps_iso x y f} : Γ ≤ eps_iso y x (eps_iso_inv H₁ H₂ H₃) :=
  le_inf (le_inf eps_iso_inv_is_function eps_iso_inv_strong_eps_hom) eps_iso_inv_surj


lemma eps_iso_symm {x y : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord x) (H₂ : Γ ≤ Ord y) :
    (Γ ≤ ⨆ f, eps_iso x y f) ↔ (Γ ≤ ⨆ f, eps_iso y x f) := by
  
  have B_eps_iso_f : ∀ (a b : bSet 𝔹), B_ext (fun f : bSet 𝔹 => eps_iso a b f) := fun a b => by
    unfold eps_iso is_surj strong_eps_hom
    
    refine B_ext_inf (h₁ := B_ext_inf (h₁ := B_ext_is_function_right) (h₂ := ?_)) (h₂ := ?_)
    · 
      refine B_ext_iInf (h := fun z₁ => B_ext_imp (h₁ := B_ext_const) (h₂ :=
        B_ext_iInf (h := fun z₂ => B_ext_imp (h₁ := B_ext_const) (h₂ :=
          B_ext_iInf (h := fun w₁ => B_ext_imp (h₁ := B_ext_const) (h₂ :=
            B_ext_iInf (h := fun w₂ => B_ext_imp (h₁ := B_ext_const) (h₂ :=
              B_ext_imp (h₁ := B_ext_mem_right) (h₂ :=
                B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const))))))))))
    · 
      refine B_ext_iInf (h := fun v => B_ext_imp (h₁ := B_ext_const) (h₂ :=
        B_ext_iSup (h := fun w => B_ext_inf (h₁ := B_ext_const) (h₂ := B_ext_mem_right))))
  constructor
  · intro H
    obtain ⟨f, Hf⟩ := exists_convert H (B_eps_iso_f x y)
    exact le_iSup_of_le _ (@eps_iso_eps_iso_inv _ _ x y f _ H₁ H₂ Hf)
  · intro H
    obtain ⟨f, Hf⟩ := exists_convert H (B_eps_iso_f y x)
    exact le_iSup_of_le _ (@eps_iso_eps_iso_inv _ _ y x f _ H₂ H₁ Hf)


lemma eps_iso_mono {x y z f : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ Ord y) (H₂ : Γ ≤ bSet.subset (z) (y))
    (H₃ : Γ ≤ eps_iso y z f) (H₄ : Γ ≤ mem (x) (y)) (w' : bSet 𝔹)
    (Hw' : Γ ≤ mem (pair x w') (f)) : Γ ≤ bSet.subset (x) (w') := by
  
  
  have H_func := is_function_of_eps_iso H₃
  have H_total := is_total_of_is_function H_func
  
  have H_Bext_A : B_ext (fun v : bSet 𝔹 => ⨅ w, imp (mem (pair v w) (f)) (mem (w) (v))) :=
    B_ext_iInf (h := fun w => B_ext_imp (h₁ := B_ext_pair_mem_left) (h₂ := B_ext_mem_right))
  set A := comprehend (fun v : bSet 𝔹 => ⨅ w, imp (mem (pair v w) (f)) (mem (w) (v))) y
  
  
  have mem_A_iff : ∀ {a : bSet 𝔹} {Γ' : 𝔹}, Γ' ≤ mem (a) (A) ↔
      Γ' ≤ ⨆ v, mem (v) (y) ⊓ (bv_eq (a) (v) ⊓ ⨅ w, imp (mem (pair v w) (f)) (mem (w) (v))) :=
    fun {a Γ'} => mem_comprehend_iff₂ _ y H_Bext_A
  
  suffices H_empty : Γ ≤ bv_eq (A) (∅) by
    
    apply bv_by_contra; rw [← deduction]
    
    
    have H_x_ord : Γ ⊓ (bSet.subset (x) (w'))ᶜ ≤ Ord x :=
      Ord_of_mem_Ord (inf_le_left.trans H₄) (inf_le_left.trans H₁)
    have H_w'_ord : Γ ⊓ (bSet.subset (x) (w'))ᶜ ≤ Ord w' := by
      apply Ord_of_mem_Ord _ (inf_le_left.trans H₁)
      exact mem_of_mem_subset (inf_le_left.trans H₂)
        (mem_codomain_of_is_function (inf_le_left.trans Hw') (inf_le_left.trans H_func))
    have H_w'_mem_x : Γ ⊓ (bSet.subset (x) (w'))ᶜ ≤ mem (w') (x) :=
      Ord.lt_of_not_le H_x_ord H_w'_ord inf_le_right
    
    have Hx_A : Γ ⊓ (bSet.subset (x) (w'))ᶜ ≤ mem (x) (A) := by
      rw [mem_A_iff]
      apply le_iSup_of_le x
      refine le_inf (inf_le_left.trans H₄) (le_inf bv_refl ?_)
      apply le_iInf; intro w; rw [← deduction]
      
      
      set ctx := Γ ⊓ (bSet.subset (x) (w'))ᶜ ⊓ mem (pair x w) (f)
      have Hw_eq : ctx ≤ bv_eq (w) (w') :=
        eq_of_is_function_of_eq (inf_le_left.trans (inf_le_left.trans H_func))
          bv_refl inf_le_right (inf_le_left.trans (inf_le_left.trans Hw'))
      exact bv_rw'' (bv_symm Hw_eq) (inf_le_left.trans H_w'_mem_x) B_ext_mem_left
    
    exact bv_exfalso (bot_of_mem_empty
      (bv_rw'' (inf_le_left.trans H_empty) Hx_A B_ext_mem_right))
  
  apply bv_by_contra; rw [← deduction]
  
  
  have H_A_ne : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ (bv_eq (A) (∅))ᶜ := inf_le_right
  have H_reg := bSet_axiom_of_regularity A H_A_ne
  obtain ⟨a, Ha⟩ := exists_convert H_reg
    (B_ext_inf B_ext_mem_left (B_ext_iInf (h := fun z' =>
      B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_neg (h := B_ext_mem_right)))))
  have Ha_A : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (a) (A) := Ha.trans inf_le_left
  have Ha_min : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ ⨅ z', imp (mem (z') (A)) ((mem (z') (a))ᶜ) := Ha.trans inf_le_right
  
  have Ha_in_A : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ ⨆ v, mem (v) (y) ⊓ (bv_eq (a) (v) ⊓ ⨅ w, imp (mem (pair v w) (f)) (mem (w) (v))) :=
    mem_A_iff.mp Ha_A
  obtain ⟨a', Ha'⟩ := exists_convert Ha_in_A
    (B_ext_inf B_ext_mem_left (B_ext_inf B_ext_bv_eq_right H_Bext_A))
  have Ha'_y : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (a') (y) := Ha'.trans inf_le_left
  have Ha'_eq : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ bv_eq (a) (a') := Ha'.trans (inf_le_right.trans inf_le_left)
  have Ha'_cond : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ ⨅ w, imp (mem (pair a' w) (f)) (mem (w) (a')) :=
    Ha'.trans (inf_le_right.trans inf_le_right)
  
  have Ha_y : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (a) (y) :=
    bv_rw'' (bv_symm Ha'_eq) Ha'_y B_ext_mem_left
  
  have H_total_a : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ ⨆ wa, mem (wa) (z) ⊓ mem (pair a wa) (f) :=
    le_trans (le_inf (inf_le_left.trans (H_total.trans (iInf_le _ a))) Ha_y) bv_imp_elim
  obtain ⟨wa, Hwa⟩ := exists_convert H_total_a (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  have Hwa_z : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (wa) (z) := Hwa.trans inf_le_left
  have Hwa_pair : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (pair a wa) (f) := Hwa.trans inf_le_right
  
  
  have Hwa_pair' : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (pair a' wa) (f) :=
    bv_rw'' (ϕ := fun v => mem (pair v wa) (f)) Ha'_eq Hwa_pair B_ext_pair_mem_left
  have Hwa_a' : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (wa) (a') :=
    le_trans (le_inf (Ha'_cond.trans (iInf_le _ wa)) Hwa_pair') bv_imp_elim
  
  have Hwa_mem_a : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (wa) (a) :=
    bv_rw'' (bv_symm Ha'_eq) Hwa_a' B_ext_mem_right
  
  have Hwa_y : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (wa) (y) :=
    mem_of_mem_subset (inf_le_left.trans H₂) Hwa_z
  
  have Hwa_A : Γ ⊓ (bv_eq (A) (∅))ᶜ ≤ mem (wa) (A) := by
    rw [mem_A_iff]
    apply le_iSup_of_le wa
    refine le_inf Hwa_y (le_inf bv_refl ?_)
    apply le_iInf; intro wa'; rw [← deduction]
    
    set ctx2 := Γ ⊓ (bv_eq (A) (∅))ᶜ ⊓ mem (pair wa wa') (f)
    
    have Hwa'_z : ctx2 ≤ mem (wa') (z) :=
      mem_codomain_of_is_function inf_le_right (inf_le_left.trans (inf_le_left.trans H_func))
    
    
    exact eps_iso_mem (inf_le_left.trans (inf_le_left.trans H₃))
      (inf_le_left.trans Hwa_y) (inf_le_left.trans Ha_y)
      (inf_le_left.trans Hwa_mem_a)
      Hwa'_z inf_le_right
      (inf_le_left.trans Hwa_z) (inf_le_left.trans Hwa_pair)
  
  have H_min_wa := le_trans (le_inf (Ha_min.trans (iInf_le _ wa)) Hwa_A) bv_imp_elim
  exact bv_absurd _ Hwa_mem_a H_min_wa


lemma eq_of_Ord_eps_iso_aux {x y : bSet 𝔹} {Γ : 𝔹} (Hx_ord : Γ ≤ Ord x) (Hy_ord : Γ ≤ Ord y)
    (H_eps_iso : Γ ≤ ⨆ f, eps_iso y x f) (H_mem : Γ ≤ mem (x) (y)) : Γ ≤ ⊥ := by
  
  have B_eps_iso_f : B_ext (fun f : bSet 𝔹 => eps_iso y x f) := by
    unfold eps_iso is_surj strong_eps_hom
    exact B_ext_inf (h₁ := B_ext_inf (h₁ := B_ext_is_function_right)
      (h₂ := B_ext_iInf (h := fun z₁ => B_ext_imp (h₁ := B_ext_const) (h₂ :=
        B_ext_iInf (h := fun z₂ => B_ext_imp (h₁ := B_ext_const) (h₂ :=
          B_ext_iInf (h := fun w₁ => B_ext_imp (h₁ := B_ext_const) (h₂ :=
            B_ext_iInf (h := fun w₂ => B_ext_imp (h₁ := B_ext_const) (h₂ :=
              B_ext_imp (h₁ := B_ext_mem_right) (h₂ :=
                B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const)))))))))))) (h₂ :=
      B_ext_iInf (h := fun v => B_ext_imp (h₁ := B_ext_const) (h₂ :=
        B_ext_iSup (h := fun w => B_ext_inf (h₁ := B_ext_const) (h₂ := B_ext_mem_right)))))
  obtain ⟨f, Hf⟩ := exists_convert H_eps_iso B_eps_iso_f
  have H_function := is_function_of_eps_iso Hf
  have H_total := is_total_of_is_function H_function
  
  have H_total_x : Γ ≤ ⨆ w, mem (w) (x) ⊓ mem (pair x w) (f) :=
    le_trans (le_inf (H_total.trans (iInf_le _ x)) H_mem) bv_imp_elim
  obtain ⟨w, Hw⟩ := exists_convert H_total_x (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  have Hw_x : Γ ≤ mem (w) (x) := Hw.trans inf_le_left
  have Hw_pair : Γ ≤ mem (pair x w) (f) := Hw.trans inf_le_right
  
  have H_x_sub_y : Γ ≤ bSet.subset (x) (y) := subset_of_mem_Ord H_mem Hy_ord
  
  have H_x_sub_w : Γ ≤ bSet.subset (x) (w) :=
    eps_iso_mono Hy_ord H_x_sub_y Hf H_mem w Hw_pair
  
  have H_w_ord : Γ ≤ Ord w := Ord_of_mem_Ord Hw_x Hx_ord
  have H_lor : Γ ≤ mem (x) (w) ⊔ bv_eq (x) (w) :=
    (Ord.le_iff_lt_or_eq Hx_ord H_w_ord).mp H_x_sub_w
  
  apply le_trans (le_inf H_lor le_rfl)
  apply bv_or_elim_left
  · 
    exact bot_of_mem_mem' x w inf_le_left (inf_le_right.trans Hw_x)
  · 
    apply bot_of_mem_self'
    exact bv_rw'' (ϕ := fun v => mem (w) (v)) inf_le_left (inf_le_right.trans Hw_x) B_ext_mem_right


lemma eq_of_Ord_eps_iso {x y : bSet 𝔹} {Γ : 𝔹} (Hx_ord : Γ ≤ Ord x) (Hy_ord : Γ ≤ Ord y)
    (H_eps_iso : Γ ≤ ⨆ f, eps_iso x y f) : Γ ≤ bv_eq (x) (y) := by
  
  have H_tri := Ord.trichotomy Hx_ord Hy_ord
  
  apply le_trans (le_inf H_tri le_rfl)
  apply bv_or_elim_left
  · 
    apply bv_or_elim_left
    · 
      exact inf_le_left
    · 
      apply bv_exfalso
      
      have H_eps_iso_sym : (mem (x) (y)) ⊓ Γ ≤ ⨆ f, eps_iso y x f :=
        (eps_iso_symm (inf_le_right.trans Hx_ord) (inf_le_right.trans Hy_ord)).mp
          (inf_le_right.trans H_eps_iso)
      exact eq_of_Ord_eps_iso_aux (inf_le_right.trans Hx_ord) (inf_le_right.trans Hy_ord)
        H_eps_iso_sym inf_le_left
  · 
    apply bv_exfalso
    exact eq_of_Ord_eps_iso_aux (inf_le_right.trans Hy_ord) (inf_le_right.trans Hx_ord)
      (inf_le_right.trans H_eps_iso) inf_le_left

end eps_iso





variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]


def is_limit (η : bSet 𝔹) : 𝔹 :=
  (mem (∅) (η)) ⊓ (⨅ x, imp (mem (x) (η)) (⨆ y, mem (y) (η) ⊓ mem (x) (y)))


lemma is_epsilon_well_founded {x : bSet 𝔹} {Γ : 𝔹} : Γ ≤ epsilon_well_founded x := by
  rw [epsilon_well_founded]
  apply le_iInf; intro u; rw [← deduction, ← deduction]
  exact bSet_axiom_of_regularity u inf_le_right


lemma Ord_succ {η : bSet 𝔹} {Γ : 𝔹} (H_Ord : Γ ≤ Ord η) : Γ ≤ Ord (succ η) := by
  
  refine le_inf (le_inf ?_ ?_) ?_
  · 
    
    
    have H_all_ord : Γ ≤ ⨅ x, imp (mem (x) (succ η)) (Ord x) := by
      apply le_iInf; intro x; rw [← deduction]
      
      have hx : Γ ⊓ mem (x) (succ η) ≤ bv_eq (x) (η) ⊔ mem (x) (η) := by
        have h : mem (x) (succ η) = bv_eq (x) (η) ⊔ mem (x) (η) := by unfold succ; exact mem_insert1
        rw [h]; exact inf_le_right
      
      have hx_eq : (bv_eq (x) (η)) ⊓ (Γ ⊓ mem (x) (succ η)) ≤ Ord x :=
        bv_rw'' (ϕ := fun v => Ord v) (bv_symm inf_le_left)
          (inf_le_right.trans (inf_le_left.trans H_Ord)) B_ext_Ord
      
      have hx_mem : (mem (x) (η)) ⊓ (Γ ⊓ mem (x) (succ η)) ≤ Ord x :=
        Ord_of_mem_Ord inf_le_left (inf_le_right.trans (inf_le_left.trans H_Ord))
      exact le_trans (le_inf hx le_rfl) (bv_or_elim_left hx_eq hx_mem)
    
    have htri := epsilon_trichotomy_of_sub_Ord (succ η) H_all_ord
    
    
    unfold epsilon_trichotomy
    apply le_iInf; intro y; rw [← deduction]
    apply le_iInf; intro z; rw [← deduction]
    
    have hy_mem : Γ ⊓ mem (y) (succ η) ⊓ mem (z) (succ η) ≤ mem (y) (succ η) := inf_le_left.trans inf_le_right
    have hz_mem : Γ ⊓ mem (y) (succ η) ⊓ mem (z) (succ η) ≤ mem (z) (succ η) := inf_le_right
    have htri_y := le_trans (le_inf (inf_le_left.trans (inf_le_left.trans (htri.trans (iInf_le _ y)))) hy_mem) bv_imp_elim
    exact le_trans (le_inf (htri_y.trans (iInf_le _ z)) hz_mem) bv_imp_elim
  · 
    rw [epsilon_well_founded]
    apply le_iInf; intro x; rw [← deduction, ← deduction]
    exact bSet_axiom_of_regularity x inf_le_right
  · 
    unfold is_transitive
    apply le_iInf; intro z; rw [← deduction]
    have hz : Γ ⊓ mem (z) (succ η) ≤ bv_eq (z) (η) ⊔ mem (z) (η) := by
      have h : mem (z) (succ η) = bv_eq (z) (η) ⊔ mem (z) (η) := by unfold succ; exact mem_insert1
      rw [h]; exact inf_le_right
    have h1 : (bv_eq (z) (η)) ⊓ (Γ ⊓ mem (z) (succ η)) ≤ bSet.subset (z) (succ η) :=
      bv_rw'' (ϕ := fun v => bSet.subset (v) (succ η)) (bv_symm inf_le_left)
        (inf_le_right.trans subset_succ) B_ext_subset_left
    have h2 : (mem (z) (η)) ⊓ (Γ ⊓ mem (z) (succ η)) ≤ bSet.subset (z) (succ η) :=
      subset_trans' (subset_of_mem_Ord inf_le_left (inf_le_right.trans (inf_le_left.trans H_Ord)))
                    (inf_le_right.trans subset_succ)
    exact le_trans (le_inf hz le_rfl) (bv_or_elim_left h1 h2)


lemma Ord.succ_le_of_lt {η ρ : bSet 𝔹} {Γ : 𝔹} (H_Ord' : Γ ≤ Ord ρ) (H_lt : Γ ≤ mem (η) (ρ)) :
    Γ ≤ bSet.subset (succ η) (ρ) := by
  rw [subset_unfold']
  apply le_iInf; intro w; rw [← deduction]
  set ctx := Γ ⊓ mem (w) (succ η)
  have hw : ctx ≤ mem (w) (succ η) := inf_le_right
  rw [show mem (w) (succ η) = bv_eq (w) (η) ⊔ mem (w) (η) from mem_insert1] at hw
  have h_eta_mem : ctx ≤ mem (η) (ρ) := inf_le_left.trans H_lt
  have h_rho_trans : ctx ≤ is_transitive ρ := inf_le_left.trans (H_Ord'.trans inf_le_right)
  have h_eta_sub : ctx ≤ bSet.subset (η) (ρ) :=
    le_trans (le_inf (h_rho_trans.trans (iInf_le _ η)) h_eta_mem) bv_imp_elim
  
  have hcase1 : ctx ⊓ (bv_eq (w) (η)) ≤ mem (w) (ρ) := by
    have h1a : ctx ⊓ (bv_eq (w) (η)) ≤ bv_eq (w) (η) := inf_le_right
    have h1b : ctx ⊓ (bv_eq (w) (η)) ≤ mem (η) (ρ) := inf_le_left.trans h_eta_mem
    exact bv_rw'' (bv_symm h1a) h1b B_ext_mem_left
  
  have hcase2 : ctx ⊓ (mem (w) (η)) ≤ mem (w) (ρ) := by
    rw [subset_unfold'] at h_eta_sub
    exact le_trans (le_inf (inf_le_left.trans (h_eta_sub.trans (iInf_le _ w))) inf_le_right)
      bv_imp_elim
  
  calc ctx ≤ (bv_eq (w) (η) ⊔ mem (w) (η)) ⊓ ctx := le_inf hw le_rfl
       _ = ctx ⊓ (bv_eq (w) (η)) ⊔ ctx ⊓ (mem (w) (η)) := by rw [inf_comm, inf_sup_left]
       _ ≤ mem (w) (ρ) := sup_le hcase1 hcase2

lemma omega_least_is_limit {Γ : 𝔹} :
    Γ ≤ ⨅ η, imp (Ord η) ((imp ((is_limit η)) (bSet.subset (omega) (η)))) := by
  apply le_iInf; intro η; rw [← deduction, ← deduction]
  
  
  
  rw [subset_unfold]
  apply le_iInf; intro j
  simp only [omega_bval, omega_func, top_imp]
  
  
  set ctx := Γ ⊓ Ord η ⊓ is_limit η
  have H_η : ctx ≤ Ord η := inf_le_left.trans inf_le_right
  have H_limit : ctx ≤ is_limit η := inf_le_right
  have H_zero : ctx ≤ mem ((∅ : bSet 𝔹)) (η) := H_limit.trans inf_le_left
  have H_succ : ctx ≤ ⨅ x, imp (mem (x) (η)) (⨆ y, mem (y) (η) ⊓ mem (x) (y)) := H_limit.trans inf_le_right
  
  induction j.down with
  | zero =>
    
    apply bv_rw' (H := zero_eq_empty) (H_new := H_zero) (h_congr := B_ext_mem_left)
  | succ n ih =>
    
    rw [check_succ_eq_succ_check]
    
    
    have h_spec : ctx ≤ ⨆ y, mem (y) (η) ⊓ mem ((of_nat n)) (y) :=
      le_trans (le_inf (H_succ.trans (iInf_le _ (of_nat n))) ih) bv_imp_elim
    
    obtain ⟨y, Hy⟩ := exists_convert h_spec
      (B_ext_inf B_ext_mem_left B_ext_mem_right)
    have Hy_η : ctx ≤ mem (y) (η) := Hy.trans inf_le_left
    have Hn_y : ctx ≤ mem ((of_nat n)) (y) := Hy.trans inf_le_right
    
    have Hy_ord : ctx ≤ Ord y := Ord_of_mem_Ord Hy_η H_η
    
    
    
    have h_sub : ctx ≤ bSet.subset (succ (of_nat n)) (y) :=
      Ord.succ_le_of_lt Hy_ord Hn_y
    
    have h_lor : ctx ≤ mem (succ (of_nat n)) (y) ⊔ bv_eq (succ (of_nat n)) (y) :=
      (Ord.le_iff_lt_or_eq (Ord_succ Ord_of_nat) Hy_ord).mp h_sub
    
    have hcase1 : (mem (succ (of_nat n)) (y)) ⊓ ctx ≤ mem (succ (of_nat n)) (η) :=
      mem_of_mem_Ord inf_le_left (inf_le_right.trans Hy_η) (inf_le_right.trans H_η)
    
    have hcase2 : (bv_eq (succ (of_nat n)) (y)) ⊓ ctx ≤ mem (succ (of_nat n)) (η) :=
      bv_rw'' (ϕ := fun v => mem (v) (η)) (bv_symm inf_le_left) (inf_le_right.trans Hy_η) B_ext_mem_left
    exact le_trans (le_inf h_lor le_rfl) (bv_or_elim_left hcase1 hcase2)

end bSet
