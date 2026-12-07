import Conjectures.Erdos.P501V2.Flypitch4.Bfol
import Conjectures.Erdos.P501V2.Flypitch4.Forcing
import Conjectures.Erdos.P501V2.Flypitch4.ForcingCH

abbrev deduction_ba {α : Type*} [BooleanAlgebra α] {a b c : α} :
    a ⊓ b ≤ c ↔ a ≤ imp b c := deduction

open Fol bSet

universe u






inductive ZFC_rel : ℕ → Type 1
  | ε : ZFC_rel 2


inductive ZFC_func : ℕ → Type 1
  | emptyset : ZFC_func 0
  | pr       : ZFC_func 2
  | ω        : ZFC_func 0
  | P        : ZFC_func 1
  | Union    : ZFC_func 1


def L_ZFC : Language.{1} :=
  { functions := ZFC_func, relations := ZFC_rel }





variable {β : Type 0} [NontrivialCompleteBooleanAlgebra β]


def bSet_model_fun_map : ∀ {n : ℕ}, L_ZFC.functions n → DVec (bSet β) n → bSet β
  | _, ZFC_func.emptyset, _  => bSet.empty
  | _, ZFC_func.pr, DVec.cons x (DVec.cons y DVec.nil) => pair x y
  | _, ZFC_func.ω, _ => bSet.omega
  | _, ZFC_func.P, DVec.cons x DVec.nil => bv_powerset x
  | _, ZFC_func.Union, DVec.cons x DVec.nil => bv_union x


def bSet_model_rel_map : ∀ {n : ℕ}, L_ZFC.relations n → DVec (bSet β) n → β
  | _, ZFC_rel.ε, DVec.cons x (DVec.cons y DVec.nil) => (bSet.mem (x) (y))

variable (β)


noncomputable def V : bStructure L_ZFC β :=
  { carrier   := bSet β
    fun_map   := bSet_model_fun_map
    rel_map   := bSet_model_rel_map
    eq        := (bSet.bv_eq)
    eq_refl   := fun x => bv_eq_refl x
    eq_symm   := fun x y => bv_eq_symm
    eq_trans  := fun y => bv_eq_trans
    fun_congr := by
      intro n F
      cases F with
      | emptyset =>
        intro x y
        cases x; cases y
        simp [bSet_model_fun_map, DVec.map2, DVec.fInf]
      | ω =>
        intro x y
        cases x; cases y
        simp [bSet_model_fun_map, DVec.map2, DVec.fInf]
      | P =>
        intro x y
        match x, y with
        | DVec.cons a DVec.nil, DVec.cons b DVec.nil =>
          simp only [DVec.map2, DVec.fInf_cons, DVec.fInf_nil, inf_top_eq, bSet_model_fun_map]
          exact bv_powerset_congr le_rfl
      | Union =>
        intro x y
        match x, y with
        | DVec.cons a DVec.nil, DVec.cons b DVec.nil =>
          simp only [DVec.map2, DVec.fInf_cons, DVec.fInf_nil, inf_top_eq, bSet_model_fun_map]
          exact bv_union_congr le_rfl
      | pr =>
        intro x y
        match x, y with
        | DVec.cons a (DVec.cons b DVec.nil), DVec.cons c (DVec.cons d DVec.nil) =>
          simp only [DVec.map2, DVec.fInf_cons, DVec.fInf_nil, inf_top_eq, bSet_model_fun_map]
          exact pair_congr inf_le_left inf_le_right
    rel_congr := by
      intro n R
      cases R with
      | ε =>
        intro x y
        match x, y with
        | DVec.cons a (DVec.cons b DVec.nil), DVec.cons c (DVec.cons d DVec.nil) =>
          simp only [DVec.map2, DVec.fInf_cons, DVec.fInf_nil, inf_top_eq, bSet_model_rel_map]
          
          exact mem_congr (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  }

@[simp]  lemma carrier_V : ↥(V β) = bSet β := rfl
@[simp]  lemma V_forall {C : (V β) → β} : (⨅ (x : V β), C x) = ⨅ (x : bSet β), C x := rfl
@[simp]  lemma V_exists {C : (V β) → β} : (⨆ (x : V β), C x) = ⨆ (x : bSet β), C x := rfl
@[simp]  lemma V_eq {a b : V β} : (V β).eq a b = (bSet.bv_eq (a) (b)) := rfl

instance V_β_nonempty : Nonempty (V β) := ⟨bSet.empty⟩

variable {β}





def emptyset' {n} : bounded_term L_ZFC n := bd_const ZFC_func.emptyset

def omega' {n} : bounded_term L_ZFC n := bd_const ZFC_func.ω

def Powerset {n} (t : bounded_term L_ZFC n) : bounded_term L_ZFC n :=
  bd_app (bd_func ZFC_func.P) t


def mem' {n} (t₁ t₂ : bounded_term L_ZFC n) : bounded_formula L_ZFC n :=
  @bounded_formula_of_relation L_ZFC 2 n ZFC_rel.ε t₁ t₂


def pair' {n} (t₁ t₂ : bounded_term L_ZFC n) : bounded_term L_ZFC n :=
  @bounded_term_of_function L_ZFC 2 n ZFC_func.pr t₁ t₂


def union' {n} (t : bounded_term L_ZFC n) : bounded_term L_ZFC n :=
  bd_app (bd_func ZFC_func.Union) t


def subset'' {n} (t₁ t₂ : bounded_term L_ZFC n) : bounded_formula L_ZFC n :=
  bd_all (bd_imp
    (mem' (bd_var ⟨0, Nat.zero_lt_succ _⟩) ((Fol.lift_bounded_term_at (t₁) (1) (0))))
    (mem' (bd_var ⟨0, Nat.zero_lt_succ _⟩) ((Fol.lift_bounded_term_at (t₂) (1) (0)))))





@[simp]  lemma boolean_realize_bounded_formula_mem' {n} {v : DVec (V β) n}
    (t₁ t₂ : bounded_term L_ZFC n) :
    boolean_realize_bounded_formula v (mem' t₁ t₂) DVec.nil =
    (bSet.mem (boolean_realize_bounded_term v t₁ DVec.nil) (boolean_realize_bounded_term v t₂ DVec.nil)) := by
  rfl

@[simp]  lemma boolean_realize_bounded_term_Union' {n} {v : DVec (V β) n}
    (t : bounded_term L_ZFC n) :
    boolean_realize_bounded_term v (union' t) DVec.nil =
    bv_union (boolean_realize_bounded_term v t DVec.nil) := by
  rfl

@[simp]  lemma boolean_realize_bounded_term_Powerset' {n} {v : DVec (V β) n}
    (t : bounded_term L_ZFC n) :
    boolean_realize_bounded_term v (Powerset t) DVec.nil =
    bv_powerset (boolean_realize_bounded_term v t DVec.nil) := by
  rfl

@[simp]  lemma boolean_realize_bounded_term_omega' {n} {v : DVec (V β) n} :
    boolean_realize_bounded_term v omega' DVec.nil = bSet.omega := by
  rfl

@[simp]  lemma boolean_realize_bounded_term_emptyset' {n} {v : DVec (V β) n} :
    boolean_realize_bounded_term v emptyset' DVec.nil = bSet.empty := by
  rfl

@[simp]  lemma boolean_realize_bounded_term_pair' {n} {v : DVec (V β) n}
    (t₁ t₂ : bounded_term L_ZFC n) :
    boolean_realize_bounded_term v (pair' t₁ t₂) DVec.nil =
    pair (boolean_realize_bounded_term v t₁ DVec.nil)
         (boolean_realize_bounded_term v t₂ DVec.nil) := by
  rfl

@[simp]  lemma boolean_realize_bounded_formula_subset' {n} {v : DVec (V β) n}
    (t₁ t₂ : bounded_term L_ZFC n) :
    boolean_realize_bounded_formula v (subset'' t₁ t₂) DVec.nil =
    (bSet.subset (boolean_realize_bounded_term v t₁ DVec.nil) (boolean_realize_bounded_term v t₂ DVec.nil)) := by
  simp only [subset'', boolean_realize_bounded_formula, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_term_subst_lift, V_forall]
  
  
  
  exact subset_unfold'.symm

@[simp]  lemma fin_0 {n : ℕ} : (0 : Fin (n + 1)).1 = 0 := rfl
@[simp]  lemma fin_1 {n : ℕ} : (1 : Fin (n + 2)).1 = 1 := rfl
@[simp]  lemma fin_2 {n : ℕ} : (2 : Fin (n + 3)).1 = 2 := rfl
@[simp]  lemma fin_3 {n : ℕ} : (3 : Fin (n + 4)).1 = 3 := rfl





def is_transitive_f : bounded_formula L_ZFC 1 :=
  bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
                 (subset'' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩)))

def epsilon_trichotomy_f : bounded_formula L_ZFC 1 :=
  bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
    (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
      (bd_or
        (bd_or (bd_equal (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩))
               (mem' (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩)))
        (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))))))

def epsilon_well_founded_f : bounded_formula L_ZFC 1 :=
  bd_all (bd_imp (subset'' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
    (bd_imp (bd_not (bd_equal (bd_var ⟨0, by omega⟩) emptyset'))
      (bd_ex (bd_and (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
        (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
          (bd_not (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩)))))))))

def ewo_f : bounded_formula L_ZFC 1 := bd_and epsilon_trichotomy_f epsilon_well_founded_f

def Ord_f : bounded_formula L_ZFC 1 := bd_and ewo_f is_transitive_f

@[simp]  lemma Ord_f_is_Ord {x : V β} :
    boolean_realize_bounded_formula (DVec.cons x DVec.nil) Ord_f DVec.nil = Ord x := by
  simp only [Ord_f, ewo_f, epsilon_trichotomy_f, epsilon_well_founded_f, is_transitive_f,
             boolean_realize_bounded_formula, boolean_realize_bounded_formula_and,
             boolean_realize_bounded_formula_not, boolean_realize_bounded_formula_or,
             boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_formula_subset', boolean_realize_bounded_term_emptyset',
             boolean_realize_bounded_term, DVec.nth, V_forall, V_exists, V_eq]
  unfold bSet.Ord epsilon_well_orders epsilon_trichotomy epsilon_well_founded is_transitive
  rfl






def axiom_of_emptyset : sentence L_ZFC :=
  bd_all (bd_not (mem' (bd_var ⟨0, by omega⟩) emptyset'))

lemma bSet_models_emptyset : (Fol.forced_in (⊤) (V β) (axiom_of_emptyset)) := by
  change ⊤ ≤ _
  simp only [axiom_of_emptyset, boolean_realize_sentence_all,
             boolean_realize_bounded_formula_not, boolean_realize_bounded_formula,
             V_eq, boolean_realize_bounded_term_emptyset']
  exact le_iInf (fun x => empty_spec)


def axiom_of_ordered_pairs : sentence L_ZFC :=
  bd_all (bd_all (bd_all (bd_all
    (bd_biimp
      (bd_equal (pair' (bd_var ⟨3, by omega⟩) (bd_var ⟨2, by omega⟩))
                (pair' (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩)))
      (bd_and
        (bd_equal (bd_var ⟨3, by omega⟩) (bd_var ⟨1, by omega⟩))
        (bd_equal (bd_var ⟨2, by omega⟩) (bd_var ⟨0, by omega⟩)))))))

lemma bSet_models_ordered_pairs : (Fol.forced_in (⊤) (V β) (axiom_of_ordered_pairs)) := by
  change ⊤ ≤ _
  simp only [axiom_of_ordered_pairs, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_and,
             boolean_realize_bounded_term_pair', boolean_realize_bounded_term, DVec.nth, V_eq, V_forall]
  apply le_iInf; intro a; apply le_iInf; intro b; apply le_iInf; intro x; apply le_iInf; intro y
  
  have heq : (bSet.bv_eq (pair a b) (pair x y)) = (bSet.bv_eq (a) (x)) ⊓ (bSet.bv_eq (b) (y)) :=
    le_antisymm (le_inf eq_of_eq_pair_left eq_of_eq_pair_right)
                (pair_congr inf_le_left inf_le_right)
  show ⊤ ≤ bihimp ((bSet.bv_eq (pair a b) (pair x y))) ((bSet.bv_eq (a) (x)) ⊓ (bSet.bv_eq (b) (y)))
  rw [heq]
  
  rw [bihimp_self]


def axiom_of_extensionality : sentence L_ZFC :=
  bd_all (bd_all
    (bd_imp
      (bd_all (bd_biimp
        (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
        (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))))
      (bd_equal (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩))))

lemma bSet_models_extensionality : (Fol.forced_in (⊤) (V β) (axiom_of_extensionality)) := by
  change ⊤ ≤ _
  simp only [axiom_of_extensionality, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_term, DVec.nth, V_forall, V_eq]
  apply le_iInf; intro x; apply le_iInf; intro y
  
  rw [← deduction_ba]
  
  rw [top_inf_eq]
  
  apply le_trans ?_ (bSet_axiom_of_extensionality x y)
  apply le_iInf; intro z
  apply le_trans (iInf_le _ z)
  
  apply le_inf
  · exact le_trans inf_le_right (by simp [himp_eq, imp, sup_comm])
  · exact le_trans inf_le_left (by simp [himp_eq, imp, sup_comm])


def axiom_of_collection {n} (ϕ : bounded_formula L_ZFC (n + 2)) : sentence L_ZFC :=
  bd_alls (n + 1) $
    bd_imp
      (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
        (bd_ex ((Fol.lift_bounded_formula_at (ϕ) (1) (2))))))
      (bd_ex
        (bd_and
          (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
            (bd_ex (bd_and
              (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
              ((Fol.lift_bounded_formula_at (ϕ) (2) (2)))))))
          (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
            (bd_ex (bd_and
              (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨3, by omega⟩))
              (subst0_bounded_formula ((Fol.lift_bounded_formula_at (ϕ) (3) (2))) (bd_var ⟨1, by omega⟩))))))))

lemma lift2_helper {n l} (f : bounded_preformula L_ZFC n l) {k} (m : ℕ) :
    ((Fol.lift_bounded_formula_at (f) ((k + 2)) (m))).fst = ((Fol.lift_bounded_formula_at (((Fol.lift_bounded_formula_at (f) ((k + 1)) (m)))) (1) (m))).fst := by
  simp only [lift_bounded_formula_fst]
  rw [lift_formula_at2_medium] <;> omega

lemma B_ext_left_realize_bounded_formula {n : ℕ} (ϕ : bounded_formula L_ZFC (n + 1))
    (xs : DVec (V β) n) (x y : V β) :
    (bSet.bv_eq (x) (y)) ⊓ boolean_realize_bounded_formula (DVec.cons x xs) ϕ DVec.nil ≤
    boolean_realize_bounded_formula (DVec.cons y xs) ϕ DVec.nil := by
  
  
  have hkey : (bSet.bv_eq (x) (y)) = ⨅ (m : Fin (n + 1)),
      (V β).eq ((DVec.cons x xs).nth m.1 m.2) ((DVec.cons y xs).nth m.1 m.2) := by
    apply le_antisymm
    · apply le_iInf; intro ⟨m, hm⟩
      simp only [V_eq]
      cases m with
      | zero => simp [DVec.nth]
      | succ k =>
        show (bSet.bv_eq (x) (y)) ≤ (bSet.bv_eq (xs.nth k (Nat.lt_of_succ_lt_succ hm)) (xs.nth k (Nat.lt_of_succ_lt_succ hm)))
        exact le_top.trans (bv_eq_refl _).symm.le
    · exact iInf_le _ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
  rw [hkey]
  exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ ϕ DVec.nil
lemma B_ext_right_realize_bounded_formula {n : ℕ} (ϕ : bounded_formula L_ZFC (n + 2))
    (xs : DVec (V β) n) (x y z : V β) :
    (bSet.bv_eq (x) (y)) ⊓ boolean_realize_bounded_formula (DVec.cons z (DVec.cons x xs)) ϕ DVec.nil ≤
    boolean_realize_bounded_formula (DVec.cons z (DVec.cons y xs)) ϕ DVec.nil := by
  
  
  have hkey : (bSet.bv_eq (x) (y)) = ⨅ (m : Fin (n + 2)),
      (V β).eq ((DVec.cons z (DVec.cons x xs)).nth m.1 m.2)
               ((DVec.cons z (DVec.cons y xs)).nth m.1 m.2) := by
    apply le_antisymm
    · apply le_iInf; intro ⟨m, hm⟩
      simp only [V_eq]
      cases m with
      | zero =>
        show (bSet.bv_eq (x) (y)) ≤ (bSet.bv_eq (z) (z))
        exact le_top.trans (bv_eq_refl _).symm.le
      | succ k =>
        cases k with
        | zero => simp [DVec.nth]
        | succ k' =>
          show (bSet.bv_eq (x) (y)) ≤ (bSet.bv_eq (xs.nth k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm))) (xs.nth k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm))))
          exact le_top.trans (bv_eq_refl _).symm.le
    · exact iInf_le _ (⟨1, by omega⟩ : Fin (n + 2))
  rw [hkey]
  exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ ϕ DVec.nil
private lemma realize_lift2_at2 {n} (ϕ : bounded_formula L_ZFC (n + 2))
    (v : DVec (V β) n) (x y z₁ z₂ : V β) :
    boolean_realize_bounded_formula
      (DVec.cons x (DVec.cons y (DVec.cons z₁ (DVec.cons z₂ v)))) ((Fol.lift_bounded_formula_at (ϕ) (2) (2))) DVec.nil =
    boolean_realize_bounded_formula (DVec.cons x (DVec.cons y v)) ϕ DVec.nil := by
  rw [bounded_preformula.eq (lift2_helper ϕ (k := 0) 2)]
  rw [boolean_realize_formula_insert_lift2 (DVec.cons z₂ v) x y z₁ ((Fol.lift_bounded_formula_at (ϕ) (1) (2)))]
  exact boolean_realize_formula_insert_lift2 v x y z₂ ϕ

private lemma realize_lift3_at2 {n} (ϕ : bounded_formula L_ZFC (n + 2))
    (v : DVec (V β) n) (x y z₁ z₂ z₃ : V β) :
    boolean_realize_bounded_formula
      (DVec.cons x (DVec.cons y (DVec.cons z₁ (DVec.cons z₂ (DVec.cons z₃ v))))) ((Fol.lift_bounded_formula_at (ϕ) (3) (2))) DVec.nil =
    boolean_realize_bounded_formula (DVec.cons x (DVec.cons y v)) ϕ DVec.nil := by
  rw [bounded_preformula.eq (lift2_helper ϕ (k := 1) 2)]
  rw [boolean_realize_formula_insert_lift2 (DVec.cons z₂ (DVec.cons z₃ v)) x y z₁ ((Fol.lift_bounded_formula_at (ϕ) (2) (2)))]
  exact realize_lift2_at2 ϕ v x y z₂ z₃

lemma bSet_models_collection {n} (ϕ : bounded_formula L_ZFC (n + 2)) :
    (Fol.forced_in (⊤) (V β) (axiom_of_collection ϕ)) := by
  change ⊤ ≤ _
  simp only [axiom_of_collection, boolean_realize_sentence_bd_alls]
  apply le_iInf
  intro xs
  match xs with
  | DVec.cons u xs' =>
    simp only [boolean_realize_bounded_formula, boolean_realize_bounded_formula_and,
               boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_mem',
               boolean_realize_bounded_term, DVec.nth, V_forall, V_exists, V_eq,
               boolean_realize_formula_insert_lift2, realize_lift2_at2, realize_lift3_at2,
               boolean_realize_subst_formula0]
    
    
    
    have hcoll := bSet_axiom_of_collection
        (fun a b : bSet β =>
          boolean_realize_bounded_formula (DVec.cons b (DVec.cons a xs')) ϕ DVec.nil)
        (fun x y z => by
          
          
          exact B_ext_left_realize_bounded_formula ϕ (DVec.cons z xs') x y)
        (fun x y z => by
          
          exact B_ext_right_realize_bounded_formula ϕ xs' x y z)
    have hu := hcoll.trans (iInf_le _ u)
    
    convert hu using 0

def axiom_of_union : sentence L_ZFC :=
  bd_all (bd_all
    (bd_biimp
      (mem' (bd_var ⟨0, by omega⟩) (union' (bd_var ⟨1, by omega⟩)))
      (bd_ex (bd_and
        (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
        (mem' (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩))))))

lemma bSet_models_union : (Fol.forced_in (⊤) (V β) (axiom_of_union)) := by
  change ⊤ ≤ _
  simp only [axiom_of_union, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_and,
             boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_term_Union', boolean_realize_bounded_term, DVec.nth,
             V_forall, V_exists, V_eq]
  apply le_iInf; intro u; apply le_iInf; intro x
  
  have heq : (bSet.mem (x) (bv_union u)) = ⨆ y, (bSet.mem (y) (u)) ⊓ (bSet.mem (x) (y)) :=
    le_antisymm ((bv_union_spec_split u (Γ := (bSet.mem (x) (bv_union u))) x).mp le_rfl)
                ((bv_union_spec_split u (Γ := ⨆ y, (bSet.mem (y) (u)) ⊓ (bSet.mem (x) (y))) x).mpr le_rfl)
  rw [heq, bihimp_self]

def axiom_of_powerset : sentence L_ZFC :=
  bd_all (bd_all
    (bd_biimp
      (mem' (bd_var ⟨0, by omega⟩) (Powerset (bd_var ⟨1, by omega⟩)))
      (bd_all (bd_imp
        (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
        (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))))))

lemma bSet_models_powerset : (Fol.forced_in (⊤) (V β) (axiom_of_powerset)) := by
  change ⊤ ≤ _
  simp only [axiom_of_powerset, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_term_Powerset', boolean_realize_bounded_term, DVec.nth,
             V_forall, V_eq]
  apply le_iInf; intro z; apply le_iInf; intro y
  
  rw [← subset_unfold']
  
  have heq : (bSet.mem (y) (bv_powerset z)) = (bSet.subset (y) (z)) :=
    le_antisymm (bv_powerset_spec.mpr le_rfl) (bv_powerset_spec.mp le_rfl)
  rw [heq, bihimp_self]

def axiom_of_infinity : sentence L_ZFC :=
  bd_and
    (bd_and
      (bd_and
        (mem' emptyset' omega')
        (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) omega')
          (bd_ex (bd_and
            (mem' (bd_var ⟨0, by omega⟩) omega')
            (mem' (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩)))))))
      (bd_ex (bd_and Ord_f (bd_equal omega' (bd_var ⟨0, by omega⟩)))))
    (bd_all (bd_imp Ord_f (bd_imp
      (bd_and (mem' emptyset' (bd_var ⟨0, by omega⟩))
        (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
          (bd_ex (bd_and
            (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
            (mem' (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩)))))))
      (subset'' omega' (bd_var ⟨0, by omega⟩)))))

lemma bSet_models_infinity : (Fol.forced_in (⊤) (V β) (axiom_of_infinity)) := by
  change ⊤ ≤ _
  simp only [axiom_of_infinity, boolean_realize_sentence_all,
             boolean_realize_bounded_formula, boolean_realize_bounded_formula_and,
             boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_not,
             boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula_subset',
             boolean_realize_bounded_term_emptyset', boolean_realize_bounded_term_omega',
             boolean_realize_bounded_term, DVec.nth, Ord_f_is_Ord,
             V_forall, V_exists, V_eq]
  
  
  
  refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_
  · 
    exact le_trans bSet_axiom_of_infinity' inf_le_left
  · 
    exact le_trans bSet_axiom_of_infinity' inf_le_right
  · 
    apply le_iSup_of_le bSet.omega
    exact le_inf Ord_omega (bv_eq_refl _).symm.le
  · 
    
    
    
    exact le_trans le_top omega_least_is_limit

def axiom_of_regularity : sentence L_ZFC :=
  bd_all (bd_imp (bd_not (bd_equal (bd_var ⟨0, by omega⟩) emptyset'))
    (bd_ex (bd_and (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
      (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
        (bd_not (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))))))))

lemma bSet_models_regularity : (Fol.forced_in (⊤) (V β) (axiom_of_regularity)) := by
  change ⊤ ≤ _
  simp only [axiom_of_regularity, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_mem', boolean_realize_bounded_term_emptyset',
             boolean_realize_bounded_formula_not, boolean_realize_bounded_formula_ex,
             boolean_realize_bounded_formula_and, boolean_realize_bounded_term, DVec.nth,
             V_forall, V_exists, V_eq]
  apply le_iInf; intro x
  rw [← deduction_ba]
  
  rw [top_inf_eq]
  
  exact bSet_axiom_of_regularity x le_rfl

def zorns_lemma : sentence L_ZFC :=
  bd_all (bd_imp (bd_not (bd_equal (bd_var ⟨0, by omega⟩) emptyset'))
    (bd_imp
      (bd_all (bd_imp
        (bd_and (subset'' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
          (bd_all (bd_all (bd_imp
            (bd_and (mem' (bd_var ⟨1, by omega⟩) (bd_var ⟨2, by omega⟩))
                    (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩)))
            (bd_or (subset'' (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩))
                   (subset'' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩)))))))
        (mem' (union' (bd_var ⟨0, by omega⟩)) (bd_var ⟨1, by omega⟩))))
      (bd_ex (bd_and (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
        (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
          (bd_imp (subset'' (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩))
            (bd_equal (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩)))))))))

lemma bSet_models_Zorn : (Fol.forced_in (⊤) (V β) (zorns_lemma)) := by
  change ⊤ ≤ _
  simp only [zorns_lemma, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_not, boolean_realize_bounded_formula_and,
             boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_or,
             boolean_realize_bounded_formula_subset', boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_term_emptyset', boolean_realize_bounded_term_Union',
             boolean_realize_bounded_term, DVec.nth, V_forall, V_exists, V_eq]
  
  exact bSet_zorns_lemma'





def ZFC : SentTheory L_ZFC :=
  {axiom_of_emptyset, axiom_of_ordered_pairs, axiom_of_extensionality, axiom_of_union,
   axiom_of_powerset, axiom_of_infinity, axiom_of_regularity, zorns_lemma} ∪
  ⋃ (n : ℕ), axiom_of_collection '' (Set.univ : Set (bounded_formula L_ZFC (n + 2)))

abbrev zfcRoot : SentTheory L_ZFC :=
  {axiom_of_emptyset, axiom_of_ordered_pairs, axiom_of_extensionality, axiom_of_union,
   axiom_of_powerset, axiom_of_infinity, axiom_of_regularity, zorns_lemma} ∪
  ⋃ (n : ℕ), axiom_of_collection '' (Set.univ : Set (bounded_formula L_ZFC (n + 2)))

theorem zfcRoot_eq_ZFC : zfcRoot = ZFC := rfl


theorem bSet_models_ZFC : (Fol.all_forced_in (⊤) (V β) (ZFC)) := by
  simp only [all_forced_in]
  apply le_iInf; intro f; apply le_iInf; intro hf
  simp only [ZFC, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
             Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and] at hf
  rcases hf with (hf | ⟨n, ϕ, rfl⟩)
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bSet_models_emptyset
    · exact bSet_models_ordered_pairs
    · exact bSet_models_extensionality
    · exact bSet_models_union
    · exact bSet_models_powerset
    · exact bSet_models_infinity
    · exact bSet_models_regularity
    · exact bSet_models_Zorn
  · exact bSet_models_collection _


theorem ZFC_consistent {β : Type 0} [NontrivialCompleteBooleanAlgebra β] :
    SentTheory.is_consistent ZFC :=
  consis_of_exists_bmodel (β := β) (S := V β) bSet_models_ZFC





def is_func_f : bounded_formula L_ZFC 1 :=
  bd_all (bd_all (bd_all (bd_all
    (bd_imp
      (bd_and
        (mem' (pair' (bd_var ⟨3, by omega⟩) (bd_var ⟨1, by omega⟩)) (bd_var ⟨4, by omega⟩))
        (mem' (pair' (bd_var ⟨2, by omega⟩) (bd_var ⟨0, by omega⟩)) (bd_var ⟨4, by omega⟩)))
      (bd_imp (bd_equal (bd_var ⟨3, by omega⟩) (bd_var ⟨2, by omega⟩))
              (bd_equal (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩)))))))

@[simp]  lemma realize_is_func_f {f : V β} :
    boolean_realize_bounded_formula (DVec.cons f DVec.nil) is_func_f DVec.nil = is_func f := by
  simp only [is_func_f, is_func, boolean_realize_bounded_formula, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_formula_and, boolean_realize_bounded_term_pair',
             boolean_realize_bounded_term, DVec.nth, V_forall, V_eq]

def is_total'_f : bounded_formula L_ZFC 3 :=
  bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨3, by omega⟩))
    (bd_ex (bd_and
      (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨3, by omega⟩))
      (mem' (pair' (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩)) (bd_var ⟨2, by omega⟩)))))

@[simp]  lemma realize_is_total'_f {x y f : V β} :
    boolean_realize_bounded_formula
      (DVec.cons f (DVec.cons y (DVec.cons x DVec.nil))) is_total'_f DVec.nil =
    is_total x y f := by
  simp only [is_total'_f, is_total, boolean_realize_bounded_formula, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_ex,
             boolean_realize_bounded_term_pair', boolean_realize_bounded_term, DVec.nth,
             V_forall, V_exists, V_eq]

def is_total'_f₂ : bounded_formula L_ZFC 3 :=
  bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨2, by omega⟩))
    (bd_ex (bd_and
      (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨4, by omega⟩))
      (mem' (pair' (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩)) (bd_var ⟨2, by omega⟩)))))

@[simp]  lemma realize_is_total'_f₂ {x y f : V β} :
    boolean_realize_bounded_formula
      (DVec.cons f (DVec.cons y (DVec.cons x DVec.nil))) is_total'_f₂ DVec.nil =
    is_total y x f := by
  simp only [is_total'_f₂, is_total, boolean_realize_bounded_formula, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_ex,
             boolean_realize_bounded_term_pair', boolean_realize_bounded_term, DVec.nth,
             V_forall, V_exists, V_eq]

def is_func'_f : bounded_formula L_ZFC 3 :=
  bd_and (is_func_f.cast (by omega)) is_total'_f

def is_func'_f₂ : bounded_formula L_ZFC 3 :=
  bd_and (is_func_f.cast (by omega)) is_total'_f₂

@[simp]  lemma realize_is_func'_f {x y f : V β} :
    boolean_realize_bounded_formula
      (DVec.cons f (DVec.cons y (DVec.cons x DVec.nil))) is_func'_f DVec.nil =
    is_func' x y f := by
  simp only [is_func'_f, is_func', boolean_realize_bounded_formula_and,
             boolean_realize_cast_bounded_formula, DVec.trunc, realize_is_func_f,
             realize_is_total'_f]

@[simp]  lemma realize_is_func'_f₂ {x y f : V β} :
    boolean_realize_bounded_formula
      (DVec.cons f (DVec.cons y (DVec.cons x DVec.nil))) is_func'_f₂ DVec.nil =
    is_func' y x f := by
  simp only [is_func'_f₂, is_func', boolean_realize_bounded_formula_and,
             boolean_realize_cast_bounded_formula, DVec.trunc, realize_is_func_f,
             realize_is_total'_f₂]


def at_most_f : bounded_formula L_ZFC 2 :=
  bd_ex (bd_ex
    (bd_and
      (bd_and
        (subset'' (bd_var ⟨1, by omega⟩) (bd_var ⟨3, by omega⟩))
        (is_func'_f₂.cast (by omega)))
      (bd_all (bd_imp (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨3, by omega⟩))
        (bd_ex (bd_and
          (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨3, by omega⟩))
          (mem' (pair' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩)) (bd_var ⟨2, by omega⟩))))))))

@[simp]  lemma realize_at_most_f {x y : V β} :
    boolean_realize_bounded_formula (DVec.cons y (DVec.cons x DVec.nil)) at_most_f DVec.nil =
    larger_than x y := by
  simp only [at_most_f, boolean_realize_bounded_formula, boolean_realize_bounded_formula_ex,
             boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_formula_subset', boolean_realize_cast_bounded_formula,
             boolean_realize_bounded_term_pair', boolean_realize_bounded_term,
             DVec.trunc, DVec.nth, V_forall, V_exists, V_eq, realize_is_func'_f₂]
  unfold larger_than is_surj
  
  rfl

def is_inj_f : bounded_formula L_ZFC 1 :=
  bd_all (bd_all (bd_all (bd_all
    (bd_imp
      (bd_and
        (bd_and
          (mem' (pair' (bd_var ⟨3, by omega⟩) (bd_var ⟨1, by omega⟩)) (bd_var ⟨4, by omega⟩))
          (mem' (pair' (bd_var ⟨2, by omega⟩) (bd_var ⟨0, by omega⟩)) (bd_var ⟨4, by omega⟩)))
        (bd_equal (bd_var ⟨1, by omega⟩) (bd_var ⟨0, by omega⟩)))
      (bd_equal (bd_var ⟨3, by omega⟩) (bd_var ⟨2, by omega⟩))))))

@[simp]  lemma realize_is_inj_f (f : V β) :
    boolean_realize_bounded_formula (DVec.cons f DVec.nil) is_inj_f DVec.nil = is_inj f := by
  simp only [is_inj_f, is_inj, boolean_realize_bounded_formula, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_formula_and, boolean_realize_bounded_term_pair',
             boolean_realize_bounded_term, DVec.nth, V_forall, V_eq]

def injects_into_f : bounded_formula L_ZFC 2 :=
  bd_ex (bd_and is_func'_f (is_inj_f.cast (by omega)))

@[simp]  lemma realize_injects_into {x y : V β} :
    boolean_realize_bounded_formula (DVec.cons y (DVec.cons x DVec.nil)) injects_into_f DVec.nil =
    injects_into x y := by
  simp only [injects_into_f, boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_and,
             boolean_realize_cast_bounded_formula, DVec.trunc, realize_is_func'_f,
             realize_is_inj_f, V_exists]
  unfold injects_into
  rfl

def non_empty_f : bounded_formula L_ZFC 1 := bd_not (bd_equal (bd_var ⟨0, by omega⟩) emptyset')

@[simp]  lemma non_empty_f_is_non_empty {x : V β} :
    boolean_realize_bounded_formula (DVec.cons x DVec.nil) non_empty_f DVec.nil = not_empty x := by
  simp only [non_empty_f, not_empty, boolean_realize_bounded_formula_not,
             boolean_realize_bounded_formula, boolean_realize_bounded_term_emptyset',
             boolean_realize_bounded_term, DVec.nth, V_eq]
  rfl






def CH_f : sentence L_ZFC :=
  bd_all (bd_imp Ord_f
    (bd_or
      (substmax_bounded_formula at_most_f omega')
      (subst0_bounded_formula at_most_f (Powerset omega'))))

lemma CH_f_is_CH : (Fol.boolean_realize_sentence (V β) (CH_f)) = CH₂ := by
  
  
  have h1 : ∀ x : V β, boolean_realize_bounded_formula (DVec.cons x DVec.nil)
      (substmax_bounded_formula at_most_f omega') DVec.nil =
      boolean_realize_bounded_formula
        (DVec.cons x (DVec.cons (bSet.omega : V β) DVec.nil)) at_most_f DVec.nil := by
    intro x; rfl
  have h2 : ∀ x : V β, boolean_realize_bounded_formula (DVec.cons x DVec.nil)
      (subst0_bounded_formula at_most_f (Powerset omega')) DVec.nil =
      boolean_realize_bounded_formula
        (DVec.cons (bv_powerset (bSet.omega : V β)) (DVec.cons x DVec.nil)) at_most_f DVec.nil := by
    intro x; rfl
  simp only [CH_f, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_or, Ord_f_is_Ord, h1, h2, realize_at_most_f,
             imp, CH₂, compl_iSup, compl_inf, compl_compl, sup_assoc]
  
  
  refine iInf_congr fun x => ?_
  erw [realize_at_most_f, realize_at_most_f]

lemma CH_f_sound {Γ : β} : ((Fol.forced_in (Γ) (V β) (CH_f))) ↔ Γ ≤ CH₂ := by
  change _ ≤ _ ↔ _ ≤ _
  rw [CH_f_is_CH]

lemma neg_CH_f_sound {Γ : β} : ((Fol.forced_in (Γ) (V β) ((bd_not CH_f : sentence L_ZFC)))) ↔ Γ ≤ CH₂ᶜ := by
  change _ ≤ _ ↔ _ ≤ _
  rw [boolean_realize_sentence_not, CH_f_is_CH]





open PSet Cardinal

section CH_unprovable


lemma V_𝔹_cohen_models_neg_CH : (Fol.forced_in (⊤) (V (𝔹_cohen)) ((bd_not CH_f : sentence L_ZFC))) := by
  rw [neg_CH_f_sound]; exact neg_CH₂

instance V_𝔹_nonempty : Nonempty (V (𝔹_cohen)) := ⟨bSet.empty⟩

theorem CH_f_unprovable : ¬ ((Fol.SentTheory.sprovable (ZFC) (CH_f))) :=
  unprovable_of_model_neg (V (𝔹_cohen)) bSet_models_ZFC nontrivial_bot_lt_top V_𝔹_cohen_models_neg_CH

end CH_unprovable

open collapse_algebra

section neg_CH_unprovable

instance V_𝔹_collapse_nonempty : Nonempty (V 𝔹_collapse) := ⟨bSet.empty⟩

lemma V_𝔹_collapse_models_CH : (Fol.forced_in (⊤) (V 𝔹_collapse) (CH_f)) := by
  rw [CH_f_sound]; exact CH₂_true

theorem neg_CH_f_unprovable : ¬ ((Fol.SentTheory.sprovable (ZFC) ((bd_not CH_f : sentence L_ZFC)))) := by
  apply unprovable_of_model_neg (V 𝔹_collapse) bSet_models_ZFC nontrivial_bot_lt_top
  rw [forced_in_not]
  exact V_𝔹_collapse_models_CH

end neg_CH_unprovable





section CH_formula_sec

def Powerset_t : term L_ZFC → term L_ZFC := preterm.app (preterm.func ZFC_func.P)
def omega_t : term L_ZFC := preterm.func ZFC_func.ω
def leq_f : formula L_ZFC := at_most_f.fst
def is_ordinal : formula L_ZFC := Ord_f.fst

def CH_formula : formula L_ZFC :=
  (Fol.preformula.all (((Fol.preformula.imp (is_ordinal) (or' ((Fol.subst_formula (leq_f) (omega_t) (1))) ((Fol.subst_formula (leq_f) (Powerset_t omega_t) (0))))))))

lemma CH_f_fst : CH_f.fst = CH_formula := by
  simp only [CH_f, CH_formula, bounded_preformula.fst, substmax_bounded_formula_fst,
             subst0_bounded_formula_fst, leq_f, is_ordinal]
  rfl

end CH_formula_sec
