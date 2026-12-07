import Conjectures.Erdos.P501V2.Flypitch4.Compactness
import Mathlib.Order.Zorn

open Set

namespace Fol

universe u v

variable {L : Language.{u}}




lemma saxm' {T : SentTheory L} {ψ : sentence L} (h : ψ ∈ T) : Fol.SentTheory.sprovable T ψ :=
  ⟨prf.axm (Set.mem_image_of_mem _ h)⟩


lemma sweakening' {T T' : SentTheory L} (h_sub : T ⊆ T') {ψ : sentence L}
    (h : Fol.SentTheory.sprovable T ψ) : Fol.SentTheory.sprovable T' ψ :=
  weakening' (Set.image_mono h_sub) h


lemma snot_and_self'' {T : SentTheory L} {ψ : sentence L}
    (H₁ : Fol.SentTheory.sprovable T ψ) (H₂ : Fol.SentTheory.sprovable T (bd_not ψ)) : Fol.SentTheory.sprovable T bd_falsum :=
  
  impE' _ H₂ H₁


lemma sfalsumE {T : SentTheory L} {ψ : sentence L} (h : Fol.SentTheory.sprovable T bd_falsum) : Fol.SentTheory.sprovable T ψ := by
  apply falsumE'
  exact weakening1' h


lemma simpI {T : SentTheory L} {ψ ϕ : sentence L} (h : Fol.SentTheory.sprovable T ψ) : Fol.SentTheory.sprovable (insert ϕ T) ψ :=
  sweakening' (Set.subset_insert ϕ T) h



private lemma sentTheory_insert_fst (ψ : sentence L) (T : SentTheory L) :
    (insert ψ T).fst = insert ψ.fst T.fst := by
  simp [SentTheory.fst, Set.image_insert_eq]

private lemma sentTheory_insert_bd_not_fst (ψ : sentence L) (T : SentTheory L) :
    (insert (bd_not ψ) T).fst = insert (Fol.not' ψ.fst) T.fst := by
  simp only [SentTheory.fst, Set.image_insert_eq, bounded_preformula.fst_bd_not]




lemma consis_not_of_not_provable {T : SentTheory L} {f : sentence L}
    (h : ¬ Fol.SentTheory.sprovable T f) : (insert (bd_not f) T).is_consistent := by
  simp only [SentTheory.is_consistent]
  intro hc
  apply h
  rw [sentTheory_insert_bd_not_fst] at hc
  exact falsumE' hc


lemma inconsis_not_of_provable {T : SentTheory L} {f : sentence L}
    (H : Fol.SentTheory.sprovable T f) : ¬ (insert (bd_not f) T).is_consistent := by
  intro hcons
  have h1 : Fol.SentTheory.sprovable (insert (bd_not f) T) f := simpI H
  have h2 : Fol.SentTheory.sprovable (insert (bd_not f) T) (bd_not f) := saxm' (Set.mem_insert _ _)
  exact hcons (snot_and_self'' h1 h2)


lemma provable_of_inconsis_not {T : SentTheory L} {f : sentence L}
    (h : ¬ (insert (bd_not f) T).is_consistent) : Fol.SentTheory.sprovable T f := by
  by_contra hnot
  exact h (consis_not_of_not_provable hnot)




lemma can_extend (T : SentTheory L) (ψ : sentence L) (h : T.is_consistent) :
    (insert ψ T).is_consistent ∨ (insert (bd_not ψ) T).is_consistent := by
  by_contra hall
  simp only [not_or] at hall
  obtain ⟨H1, H2⟩ := hall
  have hnotpsi : Fol.SentTheory.sprovable T (bd_not ψ) := by
    simp only [SentTheory.is_consistent, not_not] at H1
    rw [sentTheory_insert_fst] at H1
    simp only [SentTheory.sprovable, SentTheory.fst, bd_not, bounded_preformula.fst]
    exact impI' H1
  have hpsi : Fol.SentTheory.sprovable T ψ := provable_of_inconsis_not H2
  exact h (snot_and_self'' hpsi hnotpsi)




def Theory_over (T : SentTheory L) (hT : T.is_consistent) : Type u :=
  { T' : SentTheory L // T ⊆ T' ∧ T'.is_consistent }


def over_self (T : SentTheory L) (hT : T.is_consistent) : Theory_over T hT :=
  ⟨T, le_refl _, hT⟩


def Theory_over_subset {T : SentTheory L} {hT : T.is_consistent} :
    Theory_over T hT → Theory_over T hT → Prop :=
  fun T1 T2 => T1.val ⊆ T2.val

instance {T : SentTheory L} {hT : T.is_consistent} : HasSubset (Theory_over T hT) :=
  ⟨Theory_over_subset⟩

instance {T : SentTheory L} {hT : T.is_consistent} : Nonempty (Theory_over T hT) :=
  ⟨over_self T hT⟩




private lemma TO_trans {T : SentTheory L} {hT : T.is_consistent}
    {a b c : Theory_over T hT}
    (hab : Theory_over_subset a b) (hbc : Theory_over_subset b c) :
    Theory_over_subset a c :=
  fun x hx => hbc (hab hx)


private lemma TO_fst_subset {T : SentTheory L} {hT : T.is_consistent}
    {a b : Theory_over T hT} (h : Theory_over_subset a b)
    {f : formula L} (hf : f ∈ a.val.fst) : f ∈ b.val.fst := by
  simp only [SentTheory.fst, Set.mem_image] at hf ⊢
  obtain ⟨s, hs, rfl⟩ := hf
  exact ⟨s, h hs, rfl⟩


lemma consis_limit {T : SentTheory L} {hT : T.is_consistent}
    (Ts : Set (Theory_over T hT)) (h_chain : IsChain Theory_over_subset Ts) :
    (T ∪ ⋃₀ (Subtype.val '' Ts)).is_consistent := by
  simp only [SentTheory.is_consistent]
  intro h_inconsis
  by_cases hne : Ts.Nonempty
  · haveI : DecidableEq (formula L) := fun x y => Classical.propDecidable _
    obtain ⟨Γ, H_prov, H_sub⟩ := proof_compactness h_inconsis
    
    have h_wit : ∀ f ∈ (Γ : Set (formula L)), f ∈ T.fst ∨
        ∃ Tf : Theory_over T hT, Tf ∈ Ts ∧ f ∈ Tf.val.fst := by
      intro f hf
      rcases H_sub hf with ⟨s, hs | ⟨t, ⟨Tf, hTf, rfl⟩, hst⟩, rfl⟩
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr ⟨Tf, hTf, ⟨s, hst, rfl⟩⟩
    
    
    have key : ∀ (S : Finset (formula L)),
        (∀ f ∈ (S : Set (formula L)), f ∈ T.fst ∨
          ∃ Tf : Theory_over T hT, Tf ∈ Ts ∧ f ∈ Tf.val.fst) →
        ∃ T_max : Theory_over T hT, T_max ∈ Ts ∧
          (S : Set (formula L)) ⊆ T_max.val.fst := by
      intro S
      induction S using Finset.induction with
      | empty =>
          intro _; obtain ⟨m, hm⟩ := hne; exact ⟨m, hm, by simp⟩
      | insert a s hnotmem ih =>
          intro hfw
          have hfw_s : ∀ g ∈ (s : Set (formula L)), g ∈ T.fst ∨
              ∃ Tf : Theory_over T hT, Tf ∈ Ts ∧ g ∈ Tf.val.fst :=
            fun g hg => hfw g (Set.mem_of_mem_of_subset hg
              (Finset.coe_subset.mpr (Finset.subset_insert a s)))
          obtain ⟨T_prev, hT_prev, hs_sub⟩ := ih hfw_s
          rcases hfw a (Finset.mem_coe.mpr (Finset.mem_insert_self a s)) with haT | ⟨Tf, hTf, haTf⟩
          · 
            refine ⟨T_prev, hT_prev, by
              simp only [Finset.coe_insert]
              intro g hg
              rcases Set.mem_insert_iff.mp hg with rfl | hg'
              · simp only [SentTheory.fst, Set.mem_image] at haT ⊢
                obtain ⟨s', hs', rfl⟩ := haT
                exact ⟨s', T_prev.property.1 hs', rfl⟩
              · exact hs_sub hg'⟩
          · 
            rcases eq_or_ne T_prev Tf with rfl | hne_TPTf
            · 
              exact ⟨T_prev, hT_prev, by
                simp only [Finset.coe_insert]
                intro g hg
                rcases Set.mem_insert_iff.mp hg with rfl | hg'
                · exact haTf
                · exact hs_sub hg'⟩
            · 
              rcases h_chain hT_prev hTf hne_TPTf with h | h
              · 
                exact ⟨Tf, hTf, by
                  simp only [Finset.coe_insert]
                  intro g hg
                  rcases Set.mem_insert_iff.mp hg with rfl | hg'
                  · exact haTf
                  · exact TO_fst_subset h (hs_sub hg')⟩
              · 
                exact ⟨T_prev, hT_prev, by
                  simp only [Finset.coe_insert]
                  intro g hg
                  rcases Set.mem_insert_iff.mp hg with rfl | hg'
                  · exact TO_fst_subset h haTf
                  · exact hs_sub hg'⟩
    obtain ⟨T_max, _, hΓ_sub⟩ := key Γ h_wit
    exact T_max.property.2 (weakening' hΓ_sub H_prov)
  · simp only [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    apply hT
    have : (T ∪ ⋃₀ ((fun a : Theory_over T hT => a.val) '' (∅ : Set (Theory_over T hT)))).fst =
        T.fst := by simp [SentTheory.fst]
    exact this ▸ h_inconsis




noncomputable def limit_theory {T : SentTheory L} {hT : T.is_consistent}
    (Ts : Set (Theory_over T hT)) (h_chain : IsChain Theory_over_subset Ts) :
    Σ' (T_lim : Theory_over T hT), ∀ T' ∈ Ts, T'.val ⊆ T_lim.val := by
  refine ⟨⟨T ∪ ⋃₀ (Subtype.val '' Ts), ?_, consis_limit Ts h_chain⟩, ?_⟩
  · exact Set.subset_union_left
  · intro T' hT' ψ hψ
    apply Set.mem_union_right
    refine ⟨T'.val, ?_, hψ⟩
    exact Set.mem_image_of_mem Subtype.val hT'




lemma can_use_zorn {T : SentTheory L} {hT : T.is_consistent} :
    (∀ c : Set (Theory_over T hT), IsChain Theory_over_subset c →
      ∃ ub : Theory_over T hT, ∀ a ∈ c, a ⊆ ub) ∧
    (∀ (a b c : Theory_over T hT),
      Theory_over_subset a b → Theory_over_subset b c → Theory_over_subset a c) :=
  ⟨fun c h_chain => ⟨(limit_theory c h_chain).fst, (limit_theory c h_chain).snd⟩,
   fun _a _b _c hab hbc => fun x hx => hbc (hab hx)⟩




noncomputable def maximal_extension (T : SentTheory L) (hT : T.is_consistent) :
    Σ' (T_max : Theory_over T hT), ∀ T' : Theory_over T hT, T_max ⊆ T' → T' ⊆ T_max := by
  have htrans : ∀ {a b c : Theory_over T hT},
      Theory_over_subset a b → Theory_over_subset b c → Theory_over_subset a c :=
    fun hab hbc => can_use_zorn.2 _ _ _ hab hbc
  have h_zorn : ∃ m : Theory_over T hT, ∀ a : Theory_over T hT,
      Theory_over_subset m a → Theory_over_subset a m :=
    @exists_maximal_of_chains_bounded (Theory_over T hT) Theory_over_subset
      can_use_zorn.1 @htrans
  exact ⟨h_zorn.choose, fun T' hT1 => h_zorn.choose_spec T' (fun x hx => hT1 hx)⟩




lemma cannot_extend_maximal_extension {T : SentTheory L} {hT : T.is_consistent}
    (T_max' : Σ' (T_max : Theory_over T hT), ∀ T' : Theory_over T hT, T_max ⊆ T' → T' ⊆ T_max)
    (ψ : sentence L)
    (H : (insert ψ T_max'.fst.val).is_consistent)
    (H1 : ψ ∉ T_max'.fst.val) : False := by
  have T_over_T : T ⊆ T_max'.fst.val := T_max'.fst.property.1
  let T_bad : Theory_over T hT :=
    ⟨insert ψ T_max'.fst.val,
     fun x hx => Set.mem_insert_of_mem ψ (T_over_T hx),
     H⟩
  have h_sub : Theory_over_subset T_max'.fst T_bad :=
    fun x hx => Set.mem_insert_of_mem ψ hx
  have h_max : Theory_over_subset T_bad T_max'.fst := T_max'.snd T_bad h_sub
  exact H1 (h_max (Set.mem_insert ψ T_max'.fst.val))




def SentTheory.is_complete (T : SentTheory L) : Prop :=
  T.is_consistent ∧ ∀ ψ : sentence L, ψ ∈ T ∨ bd_not ψ ∈ T




lemma complete_maximal_extension_of_consis {T : SentTheory L} {hT : T.is_consistent} :
    (maximal_extension T hT).fst.val.is_complete := by
  refine ⟨(maximal_extension T hT).fst.property.right, ?_⟩
  intro ψ
  by_cases hmem : ψ ∈ (maximal_extension T hT).fst.val
  · exact Or.inl hmem
  · apply Or.inr
    by_contra hnot
    have hT_max_consis := (maximal_extension T hT).fst.property.right
    rcases can_extend (maximal_extension T hT).fst.val ψ hT_max_consis with h | h
    · exact cannot_extend_maximal_extension _ ψ h hmem
    · exact cannot_extend_maximal_extension _ (bd_not ψ) h hnot




noncomputable def completion_of_consis (T : SentTheory L) (h_consis : T.is_consistent) :
    Σ' (T' : Theory_over T h_consis), T'.val.is_complete :=
  ⟨(maximal_extension T h_consis).fst, complete_maximal_extension_of_consis⟩

end Fol
