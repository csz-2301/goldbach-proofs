import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.RandomForcing

open MeasureTheory ProbabilityTheory Set Flypitch bSet
open scoped ENNReal Flypitch

namespace Flypitch.MeasureAlgebra

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}


theorem mk_congr {s t : Set X} (h : s = t) {hs : MeasurableSet s} {ht : MeasurableSet t} :
    mk μ s hs = mk μ t ht := by
  subst h; rfl

end Flypitch.MeasureAlgebra

namespace Flypitch.Erdos501.RandomForcing

variable {ι : Type}



lemma measurableSet_eqF {G F : RandomAlgebra.Ω ι → (ℕ → Bool)} (hG : Measurable G)
    (hF : Measurable F) : MeasurableSet {x | G x = F x} := by
  have h : {x | G x = F x} = ⋂ n, {x | G x n = F x n} := by
    ext x; simp [funext_iff]
  rw [h]
  exact MeasurableSet.iInter fun n =>
    measurableSet_eq_fun ((measurable_pi_apply n).comp hG) ((measurable_pi_apply n).comp hF)



theorem bv_eq_mkReal {G F : RandomAlgebra.Ω ι → (ℕ → Bool)} (hG : Measurable G)
    (hF : Measurable F) :
    (bv_eq (mkReal G hG) (mkReal F hF)) =
      MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | G x = F x} (measurableSet_eqF hG hF) := by
  rw [bv_eq_unfold]
  simp only [mkReal_bval, mkReal_func, mem_mkReal, imp_iff, MeasureAlgebra.mk_compl,
    MeasureAlgebra.mk_sup]
  rw [MeasureAlgebra.iInf_mk, MeasureAlgebra.iInf_mk, MeasureAlgebra.mk_inf]
  apply MeasureAlgebra.mk_congr
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, funext_iff]
  constructor
  · rintro ⟨h1, h2⟩ n
    rcases h1 ⟨n⟩ with h | h <;> rcases h2 ⟨n⟩ with h' | h' <;> simp_all
  · intro h
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rw [h n.down]; exact (em _).symm
    · rw [h n.down]; exact (em _).symm





abbrev RealCode (ι : Type) : Type := {F : RandomAlgebra.Ω ι → (ℕ → Bool) // Measurable F}





noncomputable def borelName (T : Set ι) (B : Set ((T → (ℕ → Bool)) × (ℕ → Bool)))
    (hB : MeasurableSet B) : bSet (randomAlgebra ι) :=
  ⟨RealCode ι, fun F => mkReal F.1 F.2,
    fun F => MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | (T.domRestrict x, F.1 x) ∈ B}
      (hB.preimage (T.measurable_restrict.prodMk F.2))⟩

variable (T : Set ι) {B : Set ((T → (ℕ → Bool)) × (ℕ → Bool))} (hB : MeasurableSet B)

@[simp]  lemma borelName_type : (borelName T B hB).type = RealCode ι := rfl
@[simp]  lemma borelName_func (F : (borelName T B hB).type) :
    (borelName T B hB).func F = mkReal F.1 F.2 := rfl
@[simp]  lemma borelName_bval (F : (borelName T B hB).type) : (borelName T B hB).bval F =
    MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | (T.domRestrict x, F.1 x) ∈ B}
      (hB.preimage (T.measurable_restrict.prodMk F.2)) := rfl


theorem mem_borelName_mkReal {G : RandomAlgebra.Ω ι → (ℕ → Bool)} (hG : Measurable G) :
    (mem (mkReal G hG) (borelName T B hB)) =
      MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | (T.domRestrict x, G x) ∈ B}
        (hB.preimage (T.measurable_restrict.prodMk hG)) := by
  rw [mem_unfold]
  simp only [borelName_bval, borelName_func]
  apply le_antisymm
  · apply iSup_le
    intro F
    rw [bv_eq_mkReal, MeasureAlgebra.mk_inf, MeasureAlgebra.mk_le_mk,
      MeasureAlgebra.ae_le_set_iff_ae_imp]
    refine Filter.Eventually.of_forall fun x hx => ?_
    obtain ⟨hxB, hxeq⟩ := hx
    show (T.domRestrict x, G x) ∈ B
    rw [hxeq]
    exact hxB
  · refine le_iSup_of_le ⟨G, hG⟩ ?_
    have h : (bv_eq (mkReal G hG) (mkReal (⟨G, hG⟩ : RealCode ι).1 (⟨G, hG⟩ : RealCode ι).2)) = ⊤ :=
      bv_eq_refl _
    rw [h, inf_top_eq]


theorem mem_borelName_le_subset_omega (y : bSet (randomAlgebra ι)) :
    mem y (borelName T B hB) ≤ bSet.subset y omega := by
  rw [mem_unfold]
  apply iSup_le
  intro F
  simp only [borelName_bval, borelName_func]
  calc _ ≤ (bSet.subset (mkReal F.1 F.2) omega) ⊓ (bv_eq y (mkReal F.1 F.2)) :=
        inf_le_inf_right _ (le_trans le_top (mkReal_definite F.2))
    _ ≤ bSet.subset y omega := subst_congr_subset_left




theorem mem_borelName (y : bSet (randomAlgebra ι)) (hy : ⊤ ≤ bSet.subset y omega) :
    ∃ (G : RandomAlgebra.Ω ι → (ℕ → Bool)) (hG : Measurable G),
      ⊤ ≤ bv_eq y (mkReal G hG) ∧ (mem y (borelName T B hB)) =
        MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | (T.domRestrict x, G x) ∈ B}
          (hB.preimage (T.measurable_restrict.prodMk hG)) := by
  obtain ⟨G, hG, -, -, -, heq⟩ := exists_mkReal_bv_eq y hy
  refine ⟨G, hG, heq, ?_⟩
  rw [← mem_borelName_mkReal T hB hG]
  apply le_antisymm
  · calc mem y (borelName T B hB) = (bv_eq y (mkReal G hG)) ⊓ (mem y (borelName T B hB)) := by
          rw [top_le_iff.mp heq, top_inf_eq]
      _ ≤ _ := subst_congr_mem_left
  · calc mem (mkReal G hG) (borelName T B hB)
        = (bv_eq (mkReal G hG) y) ⊓ (mem (mkReal G hG) (borelName T B hB)) := by
          rw [bv_eq_symm, top_le_iff.mp heq, top_inf_eq]
      _ ≤ _ := subst_congr_mem_left




def codeP (z : ℕ → (ℕ → Bool)) : ℕ → Bool := fun m => z (Nat.unpair m).1 (Nat.unpair m).2


def decodeP (r : ℕ → Bool) : ℕ → (ℕ → Bool) := fun n k => r (Nat.pair n k)

@[simp]  lemma decodeP_codeP (z : ℕ → (ℕ → Bool)) : decodeP (codeP z) = z := by
  funext n k
  simp [decodeP, codeP]

lemma measurable_codeP : Measurable codeP :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

lemma measurable_decodeP : Measurable decodeP :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _


noncomputable def profileName (π : ℕ → ι) : bSet (randomAlgebra ι) :=
  mkReal (fun x => codeP (fun n => x (π n)))
    (measurable_codeP.comp (Measurable.of_eval fun n => measurable_pi_apply (π n)))


noncomputable def profilesName {A : Type} (J : Set A) (π : A → ℕ → ι) : bSet (randomAlgebra ι) :=
  ⟨J, fun a => profileName (π a), fun _ => ⊤⟩

@[simp]  lemma profilesName_type {A : Type} (J : Set A) (π : A → ℕ → ι) :
    (profilesName J π).type = J := rfl
@[simp]  lemma profilesName_func {A : Type} (J : Set A) (π : A → ℕ → ι)
    (a : (profilesName J π).type) : (profilesName J π).func a = profileName (π a.1) := rfl
@[simp]  lemma profilesName_bval {A : Type} (J : Set A) (π : A → ℕ → ι)
    (a : (profilesName J π).type) : (profilesName J π).bval a = ⊤ := rfl



theorem iSup_mem_profilesName {A : Type} (J : Set A) (π : A → ℕ → ι)
    (Bdot : bSet (randomAlgebra ι)) :
    (⨆ z : bSet (randomAlgebra ι), mem z (profilesName J π) ⊓ mem z Bdot) =
      ⨆ a : J, (mem (profileName (π a)) Bdot) := by
  apply le_antisymm
  · apply iSup_le
    intro z
    rw [mem_unfold, iSup_inf_eq]
    apply iSup_mono
    intro a
    simp only [profilesName_bval, profilesName_func, top_inf_eq]
    exact subst_congr_mem_left
  · apply iSup_le
    intro a
    apply le_iSup_of_le (profileName (π a))
    refine le_inf (le_trans le_top ?_) le_rfl
    rw [mem_unfold]
    apply le_iSup_of_le a
    exact le_inf le_rfl (le_of_eq (bv_eq_refl _).symm)

variable {B' : Set ((T → (ℕ → Bool)) × (ℕ → (ℕ → Bool)))}

lemma measurableSet_decodeP_preimage (hB' : MeasurableSet B') :
    MeasurableSet {p : (T → (ℕ → Bool)) × (ℕ → Bool) | (p.1, decodeP p.2) ∈ B'} :=
  hB'.preimage (measurable_fst.prodMk (measurable_decodeP.comp measurable_snd))



noncomputable def borelNameP (hB' : MeasurableSet B') : bSet (randomAlgebra ι) :=
  borelName T {p | (p.1, decodeP p.2) ∈ B'} (measurableSet_decodeP_preimage T hB')




theorem mem_borelNameP_profileName (hB' : MeasurableSet B') (π : ℕ → ι) :
    (mem (profileName π) (borelNameP T hB')) =
      MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | (T.domRestrict x, fun n => x (π n)) ∈ B'}
        (hB'.preimage
          (T.measurable_restrict.prodMk (Measurable.of_eval fun n => measurable_pi_apply (π n)))) := by
  unfold profileName borelNameP
  rw [mem_borelName_mkReal]
  apply MeasureAlgebra.mk_congr
  ext x
  simp





noncomputable def measGtP (hB' : MeasurableSet B') (ε : ℝ≥0∞) : randomAlgebra ι :=
  MeasureAlgebra.mk (RandomAlgebra.μ_random ι)
    {x | ε < Measure.infinitePi (fun _ : ℕ => RandomAlgebra.cantorMeasure)
      (Prod.mk (T.domRestrict x) ⁻¹' B')}
    (measurableSet_lt measurable_const
      ((measurable_measure_prodMk_left hB').comp T.measurable_restrict))



open Classical in

noncomputable def extT (T : Set ι) (t : T → (ℕ → Bool)) : RandomAlgebra.Ω ι :=
  fun i => if h : i ∈ T then t ⟨i, h⟩ else fun _ => false

lemma measurable_extT : Measurable (extT T) := by
  classical
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ T
  · simp only [extT, h, dite_true]; exact measurable_pi_apply _
  · simp only [extT, h, dite_false]; exact measurable_const

@[simp]  lemma restrict_extT (t : T → (ℕ → Bool)) : T.domRestrict (extT T t) = t := by
  funext s
  simp [extT, s.2]



theorem exists_countable_restrict_preimage {A : Set (RandomAlgebra.Ω ι)} (hA : MeasurableSet A) :
    ∃ T : Set ι, T.Countable ∧
      ∃ Q : Set (T → (ℕ → Bool)), MeasurableSet Q ∧ A = T.domRestrict ⁻¹' Q := by
  obtain ⟨T, t, hT, hAt⟩ := hA.eq_preimage_restrict_countable
  refine ⟨T, hT, extT T ⁻¹' A, measurable_extT T hA, ?_⟩
  ext x
  simp only [mem_preimage]
  rw [hAt]
  simp only [mem_preimage, restrict_extT]


theorem μ_random_restrict_preimage {Q : Set (T → (ℕ → Bool))} (hQ : MeasurableSet Q) :
    RandomAlgebra.μ_random ι (T.domRestrict ⁻¹' Q) =
      Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) Q := by
  rw [← map_restrict T, Measure.map_apply T.measurable_restrict hQ]














theorem fullness (hB' : MeasurableSet B') {A : Type} {J : Set A} (hJ : ¬ J.Countable)
    {π : A → ℕ → ι} (hπ : ∀ a, Function.Injective (π a))
    (hdisj : ∀ a b, a ≠ b → Disjoint (Set.range (π a)) (Set.range (π b)))
    (hT : T.Countable) {ε : ℝ≥0∞} (hε : 0 < ε) :
    measGtP T hB' ε ≤ ⨆ a : J, (mem (profileName (π a)) (borelNameP T hB')) := by
  classical
  by_contra hlt
  set c : randomAlgebra ι := ⨆ a : J, (mem (profileName (π a)) (borelNameP T hB')) with hc
  
  have hq : ⊥ < measGtP T hB' ε ⊓ cᶜ := by
    rw [bot_lt_iff_ne_bot, ← @sdiff_eq (randomAlgebra ι) _ _ _]
    exact fun h => hlt (sdiff_eq_bot_iff.mp h)
  
  obtain ⟨Aq, hAq, hAq_eq⟩ := MeasureAlgebra.exists_rep (measGtP T hB' ε ⊓ cᶜ)
  obtain ⟨S, hS, Q₀, hQ₀, hAqS⟩ := exists_countable_restrict_preimage hAq
  have hTT' : T ⊆ T ∪ S := subset_union_left
  have hST' : S ⊆ T ∪ S := subset_union_right
  have hT'c : (T ∪ S).Countable := hT.union hS
  let resT : ((T ∪ S : Set ι) → (ℕ → Bool)) → (T → (ℕ → Bool)) := fun t s => t ⟨s, hTT' s.2⟩
  let resS : ((T ∪ S : Set ι) → (ℕ → Bool)) → (S → (ℕ → Bool)) := fun t s => t ⟨s, hST' s.2⟩
  have hresT : Measurable resT := Measurable.of_eval fun s => measurable_pi_apply _
  have hresS : Measurable resS := Measurable.of_eval fun s => measurable_pi_apply _
  let Q : Set ((T ∪ S : Set ι) → (ℕ → Bool)) := resS ⁻¹' Q₀
  have hQ : MeasurableSet Q := hresS hQ₀
  have hAqQ : Aq = (T ∪ S).domRestrict ⁻¹' Q := by
    rw [hAqS]; rfl
  let B'' : Set (((T ∪ S : Set ι) → (ℕ → Bool)) × (ℕ → (ℕ → Bool))) := {p | (resT p.1, p.2) ∈ B'}
  have hB'' : MeasurableSet B'' := hB'.preimage ((hresT.comp measurable_fst).prodMk measurable_snd)
  
  have hQpos : 0 < Measure.infinitePi (fun _ : (T ∪ S : Set ι) => RandomAlgebra.cantorMeasure) Q := by
    rw [← hAq_eq, MeasureAlgebra.bot_lt_iff_meas_pos, MeasureAlgebra.meas_mk, hAqQ,
      μ_random_restrict_preimage _ hQ] at hq
    exact hq
  
  have hfib : ∀ᵐ t ∂(Measure.infinitePi (fun _ : (T ∪ S : Set ι) => RandomAlgebra.cantorMeasure)),
      t ∈ Q → ε ≤ Measure.infinitePi (fun _ : ℕ => RandomAlgebra.cantorMeasure)
        (Prod.mk t ⁻¹' B'') := by
    have hle : MeasureAlgebra.mk (RandomAlgebra.μ_random ι) Aq hAq ≤ measGtP T hB' ε := by
      rw [hAq_eq]; exact inf_le_left
    unfold measGtP at hle
    rw [MeasureAlgebra.mk_le_mk, MeasureAlgebra.ae_le_set_iff_ae_imp] at hle
    rw [← map_restrict (T ∪ S)]
    refine (ae_map_iff (μ := RandomAlgebra.μ_random ι)
      ((T ∪ S).measurable_restrict (X := fun _ : ι => ℕ → Bool)).aemeasurable
      (p := fun t => t ∈ Q → ε ≤ Measure.infinitePi (fun _ : ℕ => RandomAlgebra.cantorMeasure)
        (Prod.mk t ⁻¹' B''))
      (hQ.imp (measurableSet_le measurable_const (measurable_measure_prodMk_left hB'')))).mpr ?_
    refine hle.mono fun x hx hxQ => ?_
    have hxA : x ∈ Aq := by rw [hAqQ]; exact hxQ
    exact (hx hxA).le
  
  obtain ⟨a, haJ, -, hpos⟩ :=
    exists_fresh_petal_of_fiber_pos hJ hπ hdisj hT'c hQ hB'' hε hQpos hfib
  
  refine absurd (lt_of_lt_of_le hpos ?_) (lt_irrefl _)
  calc _ ≤ cᶜ ⊓ c := inf_le_inf ?_ ?_
    _ = ⊥ := compl_inf_eq_bot
  · refine (MeasureAlgebra.mk_congr hAqQ.symm (ht := hAq)).trans_le ?_
    rw [hAq_eq]
    exact inf_le_right
  · have h1 : (mem (profileName (π a)) (borelNameP T hB')) ≤ c :=
      le_iSup (fun a : J => mem (profileName (π a)) (borelNameP T hB')) ⟨a, haJ⟩
    rw [mem_borelNameP_profileName] at h1
    exact h1

end Flypitch.Erdos501.RandomForcing
