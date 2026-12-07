import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.Cylinders
import Conjectures.Erdos.P501V2.Flypitch4.ForcingRandom

open MeasureTheory ProbabilityTheory Set Flypitch bSet
open scoped ENNReal Flypitch

universe u

namespace Flypitch.Erdos501.RandomForcing

variable {ι : Type}




theorem exists_countable_support {A : Set (RandomAlgebra.Ω ι)} (hA : MeasurableSet A) :
    ∃ S : Set ι, S.Countable ∧ DependsOn (fun x => x ∈ A) S := by
  obtain ⟨S, t, hS, rfl⟩ := hA.eq_preimage_restrict_countable
  refine ⟨S, hS, fun x y hxy => ?_⟩
  simp only [mem_preimage]
  have : S.domRestrict x = S.domRestrict y := funext fun i => hxy i.1 i.2
  rw [this]



theorem exists_rep_countable_support (b : randomAlgebra ι) :
    ∃ (A : Set (RandomAlgebra.Ω ι)) (hA : MeasurableSet A) (S : Set ι),
      MeasureAlgebra.mk (RandomAlgebra.μ_random ι) A hA = b ∧ S.Countable ∧
      DependsOn (fun x => x ∈ A) S := by
  obtain ⟨A, hA, rfl⟩ := MeasureAlgebra.exists_rep b
  obtain ⟨S, hS, hdep⟩ := exists_countable_support hA
  exact ⟨A, hA, S, rfl, hS, hdep⟩



lemma measurableSet_bitF {Y : Type*} [MeasurableSpace Y] {F : Y → (ℕ → Bool)} (hF : Measurable F)
    (n : ℕ) : MeasurableSet {y | F y n = true} := by
  have h : Measurable (fun y : Y => F y n) := (measurable_pi_apply n).comp hF
  exact h (measurableSet_singleton true)







noncomputable abbrev mkReal (F : RandomAlgebra.Ω ι → (ℕ → Bool)) (hF : Measurable F) :
    bSet (randomAlgebra ι) :=
  ⟨ULift ℕ, fun n => of_nat n.down,
    fun n => MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | F x n.down = true}
      (measurableSet_bitF hF n.down)⟩

example (F : RandomAlgebra.Ω ι → (ℕ → Bool)) (hF : Measurable F) :
    mkReal F hF = @set_of_indicator (randomAlgebra ι) _ omega
      (fun n => MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | F x n.down = true}
        (measurableSet_bitF hF n.down)) := rfl

variable {F : RandomAlgebra.Ω ι → (ℕ → Bool)} (hF : Measurable F)

@[simp]  lemma mkReal_type : (mkReal F hF).type = ULift ℕ := rfl
@[simp]  lemma mkReal_func {n} : (mkReal F hF).func n = of_nat n.down := rfl
@[simp]  lemma mkReal_bval {n} : (mkReal F hF).bval n =
    MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | F x n.down = true}
      (measurableSet_bitF hF n.down) := rfl

lemma mkReal_congr {G : RandomAlgebra.Ω ι → (ℕ → Bool)} (hG : Measurable G) (h : F = G) :
    mkReal F hF = mkReal G hG := by subst h; rfl


lemma mkReal_definite {Γ : randomAlgebra ι} : Γ ≤ bSet.subset (mkReal F hF) omega := by
  rw [subset_unfold]
  apply le_iInf; intro i
  rw [← deduction]
  simp only [mkReal_bval, mkReal_func]
  exact le_trans inf_le_left (le_trans le_top omega_definite)


lemma mem_mkReal (n : ℕ) : (mem (of_nat n) (mkReal F hF)) =
    MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | F x n = true} (measurableSet_bitF hF n) := by
  rw [mem_unfold]
  apply le_antisymm
  · apply iSup_le; intro k
    by_cases hk : n = k.down
    · subst hk; simp only [mkReal_bval, mkReal_func]; exact inf_le_left
    · simp only [mkReal_bval, mkReal_func, of_nat_inj' hk, inf_bot_eq]; exact bot_le
  · apply le_iSup_of_le (ULift.up n)
    simp only [mkReal_bval, mkReal_func, bv_eq_refl, inf_top_eq, le_refl]


noncomputable def genericReal (α : ι) : bSet (randomAlgebra ι) :=
  mkReal (fun x => x α) (measurable_pi_apply α)


lemma genericReal_eq (α : ι) :
    genericReal α = @set_of_indicator (randomAlgebra ι) _ omega
      (fun n => RandomAlgebra.χ α n.down) := rfl



section extensionality

variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]

lemma mem_omega_eq (z : bSet 𝔹) : (mem z omega) = ⨆ n : ℕ, bv_eq z (of_nat n) := by
  rw [mem_unfold]
  simp only [omega_bval, omega_func, top_inf_eq]
  exact le_antisymm (iSup_le fun i => le_iSup_of_le i.down le_rfl)
    (iSup_le fun n => le_iSup_of_le (ULift.up n) le_rfl)



lemma mem_le_mem_of_subset_omega {x y : bSet 𝔹} (hx : ⊤ ≤ bSet.subset x omega)
    (h : ∀ n : ℕ, (mem (of_nat n) x) ≤ (mem (of_nat n) y)) (z : bSet 𝔹) : mem z x ≤ mem z y := by
  have h1 : mem z x ≤ mem z omega := by
    rw [subset_unfold'] at hx
    exact imp_top_iff_le.mp (top_le_iff.mp (le_trans hx (iInf_le _ z)))
  calc mem z x = mem z x ⊓ mem z omega := (inf_eq_left.mpr h1).symm
    _ = mem z x ⊓ ⨆ n : ℕ, bv_eq z (of_nat n) := by rw [mem_omega_eq]
    _ = ⨆ n : ℕ, mem z x ⊓ bv_eq z (of_nat n) := inf_iSup_eq'
    _ ≤ ⨆ n : ℕ, mem (of_nat n) x ⊓ bv_eq z (of_nat n) := by
        apply iSup_mono; intro n
        exact le_inf (le_trans (le_inf inf_le_right inf_le_left) subst_congr_mem_left) inf_le_right
    _ ≤ ⨆ n : ℕ, mem (of_nat n) y ⊓ bv_eq z (of_nat n) := iSup_mono fun n => inf_le_inf_right _ (h n)
    _ ≤ mem z y := by
        apply iSup_le; intro n
        rw [inf_comm, bv_eq_symm]
        exact subst_congr_mem_left



theorem eq_of_forall_of_nat_mem_eq {x y : bSet 𝔹} (hx : ⊤ ≤ bSet.subset x omega) (hy : ⊤ ≤ bSet.subset y omega)
    (h : ∀ n : ℕ, (mem (of_nat n) x) = (mem (of_nat n) y)) : ⊤ ≤ bv_eq x y := by
  refine le_trans ?_ (bSet_axiom_of_extensionality x y)
  apply le_iInf; intro z
  apply le_inf
  · exact top_le_iff.mpr (imp_top_iff_le.mpr (mem_le_mem_of_subset_omega hx (fun n => (h n).le) z))
  · exact top_le_iff.mpr (imp_top_iff_le.mpr (mem_le_mem_of_subset_omega hy (fun n => (h n).ge) z))

end extensionality






theorem exists_mkReal_bv_eq (xdot : bSet (randomAlgebra ι)) (hxdot : ⊤ ≤ bSet.subset xdot omega) :
    ∃ (F : RandomAlgebra.Ω ι → (ℕ → Bool)) (hF : Measurable F) (S : Set ι),
      S.Countable ∧ DependsOn F S ∧ ⊤ ≤ bv_eq xdot (mkReal F hF) := by
  classical
  choose A hA hAeq using fun n : ℕ => MeasureAlgebra.exists_rep (mem (of_nat n) xdot)
  choose S hS hdep using fun n : ℕ => exists_countable_support (hA n)
  let F : RandomAlgebra.Ω ι → ℕ → Bool := fun x n => if x ∈ A n then true else false
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun n => Measurable.ite (hA n) measurable_const measurable_const
  refine ⟨F, hF, ⋃ n, S n, countable_iUnion hS, ?_, ?_⟩
  · intro x y hxy
    funext n
    have := hdep n (fun i hi => hxy i (mem_iUnion_of_mem n hi))
    simp only [F, this]
  · apply eq_of_forall_of_nat_mem_eq hxdot (mkReal_definite hF)
    intro n
    rw [mem_mkReal, ← hAeq n]
    congr 1
    ext x
    simp [F]




theorem exists_mkReal_restrict_bv_eq (xdot : bSet (randomAlgebra ι)) (hx : ⊤ ≤ bSet.subset xdot omega) :
    ∃ (S : Set ι) (F : (S → (ℕ → Bool)) → (ℕ → Bool)) (hF : Measurable F),
      S.Countable ∧ ⊤ ≤ bv_eq xdot (mkReal (F ∘ S.domRestrict) (hF.comp S.measurable_restrict)) := by
  classical
  obtain ⟨F, hF, S, hS, hdep, heq⟩ := exists_mkReal_bv_eq xdot hx
  
  let ext : (S → (ℕ → Bool)) → RandomAlgebra.Ω ι :=
    fun t i => if h : i ∈ S then t ⟨i, h⟩ else fun _ => false
  have hext : Measurable ext := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i ∈ S
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  have hcomp : (F ∘ ext) ∘ S.domRestrict = F := by
    funext x
    show F (ext (S.domRestrict x)) = F x
    apply hdep
    intro i hi
    simp [ext, hi]
  refine ⟨S, F ∘ ext, hF.comp hext, hS, ?_⟩
  rw [mkReal_congr _ hF hcomp]
  exact heq



variable (T : Set ι) (α : ι)


theorem map_restrict :
    (RandomAlgebra.μ_random ι).map T.domRestrict =
      Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) := by
  unfold RandomAlgebra.μ_random
  exact Measure.infinitePi_map_restrict' _


theorem map_eval : (RandomAlgebra.μ_random ι).map (fun x => x α) = RandomAlgebra.cantorMeasure := by
  unfold RandomAlgebra.μ_random
  exact Measure.infinitePi_map_eval _ α


theorem iIndepFun_eval : iIndepFun (fun (i : ι) (x : RandomAlgebra.Ω ι) => x i) (RandomAlgebra.μ_random ι) := by
  unfold RandomAlgebra.μ_random
  exact iIndepFun_infinitePi (X := fun (_ : ι) => (id : (ℕ → Bool) → (ℕ → Bool)))
    (fun _ => measurable_id)



theorem comap_restrict_eq :
    MeasurableSpace.comap (T.domRestrict (π := fun _ => ℕ → Bool)) MeasurableSpace.pi =
      ⨆ i ∈ T, MeasurableSpace.comap (fun x : RandomAlgebra.Ω ι => x i) MeasurableSpace.pi := by
  unfold MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  rw [iSup_subtype]
  rfl



theorem indepFun_restrict_restrict {T P : Set ι} (hTP : Disjoint T P) :
    IndepFun (T.domRestrict (π := fun _ => ℕ → Bool)) (P.domRestrict (π := fun _ => ℕ → Bool))
      (RandomAlgebra.μ_random ι) := by
  have h := iIndepFun_eval (ι := ι)
  rw [iIndepFun_iff_iIndep] at h
  have h2 := indep_iSup_of_disjoint (h_indep := h)
    (h_le := fun i => (measurable_pi_apply i : Measurable fun x : RandomAlgebra.Ω ι => x i).comap_le)
    (S := T) (T := P) hTP
  rw [IndepFun_iff_Indep]
  convert h2 using 1
  · exact comap_restrict_eq T
  · exact comap_restrict_eq P


theorem indepFun_restrict_eval (hα : α ∉ T) :
    IndepFun (T.domRestrict (π := fun _ => ℕ → Bool)) (fun x : RandomAlgebra.Ω ι => x α)
      (RandomAlgebra.μ_random ι) := by
  have h := iIndepFun_eval (ι := ι)
  rw [iIndepFun_iff_iIndep] at h
  have h2 := indep_iSup_of_disjoint (h_indep := h)
    (h_le := fun i => (measurable_pi_apply i : Measurable fun x : RandomAlgebra.Ω ι => x i).comap_le)
    (S := T) (T := {α}) (disjoint_singleton_right.mpr hα)
  rw [IndepFun_iff_Indep]
  convert h2 using 1
  · exact comap_restrict_eq T
  · rw [iSup_singleton]


theorem map_restrict_prod_restrict {T P : Set ι} (hTP : Disjoint T P) :
    (RandomAlgebra.μ_random ι).map (fun x => (T.domRestrict x, P.domRestrict x)) =
      (Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)).prod
        (Measure.infinitePi (fun _ : P => RandomAlgebra.cantorMeasure)) := by
  rw [← map_restrict T, ← map_restrict P]
  exact (indepFun_iff_map_prod_eq_prod_map_map (T.measurable_restrict).aemeasurable
    (P.measurable_restrict).aemeasurable).mp (indepFun_restrict_restrict hTP)




theorem μ_random_restrict_prod_restrict {T P : Set ι} (hTP : Disjoint T P)
    {B : Set ((T → (ℕ → Bool)) × (P → (ℕ → Bool)))} (hB : MeasurableSet B) :
    RandomAlgebra.μ_random ι {x | (T.domRestrict x, P.domRestrict x) ∈ B} =
      (Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)).prod
        (Measure.infinitePi (fun _ : P => RandomAlgebra.cantorMeasure)) B := by
  have hm : Measurable (fun x : RandomAlgebra.Ω ι => (T.domRestrict x, P.domRestrict x)) :=
    (T.measurable_restrict).prodMk (P.measurable_restrict)
  rw [show {x : RandomAlgebra.Ω ι | (T.domRestrict x, P.domRestrict x) ∈ B} =
      (fun x : RandomAlgebra.Ω ι => (T.domRestrict x, P.domRestrict x)) ⁻¹' B from rfl,
    ← Measure.map_apply hm hB, map_restrict_prod_restrict hTP]



theorem map_comp_injective {π : ℕ → ι} (hπ : Function.Injective π) :
    (RandomAlgebra.μ_random ι).map (fun x n => x (π n)) =
      Measure.infinitePi (fun _ : ℕ => RandomAlgebra.cantorMeasure) := by
  have h : iIndepFun (fun n (x : RandomAlgebra.Ω ι) => x (π n)) (RandomAlgebra.μ_random ι) :=
    (iIndepFun_eval (ι := ι)).precomp hπ
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => measurable_pi_apply (π n))] at h
  refine h.trans ?_
  congr 1
  funext n
  exact map_eval (π n)



theorem indepFun_restrict_comp {T : Set ι} {π : ℕ → ι} (hπT : ∀ n, π n ∉ T) :
    IndepFun (T.domRestrict (π := fun _ => ℕ → Bool)) (fun x : RandomAlgebra.Ω ι => fun n => x (π n))
      (RandomAlgebra.μ_random ι) := by
  have h := indepFun_restrict_restrict (T := T) (P := Set.range π)
    (Set.disjoint_left.mpr fun t ht ⟨n, hn⟩ => hπT n (by rw [hn]; exact ht))
  have h' := h.comp measurable_id
    (Measurable.of_eval (f := fun y : (Set.range π → (ℕ → Bool)) => fun n => y ⟨π n, ⟨n, rfl⟩⟩)
      fun n => measurable_pi_apply _)
  exact h'



theorem map_restrict_prod_comp {T : Set ι} {π : ℕ → ι} (hπ : Function.Injective π)
    (hπT : ∀ n, π n ∉ T) :
    (RandomAlgebra.μ_random ι).map (fun x => (T.domRestrict x, fun n => x (π n))) =
      (Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)).prod
        (Measure.infinitePi (fun _ : ℕ => RandomAlgebra.cantorMeasure)) := by
  rw [← map_restrict T, ← map_comp_injective hπ]
  exact (indepFun_iff_map_prod_eq_prod_map_map (T.measurable_restrict).aemeasurable
    (Measurable.of_eval fun n => measurable_pi_apply (π n)).aemeasurable).mp
    (indepFun_restrict_comp hπT)


theorem map_restrict_prod_eval (hα : α ∉ T) :
    (RandomAlgebra.μ_random ι).map (fun x => (T.domRestrict x, x α)) =
      (Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)).prod
        RandomAlgebra.cantorMeasure := by
  rw [← map_restrict T, ← map_eval α]
  exact (indepFun_iff_map_prod_eq_prod_map_map (T.measurable_restrict).aemeasurable
    (measurable_pi_apply α).aemeasurable).mp (indepFun_restrict_eval T α hα)


theorem μ_random_restrict_prod_eval (hα : α ∉ T)
    {B : Set ((T → (ℕ → Bool)) × (ℕ → Bool))} (hB : MeasurableSet B) :
    RandomAlgebra.μ_random ι {x | (T.domRestrict x, x α) ∈ B} =
      (Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)).prod
        RandomAlgebra.cantorMeasure B := by
  have hm : Measurable (fun x : RandomAlgebra.Ω ι => (T.domRestrict x, x α)) :=
    (T.measurable_restrict).prodMk (measurable_pi_apply α)
  rw [show {x : RandomAlgebra.Ω ι | (T.domRestrict x, x α) ∈ B} =
      (fun x : RandomAlgebra.Ω ι => (T.domRestrict x, x α)) ⁻¹' B from rfl,
    ← Measure.map_apply hm hB, map_restrict_prod_eval T α hα]



section general

variable {W : Type} [MeasurableSpace W] {ν : Measure W} [SFinite ν] {Z : RandomAlgebra.Ω ι → W}



theorem measure_restrict_prod_of_map (hZ : Measurable Z)
    (hmap : (RandomAlgebra.μ_random ι).map (fun x => (T.domRestrict x, Z x)) =
      (Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)).prod ν)
    {B : Set ((T → (ℕ → Bool)) × W)} (hB : MeasurableSet B) :
    RandomAlgebra.μ_random ι {x | (T.domRestrict x, Z x) ∈ B} =
      ∫⁻ t, ν (Prod.mk t ⁻¹' B)
        ∂(Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)) := by
  have hm : Measurable (fun x : RandomAlgebra.Ω ι => (T.domRestrict x, Z x)) :=
    (T.measurable_restrict).prodMk hZ
  rw [show {x : RandomAlgebra.Ω ι | (T.domRestrict x, Z x) ∈ B} =
      (fun x : RandomAlgebra.Ω ι => (T.domRestrict x, Z x)) ⁻¹' B from rfl,
    ← Measure.map_apply hm hB, hmap, Measure.prod_apply hB]




theorem measure_pos_of_fiber_pos_of_map (hZ : Measurable Z)
    (hmap : (RandomAlgebra.μ_random ι).map (fun x => (T.domRestrict x, Z x)) =
      (Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)).prod ν)
    {Q : Set (T → (ℕ → Bool))} (hQ : MeasurableSet Q)
    {B : Set ((T → (ℕ → Bool)) × W)} (hB : MeasurableSet B)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hQpos : 0 < Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) Q)
    (hfib : ∀ᵐ t ∂(Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)),
      t ∈ Q → ε ≤ ν (Prod.mk t ⁻¹' B)) :
    0 < RandomAlgebra.μ_random ι {x | T.domRestrict x ∈ Q ∧ (T.domRestrict x, Z x) ∈ B} := by
  set μT := Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) with hμT
  have hset : {x : RandomAlgebra.Ω ι | T.domRestrict x ∈ Q ∧ (T.domRestrict x, Z x) ∈ B} =
      {x : RandomAlgebra.Ω ι | (T.domRestrict x, Z x) ∈ (Q ×ˢ univ) ∩ B} := by
    ext x; simp
  rw [hset, measure_restrict_prod_of_map T hZ hmap ((hQ.prod MeasurableSet.univ).inter hB)]
  
  have hfibre : ∀ t, ν (Prod.mk t ⁻¹' ((Q ×ˢ univ) ∩ B)) =
      Q.indicator (fun t => ν (Prod.mk t ⁻¹' B)) t := by
    intro t
    by_cases ht : t ∈ Q
    · rw [indicator_of_mem ht]
      congr 1
      ext z; simp [ht]
    · rw [indicator_of_notMem ht]
      have : Prod.mk t ⁻¹' ((Q ×ˢ univ) ∩ B) = ∅ := by
        ext z; simp [ht]
      rw [this, measure_empty]
  simp_rw [hfibre]
  calc (0 : ℝ≥0∞) < ε * μT Q := ENNReal.mul_pos hε.ne' hQpos.ne'
    _ = ∫⁻ t, Q.indicator (fun _ => ε) t ∂μT := by rw [lintegral_indicator_const hQ, mul_comm]
    _ ≤ ∫⁻ t, Q.indicator (fun t => ν (Prod.mk t ⁻¹' B)) t ∂μT := by
        apply lintegral_mono_ae
        refine hfib.mono fun t ht => ?_
        by_cases htQ : t ∈ Q
        · simp only [indicator_of_mem htQ]; exact ht htQ
        · simp only [indicator_of_notMem htQ, le_refl]

end general



theorem measure_restrict_prod_eval (hα : α ∉ T)
    {B : Set ((T → (ℕ → Bool)) × (ℕ → Bool))} (hB : MeasurableSet B) :
    RandomAlgebra.μ_random ι {x | (T.domRestrict x, x α) ∈ B} =
      ∫⁻ t, RandomAlgebra.cantorMeasure (Prod.mk t ⁻¹' B)
        ∂(Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)) :=
  measure_restrict_prod_of_map T (measurable_pi_apply α) (map_restrict_prod_eval T α hα) hB


theorem measure_restrict_prod_comp {π : ℕ → ι} (hπ : Function.Injective π) (hπT : ∀ n, π n ∉ T)
    {B : Set ((T → (ℕ → Bool)) × (ℕ → (ℕ → Bool)))} (hB : MeasurableSet B) :
    RandomAlgebra.μ_random ι {x | (T.domRestrict x, fun n => x (π n)) ∈ B} =
      ∫⁻ t, Measure.infinitePi (fun _ : ℕ => RandomAlgebra.cantorMeasure) (Prod.mk t ⁻¹' B)
        ∂(Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)) :=
  measure_restrict_prod_of_map T (Measurable.of_eval fun n => measurable_pi_apply (π n))
    (map_restrict_prod_comp hπ hπT) hB







theorem measure_pos_of_fiber_pos_ae (hα : α ∉ T)
    {Q : Set (T → (ℕ → Bool))} (hQ : MeasurableSet Q)
    {B : Set ((T → (ℕ → Bool)) × (ℕ → Bool))} (hB : MeasurableSet B)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hQpos : 0 < Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) Q)
    (hfib : ∀ᵐ t ∂(Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)),
      t ∈ Q → ε ≤ RandomAlgebra.cantorMeasure (Prod.mk t ⁻¹' B)) :
    0 < RandomAlgebra.μ_random ι {x | T.domRestrict x ∈ Q ∧ (T.domRestrict x, x α) ∈ B} :=
  measure_pos_of_fiber_pos_of_map T (measurable_pi_apply α) (map_restrict_prod_eval T α hα)
    hQ hB hε hQpos hfib


theorem measure_pos_of_fiber_pos (hα : α ∉ T)
    {Q : Set (T → (ℕ → Bool))} (hQ : MeasurableSet Q)
    {B : Set ((T → (ℕ → Bool)) × (ℕ → Bool))} (hB : MeasurableSet B)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hQpos : 0 < Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) Q)
    (hfib : ∀ t ∈ Q, ε ≤ RandomAlgebra.cantorMeasure (Prod.mk t ⁻¹' B)) :
    0 < RandomAlgebra.μ_random ι {x | T.domRestrict x ∈ Q ∧ (T.domRestrict x, x α) ∈ B} :=
  measure_pos_of_fiber_pos_ae T α hα hQ hB hε hQpos (Filter.Eventually.of_forall hfib)







theorem bot_lt_inf_mk_of_fiber_pos (hα : α ∉ T)
    {Q : Set (T → (ℕ → Bool))} (hQ : MeasurableSet Q)
    {B : Set ((T → (ℕ → Bool)) × (ℕ → Bool))} (hB : MeasurableSet B)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hQpos : 0 < Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) Q)
    (hfib : ∀ᵐ t ∂(Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)),
      t ∈ Q → ε ≤ RandomAlgebra.cantorMeasure (Prod.mk t ⁻¹' B)) :
    ⊥ < MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | T.domRestrict x ∈ Q} (T.measurable_restrict hQ) ⊓
      MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | (T.domRestrict x, x α) ∈ B}
        ((T.measurable_restrict.prodMk (measurable_pi_apply α)) hB) := by
  rw [MeasureAlgebra.mk_inf, MeasureAlgebra.bot_lt_iff_meas_pos, MeasureAlgebra.meas_mk]
  exact measure_pos_of_fiber_pos_ae T α hα hQ hB hε hQpos hfib



theorem bot_lt_inf_mk_of_fiber_pos_comp {π : ℕ → ι} (hπ : Function.Injective π)
    (hπT : ∀ n, π n ∉ T)
    {Q : Set (T → (ℕ → Bool))} (hQ : MeasurableSet Q)
    {B : Set ((T → (ℕ → Bool)) × (ℕ → (ℕ → Bool)))} (hB : MeasurableSet B)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hQpos : 0 < Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) Q)
    (hfib : ∀ᵐ t ∂(Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)),
      t ∈ Q → ε ≤ Measure.infinitePi (fun _ : ℕ => RandomAlgebra.cantorMeasure) (Prod.mk t ⁻¹' B)) :
    ⊥ < MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | T.domRestrict x ∈ Q} (T.measurable_restrict hQ) ⊓
      MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | (T.domRestrict x, fun n => x (π n)) ∈ B}
        ((T.measurable_restrict.prodMk (Measurable.of_eval fun n => measurable_pi_apply (π n))) hB) := by
  rw [MeasureAlgebra.mk_inf, MeasureAlgebra.bot_lt_iff_meas_pos, MeasureAlgebra.meas_mk]
  exact measure_pos_of_fiber_pos_of_map T (Measurable.of_eval fun n => measurable_pi_apply (π n))
    (map_restrict_prod_comp hπ hπT) hQ hB hε hQpos hfib



theorem exists_not_mem_of_countable (hι : ¬ Countable ι) {S : Set ι} (hS : S.Countable) :
    ∃ α : ι, α ∉ S := by
  by_contra h
  apply hι
  have hS' : S = univ := eq_univ_iff_forall.mpr fun α => by_contra fun hα => h ⟨α, hα⟩
  exact countable_univ_iff.mp (hS' ▸ hS)


theorem exists_mem_not_mem_of_countable {J : Set ι} (hJ : ¬ J.Countable) {T : Set ι}
    (hT : T.Countable) : ∃ α ∈ J, α ∉ T := by
  by_contra h
  apply hJ
  exact hT.mono fun α hα => by_contra fun hαT => h ⟨α, hα, hαT⟩







theorem exists_fresh_of_fiber_pos {J : Set ι} (hJ : ¬ J.Countable) {T : Set ι} (hT : T.Countable)
    {Q : Set (T → (ℕ → Bool))} (hQ : MeasurableSet Q)
    {B : Set ((T → (ℕ → Bool)) × (ℕ → Bool))} (hB : MeasurableSet B)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hQpos : 0 < Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) Q)
    (hfib : ∀ᵐ t ∂(Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)),
      t ∈ Q → ε ≤ RandomAlgebra.cantorMeasure (Prod.mk t ⁻¹' B)) :
    ∃ α ∈ J, α ∉ T ∧
      ⊥ < MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | T.domRestrict x ∈ Q}
          (T.measurable_restrict hQ) ⊓
        MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | (T.domRestrict x, x α) ∈ B}
          ((T.measurable_restrict.prodMk (measurable_pi_apply α)) hB) := by
  obtain ⟨α, hαJ, hαT⟩ := exists_mem_not_mem_of_countable hJ hT
  exact ⟨α, hαJ, hαT, bot_lt_inf_mk_of_fiber_pos T α hαT hQ hB hε hQpos hfib⟩









theorem exists_fresh_petal_of_fiber_pos {A : Type} {J : Set A} (hJ : ¬ J.Countable)
    {π : A → ℕ → ι} (hπ : ∀ a, Function.Injective (π a))
    (hdisj : ∀ a b, a ≠ b → Disjoint (Set.range (π a)) (Set.range (π b)))
    {T : Set ι} (hT : T.Countable)
    {Q : Set (T → (ℕ → Bool))} (hQ : MeasurableSet Q)
    {B : Set ((T → (ℕ → Bool)) × (ℕ → (ℕ → Bool)))} (hB : MeasurableSet B)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hQpos : 0 < Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure) Q)
    (hfib : ∀ᵐ t ∂(Measure.infinitePi (fun _ : T => RandomAlgebra.cantorMeasure)),
      t ∈ Q → ε ≤ Measure.infinitePi (fun _ : ℕ => RandomAlgebra.cantorMeasure) (Prod.mk t ⁻¹' B)) :
    ∃ a ∈ J, (∀ n, π a n ∉ T) ∧
      ⊥ < MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | T.domRestrict x ∈ Q}
          (T.measurable_restrict hQ) ⊓
        MeasureAlgebra.mk (RandomAlgebra.μ_random ι) {x | (T.domRestrict x, fun n => x (π a n)) ∈ B}
          ((T.measurable_restrict.prodMk (Measurable.of_eval fun n => measurable_pi_apply (π a n)))
            hB) := by
  
  have hbad : {a | ∃ n, π a n ∈ T}.Countable := by
    have hsub : {a | ∃ n, π a n ∈ T} ⊆ ⋃ t ∈ T, {a | t ∈ Set.range (π a)} := by
      rintro a ⟨n, hn⟩
      exact Set.mem_biUnion hn ⟨n, rfl⟩
    refine (hT.biUnion fun t _ => ?_).mono hsub
    apply Set.Subsingleton.countable
    intro a ha b hb
    by_contra hab
    exact Set.disjoint_left.mp (hdisj a b hab) ha hb
  obtain ⟨a, haJ, ha⟩ := exists_mem_not_mem_of_countable hJ hbad
  have hπT : ∀ n, π a n ∉ T := fun n hn => ha ⟨n, hn⟩
  exact ⟨a, haJ, hπT, bot_lt_inf_mk_of_fiber_pos_comp T (hπ a) hπT hQ hB hε hQpos hfib⟩

end Flypitch.Erdos501.RandomForcing
