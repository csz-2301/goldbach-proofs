import Conjectures.Erdos.P1144.Part01
import Conjectures.Erdos.P1144.Part02
import Mathlib.Probability.UniformOn
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Probability.Independence.Integration
import Conjectures.Erdos.P1144.Part03
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/BonamiModel.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520


def maskSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => A i = true


def maskSupportEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → Bool) ≃ Finset ι where
  toFun := maskSupport
  invFun A i := decide (i ∈ A)
  left_inv A := by
    funext i
    simp only [maskSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    cases A i <;> simp
  right_inv A := by
    ext i
    simp [maskSupport]


lemma maskDegree_eq_sum_indicator :
    ∀ {n : ℕ} (A : Fin n → Bool),
      maskDegree A = ∑ i, if A i then 1 else 0
  | 0, A => by simp [maskDegree]
  | n + 1, A => by
      rw [maskDegree, Fin.sum_univ_succ]
      rw [maskDegree_eq_sum_indicator (Fin.tail A)]
      rfl


lemma maskChar_eq_prod_indicator :
    ∀ {n : ℕ} (A omega : Fin n → Bool),
      maskChar A omega =
        ∏ i, if A i then cubeSign (omega i) else 1
  | 0, A, omega => by simp [maskChar]
  | n + 1, A, omega => by
      rw [maskChar, Fin.prod_univ_succ]
      rw [maskChar_eq_prod_indicator (Fin.tail A) (Fin.tail omega)]
      rfl

lemma maskDegree_eq_card_support {n : ℕ} (A : Fin n → Bool) :
    maskDegree A = (maskSupport A).card := by
  rw [maskDegree_eq_sum_indicator, maskSupport, Finset.card_filter]

lemma maskChar_eq_prod_support {n : ℕ} (A omega : Fin n → Bool) :
    maskChar A omega = ∏ i ∈ maskSupport A, cubeSign (omega i) := by
  rw [maskChar_eq_prod_indicator]
  simp [maskSupport, Finset.prod_filter]


noncomputable def finsetWalshEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Finset ι → ℝ) (omega : ι → Bool) : ℝ :=
  ∑ A, c A * ∏ i ∈ A, cubeSign (omega i)


noncomputable def finsetWalshEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (c : Finset ι → ℝ) : ℝ :=
  ∑ A, ((2 * r - 1 : ℕ) : ℝ) ^ A.card * c A ^ 2


theorem finset_bonami_fin (r : ℕ) (hr : 1 ≤ r) {n : ℕ}
    (c : Finset (Fin n) → ℝ) :
    evenNormSq r (finsetWalshEval c) ≤ finsetWalshEnergy r c := by
  let e := maskSupportEquiv (Fin n)
  let c' : (Fin n → Bool) → ℝ := fun A => c (e A)
  have heval : maskEval c' = finsetWalshEval c := by
    funext omega
    unfold maskEval finsetWalshEval c'
    simp_rw [maskChar_eq_prod_support]
    exact e.sum_comp (fun A => c A * ∏ i ∈ A, cubeSign (omega i))
  have henergy : maskEnergy r c' = finsetWalshEnergy r c := by
    unfold maskEnergy finsetWalshEnergy c'
    simp_rw [maskDegree_eq_card_support]
    exact e.sum_comp
      (fun A => ((2 * r - 1 : ℕ) : ℝ) ^ A.card * c A ^ 2)
  rw [← heval, ← henergy]
  exact mask_bonami r hr c'

lemma fintypeAverage_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (g : κ → ℝ) :
    fintypeAverage (g ∘ e) = fintypeAverage g := by
  unfold fintypeAverage
  change (∑ i, g (e i)) / (Fintype.card ι : ℝ) =
    (∑ i, g i) / (Fintype.card κ : ℝ)
  rw [e.sum_comp]
  rw [Fintype.card_congr e]

lemma evenNormSq_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ℕ) (e : ι ≃ κ) (g : κ → ℝ) :
    evenNormSq r (g ∘ e) = evenNormSq r g := by
  unfold evenNormSq
  congr 1
  exact fintypeAverage_comp_equiv e (fun x => |g x| ^ (2 * r))


theorem finset_bonami {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (hr : 1 ≤ r) (c : Finset ι → ℝ) :
    evenNormSq r (finsetWalshEval c) ≤ finsetWalshEnergy r c := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let pointE : (ι → Bool) ≃ (Fin (Fintype.card ι) → Bool) :=
    Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => Bool) e
  let subsetE : Finset ι ≃ Finset (Fin (Fintype.card ι)) := e.finsetCongr
  let c' : Finset (Fin (Fintype.card ι)) → ℝ := fun A => c (subsetE.symm A)
  have heval (omega : ι → Bool) :
      finsetWalshEval c' (pointE omega) = finsetWalshEval c omega := by
    unfold finsetWalshEval
    symm
    apply Fintype.sum_equiv subsetE
    intro A
    change c A * ∏ i ∈ A, cubeSign (omega i) =
      c (subsetE.symm (subsetE A)) *
        ∏ i ∈ subsetE A, cubeSign (pointE omega i)
    rw [subsetE.symm_apply_apply]
    rw [show subsetE A = Finset.map e.toEmbedding A by rfl, Finset.prod_map]
    apply congrArg (c A * ·)
    apply Finset.prod_congr rfl
    intro i _hi
    have hp : pointE omega (e i) = omega i := by
      change (Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => Bool) e)
          omega (e i) = omega i
      exact Equiv.piCongrLeft_apply_apply _ _ _ _
    change cubeSign (omega i) = cubeSign (pointE omega (e i))
    rw [hp]
  have henergy : finsetWalshEnergy r c' = finsetWalshEnergy r c := by
    unfold finsetWalshEnergy
    symm
    apply Fintype.sum_equiv subsetE
    intro A
    change ((2 * r - 1 : ℕ) : ℝ) ^ A.card * c A ^ 2 =
      ((2 * r - 1 : ℕ) : ℝ) ^ (subsetE A).card *
        c (subsetE.symm (subsetE A)) ^ 2
    rw [subsetE.symm_apply_apply]
    rw [show subsetE A = Finset.map e.toEmbedding A by rfl, Finset.card_map]
  have hnorm :
      evenNormSq r (finsetWalshEval c) =
        evenNormSq r (finsetWalshEval c') := by
    calc
      evenNormSq r (finsetWalshEval c) =
          evenNormSq r (finsetWalshEval c' ∘ pointE) := by
            congr 1
            funext omega
            exact (heval omega).symm
      _ = evenNormSq r (finsetWalshEval c') :=
        evenNormSq_comp_equiv r pointE (finsetWalshEval c')
  rw [hnorm, ← henergy]
  exact finset_bonami_fin r hr c'


lemma sum_finset_subtype_eq_sum_powerset {α M : Type*} [AddCommMonoid M]
    (P : Finset α) (F : Finset α → M) :
    (∑ A : Finset P, F (A.map (Function.Embedding.subtype _))) =
      ∑ A ∈ P.powerset, F A := by
  classical
  let e := Equiv.finsetSubtypeComm (fun x : α => x ∈ P)
  letI : Fintype {A : Finset α // ∀ x ∈ A, x ∈ P} := Fintype.ofEquiv (Finset P) e
  calc
    (∑ A : Finset P, F (A.map (Function.Embedding.subtype _))) =
        ∑ A : {A : Finset α // ∀ x ∈ A, x ∈ P}, F A := by
          exact e.sum_comp (fun A => F A)
    _ = ∑ A ∈ P.powerset, F A := by
      symm
      exact Finset.sum_subtype P.powerset (fun A => by
        exact Finset.mem_powerset) F




def finsetFiberCharacter {α : Type*} [DecidableEq α] (P : Finset α)
    (eta : P → Bool) (A : Finset α) : ℝ :=
  ∏ i ∈ A, if hi : i ∈ P then cubeSign (eta ⟨i, hi⟩) else 1

lemma finsetFiberCharacter_map_subtype {α : Type*} [DecidableEq α]
    (P : Finset α) (eta : P → Bool) (A : Finset P) :
    finsetFiberCharacter P eta (A.map (Function.Embedding.subtype _)) =
      ∏ i ∈ A, cubeSign (eta i) := by
  unfold finsetFiberCharacter
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _hi
  simp [i.property]



noncomputable def powersetWalshEval {α : Type*} [DecidableEq α]
    (P : Finset α) (c : Finset α → ℝ) (eta : P → Bool) : ℝ :=
  ∑ A ∈ P.powerset, c A * finsetFiberCharacter P eta A



noncomputable def powersetWalshEnergy {α : Type*} [DecidableEq α]
    (r : ℕ) (P : Finset α) (c : Finset α → ℝ) : ℝ :=
  ∑ A ∈ P.powerset, ((2 * r - 1 : ℕ) : ℝ) ^ A.card * c A ^ 2


theorem powerset_bonami {α : Type*} [DecidableEq α]
    (r : ℕ) (hr : 1 ≤ r) (P : Finset α) (c : Finset α → ℝ) :
    evenNormSq r (powersetWalshEval P c) ≤
      powersetWalshEnergy r P c := by
  let c' : Finset P → ℝ := fun A =>
    c (A.map (Function.Embedding.subtype _))
  have heval : finsetWalshEval c' = powersetWalshEval P c := by
    funext eta
    unfold finsetWalshEval powersetWalshEval c'
    calc
      (∑ A : Finset P,
          c (A.map (Function.Embedding.subtype _)) *
            ∏ i ∈ A, cubeSign (eta i)) =
          ∑ A : Finset P,
            c (A.map (Function.Embedding.subtype _)) *
              finsetFiberCharacter P eta
                (A.map (Function.Embedding.subtype _)) := by
          apply Finset.sum_congr rfl
          intro A _hA
          rw [finsetFiberCharacter_map_subtype]
      _ = ∑ A ∈ P.powerset,
          c A * finsetFiberCharacter P eta A :=
        sum_finset_subtype_eq_sum_powerset P
          (fun A => c A * finsetFiberCharacter P eta A)
  have henergy : finsetWalshEnergy r c' = powersetWalshEnergy r P c := by
    unfold finsetWalshEnergy powersetWalshEnergy c'
    calc
      (∑ A : Finset P,
          ((2 * r - 1 : ℕ) : ℝ) ^ A.card *
            c (A.map (Function.Embedding.subtype _)) ^ 2) =
          ∑ A : Finset P,
            ((2 * r - 1 : ℕ) : ℝ) ^
                (A.map (Function.Embedding.subtype _)).card *
              c (A.map (Function.Embedding.subtype _)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro A _hA
          rw [Finset.card_map]
      _ = ∑ A ∈ P.powerset,
          ((2 * r - 1 : ℕ) : ℝ) ^ A.card * c A ^ 2 :=
        sum_finset_subtype_eq_sum_powerset P
          (fun A => ((2 * r - 1 : ℕ) : ℝ) ^ A.card * c A ^ 2)
  rw [← heval, ← henergy]
  exact finset_bonami r hr c'



noncomputable def freshFiberExpansion
    (old : Omega) (z a b : ℕ) (eta : freshPrimes a b → Bool) : ℝ :=
  powersetWalshEval (freshPrimes a b) (freshCoefficient old z a) eta


theorem freshFiberExpansion_bonami (r : ℕ) (hr : 1 ≤ r)
    (old : Omega) (z a b : ℕ) :
    evenNormSq r (freshFiberExpansion old z a b) ≤
      ∑ A ∈ (freshPrimes a b).powerset,
        ((2 * r - 1 : ℕ) : ℝ) ^ A.card *
          freshCoefficient old z a A ^ 2 := by
  exact powerset_bonami r hr (freshPrimes a b) (freshCoefficient old z a)



theorem integral_coin_eq_fintypeAverage {α : Type*} [DecidableEq α]
    {P : Finset α} (g : (P → Bool) → ℝ) :
    ∫ eta, g eta ∂Measure.pi (fun _ : P => coin) = fintypeAverage g := by
  rw [MeasureTheory.integral_fintype]
  · have hmass (eta : P → Bool) :
        (Measure.pi (fun _ : P => coin)).real {eta} =
          1 / (Fintype.card (P → Bool) : ℝ) := by
      rw [Measure.real, Measure.pi_singleton]
      have hcoin (i : P) : coin {eta i} = (1 / 2 : ℝ≥0∞) := by
        cases eta i <;> simp [coin]
      simp_rw [hcoin]
      rw [Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
      simp only [Fintype.card_fun, Fintype.card_bool]
      norm_num
      rw [one_div_pow]
      simp [one_div]
    unfold fintypeAverage
    simp_rw [hmass, smul_eq_mul]
    simp_rw [show ∀ eta : P → Bool,
      1 / (Fintype.card (P → Bool) : ℝ) * g eta =
        g eta / (Fintype.card (P → Bool) : ℝ) by intro eta; ring]
    rw [Finset.sum_div]
  · exact Integrable.of_finite



theorem freshFiberExpansion_bonami_integral (r : ℕ) (hr : 1 ≤ r)
    (old : Omega) (z a b : ℕ) :
    (∫ eta, |freshFiberExpansion old z a b eta| ^ (2 * r)
        ∂Measure.pi (fun _ : freshPrimes a b => coin)) ^
          (1 / (r : ℝ)) ≤
      ∑ A ∈ (freshPrimes a b).powerset,
        ((2 * r - 1 : ℕ) : ℝ) ^ A.card *
          freshCoefficient old z a A ^ 2 := by
  rw [integral_coin_eq_fintypeAverage]
  exact freshFiberExpansion_bonami r hr old z a b



noncomputable def frozenFreshWalshExpansion
    (old : Omega) (z a b : ℕ) (omega : Omega) : ℝ :=
  ∑ A ∈ (freshPrimes a b).powerset,
    freshCharacter omega A * freshCoefficient old z a A

@[simp] lemma cubeSign_apply_eq_ε (omega : Omega) (p : ℕ) :
    cubeSign (omega p) = ε omega p := by
  rfl

lemma finsetFiberCharacter_restrict {P S : Finset ℕ} (hS : S ⊆ P)
    (omega : Omega) :
    finsetFiberCharacter P (P.restrict omega) S =
      freshCharacter omega S := by
  unfold finsetFiberCharacter freshCharacter
  apply Finset.prod_congr rfl
  intro p hp
  rw [dif_pos (hS hp)]
  rfl



theorem freshFiberExpansion_restrict (old omega : Omega) (z a b : ℕ) :
    freshFiberExpansion old z a b ((freshPrimes a b).restrict omega) =
      frozenFreshWalshExpansion old z a b omega := by
  unfold freshFiberExpansion powersetWalshEval frozenFreshWalshExpansion
  apply Finset.sum_congr rfl
  intro A hA
  rw [finsetFiberCharacter_restrict (Finset.mem_powerset.mp hA)]
  ring

@[simp] theorem frozenFreshWalshExpansion_self (omega : Omega)
    (z a b : ℕ) :
    frozenFreshWalshExpansion omega z a b omega =
      freshWalshExpansion omega z a b := by
  rfl




theorem frozenFreshWalshExpansion_bonami_integral
    (r : ℕ) (hr : 1 ≤ r) (old : Omega) (z a b : ℕ) :
    (∫ omega, |frozenFreshWalshExpansion old z a b omega| ^ (2 * r) ∂μ) ^
        (1 / (r : ℝ)) ≤
      ∑ A ∈ (freshPrimes a b).powerset,
        ((2 * r - 1 : ℕ) : ℝ) ^ A.card *
          freshCoefficient old z a A ^ 2 := by
  let P := freshPrimes a b
  let g : (P → Bool) → ℝ := fun eta =>
    |freshFiberExpansion old z a b eta| ^ (2 * r)
  have hg : AEStronglyMeasurable g (Measure.pi (fun _ : P => coin)) :=
    (measurable_of_finite g).aestronglyMeasurable
  have hrestrict :
      (∫ omega, g (P.restrict omega) ∂μ) =
        ∫ eta, g eta ∂Measure.pi (fun _ : P => coin) := by
    simpa only [μ] using
      (integral_restrict_infinitePi (μ := fun _ : ℕ => coin) hg)
  have heq :
      (∫ omega, |frozenFreshWalshExpansion old z a b omega| ^ (2 * r) ∂μ) =
        ∫ omega, g (P.restrict omega) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all μ fun omega => by
      unfold g P
      change |frozenFreshWalshExpansion old z a b omega| ^ (2 * r) =
        |freshFiberExpansion old z a b
          ((freshPrimes a b).restrict omega)| ^ (2 * r)
      rw [freshFiberExpansion_restrict]
  rw [heq, hrestrict]
  exact freshFiberExpansion_bonami_integral r hr old z a b

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/FreshDoob.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520











abbrev FreshIndex (a b : ℕ) := {p : ℕ // p ∈ freshPrimes a b}


abbrev FreshCube (a b : ℕ) := FreshIndex a b → Bool


noncomputable def freshCubeLaw (a b : ℕ) : Measure (FreshCube a b) :=
  Measure.pi fun _ : FreshIndex a b ↦ coin

instance freshCubeLaw_isProbabilityMeasure (a b : ℕ) :
    IsProbabilityMeasure (freshCubeLaw a b) := by
  unfold freshCubeLaw
  infer_instance



def spliceFresh {a b : ℕ} (old : Omega) (v : FreshCube a b) : Omega :=
  fun p ↦ if hp : p ∈ freshPrimes a b then v ⟨p, hp⟩ else old p

@[simp] theorem spliceFresh_of_mem {a b p : ℕ} (old : Omega)
    (v : FreshCube a b) (hp : p ∈ freshPrimes a b) :
    spliceFresh old v p = v ⟨p, hp⟩ := by
  simp [spliceFresh, hp]

@[simp] theorem spliceFresh_of_not_mem {a b p : ℕ} (old : Omega)
    (v : FreshCube a b) (hp : p ∉ freshPrimes a b) :
    spliceFresh old v p = old p := by
  simp [spliceFresh, hp]



def freshReveal (a b k : ℕ) (v : FreshCube a b) : Bool :=
  if hk : k ∈ freshPrimes a b then v ⟨k, hk⟩ else false

theorem stronglyMeasurable_freshReveal (a b k : ℕ) :
    StronglyMeasurable (freshReveal a b k) := by
  exact (measurable_of_finite _).stronglyMeasurable



theorem iIndepFun_freshCube_coordinates (a b : ℕ) :
    iIndepFun (fun q : FreshIndex a b ↦ fun v : FreshCube a b ↦ v q)
      (freshCubeLaw a b) := by
  unfold freshCubeLaw
  exact iIndepFun_pi (X := fun _ : FreshIndex a b ↦ id)
    (fun _ ↦ aemeasurable_id)



noncomputable def freshFiltration (a b : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (FreshCube a b)) :=
  Filtration.natural (freshReveal a b) (stronglyMeasurable_freshReveal a b)




theorem freshFiltration_le_iSup_coordinates (a b k : ℕ) :
    freshFiltration a b k ≤
      ⨆ q : FreshIndex a b, ⨆ _h : q.1 ≤ k,
        MeasurableSpace.comap (fun v : FreshCube a b ↦ v q)
          (inferInstance : MeasurableSpace Bool) := by
  rw [freshFiltration]
  refine iSup₂_le fun j hj ↦ ?_
  by_cases hjfresh : j ∈ freshPrimes a b
  · have heq : freshReveal a b j =
        (fun v : FreshCube a b ↦ v ⟨j, hjfresh⟩) := by
      funext v
      simp [freshReveal, hjfresh]
    rw [heq]
    exact le_iSup₂_of_le (⟨j, hjfresh⟩ : FreshIndex a b) hj le_rfl
  · have heq : freshReveal a b j = (fun _ : FreshCube a b ↦ false) := by
      funext v
      simp [freshReveal, hjfresh]
    rw [heq]
    exact measurable_const.comap_le



theorem indep_freshCoordinate_freshFiltration {a b k : ℕ}
    (q : FreshIndex a b) (hq : k < q.1) :
    Indep
      (MeasurableSpace.comap (fun v : FreshCube a b ↦ v q)
        (inferInstance : MeasurableSpace Bool))
      (freshFiltration a b k) (freshCubeLaw a b) := by
  let coordMS : FreshIndex a b → MeasurableSpace (FreshCube a b) :=
    fun t ↦ MeasurableSpace.comap (fun v : FreshCube a b ↦ v t)
      (inferInstance : MeasurableSpace Bool)
  have hle : ∀ t, coordMS t ≤
      (inferInstance : MeasurableSpace (FreshCube a b)) := fun t ↦
    (measurable_pi_apply t).comap_le
  have hind : iIndep coordMS (freshCubeLaw a b) := by
    exact (iIndepFun_freshCube_coordinates a b).iIndep
  have hdisj : Disjoint ({q} : Set (FreshIndex a b)) {t | t.1 ≤ k} := by
    rw [Set.disjoint_left]
    intro t htq htk
    simp only [Set.mem_singleton_iff] at htq
    subst t
    exact (Nat.not_le_of_gt hq) htk
  have hlarge := indep_iSup_of_disjoint hle hind hdisj
  have hcoord : Indep (coordMS q)
      (⨆ t : FreshIndex a b, ⨆ _h : t.1 ≤ k, coordMS t)
      (freshCubeLaw a b) := by
    rw [iSup_singleton] at hlarge
    exact hlarge
  apply indep_of_indep_of_le_right hcoord
  exact freshFiltration_le_iSup_coordinates a b k


def freshCubeSign {a b : ℕ} (q : FreshIndex a b) (v : FreshCube a b) : ℝ :=
  if v q then 1 else -1

theorem integral_freshCubeSign {a b : ℕ} (q : FreshIndex a b) :
    ∫ v, freshCubeSign q v ∂freshCubeLaw a b = 0 := by
  let g : Bool → ℝ := fun x ↦ if x then 1 else -1
  calc
    (∫ v, freshCubeSign q v ∂freshCubeLaw a b) =
        ∫ v, g (v q) ∂freshCubeLaw a b := by rfl
    _ = ∫ x, g x ∂Measure.map (fun v : FreshCube a b ↦ v q)
        (freshCubeLaw a b) := by
      symm
      exact integral_map (measurable_pi_apply q).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = ∫ x, g x ∂coin := by
      unfold freshCubeLaw
      rw [(MeasureTheory.measurePreserving_eval
        (fun _ : FreshIndex a b ↦ coin) q).map_eq]
    _ = 0 := by
      have hgfalse : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
        (integrable_dirac (f := g) (by simp)).smul_measure (by norm_num)
      have hgtrue : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
        (integrable_dirac (f := g) (by simp)).smul_measure (by norm_num)
      rw [coin, integral_add_measure hgfalse hgtrue,
        integral_smul_measure, integral_smul_measure]
      norm_num [g]


theorem condExp_freshCubeSign_eq_zero {a b k : ℕ}
    (q : FreshIndex a b) (hq : k < q.1) :
    (freshCubeLaw a b)[freshCubeSign q | freshFiltration a b k] =ᵐ[
        freshCubeLaw a b] (0 : FreshCube a b → ℝ) := by
  have hsign : StronglyMeasurable[
      MeasurableSpace.comap (fun v : FreshCube a b ↦ v q)
        (inferInstance : MeasurableSpace Bool)] (freshCubeSign q) := by
    exact (measurable_of_finite (fun x : Bool ↦ if x then (1 : ℝ) else -1))
      |>.stronglyMeasurable.comp_measurable
        (comap_measurable fun v : FreshCube a b ↦ v q)
  have h := condExp_indep_eq
    (measurable_pi_apply q).comap_le
    ((freshFiltration a b).le k)
    hsign
    (indep_freshCoordinate_freshFiltration q hq)
  exact h.trans (ae_of_all (freshCubeLaw a b) fun _ ↦ integral_freshCubeSign q)



theorem stronglyMeasurable_ε_splice_freshFiltration {a b p k : ℕ}
    (old : Omega) (hp : p ∈ freshPrimes a b → p ≤ k) :
    StronglyMeasurable[freshFiltration a b k]
      (fun v : FreshCube a b ↦ ε (spliceFresh old v) p) := by
  by_cases hpfresh : p ∈ freshPrimes a b
  · have hpk : p ≤ k := hp hpfresh
    have hr := (Filtration.stronglyAdapted_natural
      (stronglyMeasurable_freshReveal a b) p).mono
        ((freshFiltration a b).mono hpk)
    have hs : StronglyMeasurable[freshFiltration a b k]
        (fun v : FreshCube a b ↦
          if freshReveal a b p v then (1 : ℝ) else -1) :=
      (measurable_of_finite (fun x : Bool ↦ if x then (1 : ℝ) else -1))
        |>.stronglyMeasurable.comp_measurable hr.measurable
    convert hs using 1
    funext v
    simp [freshReveal, hpfresh, spliceFresh, ε]
  · have heq : (fun v : FreshCube a b ↦ ε (spliceFresh old v) p) =
        fun _ ↦ ε old p := by
      funext v
      simp [spliceFresh, hpfresh, ε]
    rw [heq]
    exact stronglyMeasurable_const



theorem stronglyMeasurable_freshCharacter_splice_freshFiltration
    {a b k : ℕ} (old : Omega) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p ∈ freshPrimes a b → p ≤ k) :
    StronglyMeasurable[freshFiltration a b k]
      (fun v : FreshCube a b ↦ freshCharacter (spliceFresh old v) S) := by
  classical
  unfold freshCharacter
  exact Finset.stronglyMeasurable_fun_prod S fun p hp ↦
    stronglyMeasurable_ε_splice_freshFiltration old (hS p hp)



theorem stronglyMeasurable_Ψ_splice_freshFiltration {a b c k : ℕ}
    (old : Omega) (z : ℕ)
    (hck : ∀ p, p ∈ freshPrimes a b → p ≤ c → p ≤ k) :
    StronglyMeasurable[freshFiltration a b k]
      (fun v : FreshCube a b ↦ Ψ (spliceFresh old v) z c) := by
  classical
  simp_rw [Ψ_eq_sum_squarefreeSmoothSets]
  apply Finset.stronglyMeasurable_fun_sum
  intro S hS
  apply stronglyMeasurable_freshCharacter_splice_freshFiltration old
  intro p hpS hpfresh
  have hsub := (mem_squarefreeSmoothSets.mp hS).1 hpS
  exact hck p hpfresh (Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hsub).1)


def freshCutoff (a b k : ℕ) : ℕ := max a (min k b)

theorem freshCutoff_eq_a {a b k : ℕ} (_hab : a ≤ b) (hk : k ≤ a) :
    freshCutoff a b k = a := by
  unfold freshCutoff
  omega

theorem freshCutoff_eq_self {a b k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    freshCutoff a b k = k := by
  unfold freshCutoff
  omega

theorem freshCutoff_eq_b {a b k : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    freshCutoff a b k = b := by
  unfold freshCutoff
  omega

theorem freshCutoff_le {a b k : ℕ} (hab : a ≤ b) :
    freshCutoff a b k ≤ b := by
  unfold freshCutoff
  omega



noncomputable def frozenSmoothPath {a b : ℕ} (old : Omega) (z : ℕ) :
    ℕ → FreshCube a b → ℝ :=
  fun k v ↦ Ψ (spliceFresh old v) z (freshCutoff a b k)

theorem frozenSmoothPath_of_le_a {a b k : ℕ} (old : Omega) (z : ℕ)
    (hab : a ≤ b) (hk : k ≤ a) :
    frozenSmoothPath (a := a) (b := b) old z k =
      fun v ↦ Ψ (spliceFresh old v) z a := by
  funext v
  simp [frozenSmoothPath, freshCutoff_eq_a hab hk]

theorem frozenSmoothPath_of_mem {a b k : ℕ} (old : Omega) (z : ℕ)
    (hak : a ≤ k) (hkb : k ≤ b) :
    frozenSmoothPath (a := a) (b := b) old z k =
      fun v ↦ Ψ (spliceFresh old v) z k := by
  funext v
  simp [frozenSmoothPath, freshCutoff_eq_self hak hkb]

theorem frozenSmoothPath_of_ge_b {a b k : ℕ} (old : Omega) (z : ℕ)
    (hab : a ≤ b) (hk : b ≤ k) :
    frozenSmoothPath (a := a) (b := b) old z k =
      fun v ↦ Ψ (spliceFresh old v) z b := by
  funext v
  simp [frozenSmoothPath, freshCutoff_eq_b hab hk]



theorem stronglyMeasurable_frozenSmoothPath {a b : ℕ}
    (old : Omega) (z : ℕ) (_hab : a ≤ b) (k : ℕ) :
    StronglyMeasurable[freshFiltration a b k]
      (frozenSmoothPath (a := a) (b := b) old z k) := by
  apply stronglyMeasurable_Ψ_splice_freshFiltration old z
  intro p hpfresh hpc
  have hpa : a < p := (mem_freshPrimes.mp hpfresh).2.1
  have hpb : p ≤ b := (mem_freshPrimes.mp hpfresh).2.2
  unfold freshCutoff at hpc
  omega

theorem integrable_frozenSmoothPath {a b : ℕ}
    (old : Omega) (z k : ℕ) :
    Integrable (frozenSmoothPath (a := a) (b := b) old z k)
      (freshCubeLaw a b) := by
  exact Integrable.of_finite



theorem condExp_frozenSmoothPath_succ {a b : ℕ}
    (old : Omega) (z : ℕ) (hab : a ≤ b) (k : ℕ) :
    (freshCubeLaw a b)[
        frozenSmoothPath (a := a) (b := b) old z (k + 1) |
        freshFiltration a b k] =ᵐ[freshCubeLaw a b]
      frozenSmoothPath (a := a) (b := b) old z k := by
  by_cases hka : k < a
  · have hk : k ≤ a := hka.le
    have hk1 : k + 1 ≤ a := by omega
    have heq : frozenSmoothPath (a := a) (b := b) old z (k + 1) =
        frozenSmoothPath (a := a) (b := b) old z k := by
      rw [frozenSmoothPath_of_le_a old z hab hk1,
        frozenSmoothPath_of_le_a old z hab hk]
    rw [heq]
    rw [condExp_of_stronglyMeasurable ((freshFiltration a b).le k)
      (stronglyMeasurable_frozenSmoothPath old z hab k)
      (integrable_frozenSmoothPath old z k)]
  · have hak : a ≤ k := Nat.le_of_not_gt hka
    by_cases hbk : b ≤ k
    · have heq : frozenSmoothPath (a := a) (b := b) old z (k + 1) =
          frozenSmoothPath (a := a) (b := b) old z k := by
        rw [frozenSmoothPath_of_ge_b old z hab (hbk.trans (Nat.le_succ k)),
          frozenSmoothPath_of_ge_b old z hab hbk]
      rw [heq]
      rw [condExp_of_stronglyMeasurable ((freshFiltration a b).le k)
        (stronglyMeasurable_frozenSmoothPath old z hab k)
        (integrable_frozenSmoothPath old z k)]
    · have hkb : k < b := Nat.lt_of_not_ge hbk
      have hk1b : k + 1 ≤ b := by omega
      by_cases hp : (k + 1).Prime
      · have hqmem : k + 1 ∈ freshPrimes a b := by
          rw [mem_freshPrimes]
          exact ⟨hp, by omega, hk1b⟩
        let q : FreshIndex a b := ⟨k + 1, hqmem⟩
        let c : FreshCube a b → ℝ := fun v ↦
          Ψ (spliceFresh old v) (z / (k + 1)) k
        have hc_meas : StronglyMeasurable[freshFiltration a b k] c := by
          apply stronglyMeasurable_Ψ_splice_freshFiltration old (z / (k + 1))
          intro p _hpfresh hpk
          exact hpk
        have hc_int : Integrable c (freshCubeLaw a b) := Integrable.of_finite
        have hsign_int : Integrable (freshCubeSign q) (freshCubeLaw a b) :=
          Integrable.of_finite
        have hprod_int : Integrable
            (fun v ↦ c v * freshCubeSign q v) (freshCubeLaw a b) :=
          Integrable.of_finite
        have hpull :
            (freshCubeLaw a b)[fun v ↦ c v * freshCubeSign q v |
                freshFiltration a b k] =ᵐ[freshCubeLaw a b]
              fun v ↦ c v *
                ((freshCubeLaw a b)[freshCubeSign q | freshFiltration a b k]) v :=
          condExp_mul_of_stronglyMeasurable_left hc_meas hprod_int hsign_int
        have hsignzero := condExp_freshCubeSign_eq_zero
          (a := a) (b := b) (k := k) q (by simp [q])
        have hinczero :
            (freshCubeLaw a b)[fun v ↦ freshCubeSign q v * c v |
                freshFiltration a b k] =ᵐ[freshCubeLaw a b]
              (0 : FreshCube a b → ℝ) := by
          calc
            (freshCubeLaw a b)[fun v ↦ freshCubeSign q v * c v |
                freshFiltration a b k] =ᵐ[freshCubeLaw a b]
                (freshCubeLaw a b)[fun v ↦ c v * freshCubeSign q v |
                  freshFiltration a b k] :=
              condExp_congr_ae (ae_of_all (freshCubeLaw a b) fun _ ↦ mul_comm _ _)
            _ =ᵐ[freshCubeLaw a b] fun v ↦ c v *
                ((freshCubeLaw a b)[freshCubeSign q | freshFiltration a b k]) v := hpull
            _ =ᵐ[freshCubeLaw a b] 0 := by
              filter_upwards [hsignzero] with v hv
              simp [hv]
        have hrec :
            frozenSmoothPath (a := a) (b := b) old z (k + 1) =
              frozenSmoothPath (a := a) (b := b) old z k +
                fun v ↦ freshCubeSign q v * c v := by
          funext v
          simp only [frozenSmoothPath,
            freshCutoff_eq_self hak hkb.le,
            freshCutoff_eq_self (by omega : a ≤ k + 1) hk1b,
            Pi.add_apply]
          have hr := Ψ_recurrence (spliceFresh old v) z (Nat.succ_pos k)
          simp only [hp, if_true] at hr
          rw [hr]
          congr 1
          simp [q, c, freshCubeSign, spliceFresh, hqmem, ε]
        rw [hrec]
        have hbase :
            (freshCubeLaw a b)[
                frozenSmoothPath (a := a) (b := b) old z k |
                freshFiltration a b k] =ᵐ[freshCubeLaw a b]
              frozenSmoothPath (a := a) (b := b) old z k := by
          rw [condExp_of_stronglyMeasurable ((freshFiltration a b).le k)
            (stronglyMeasurable_frozenSmoothPath old z hab k)
            (integrable_frozenSmoothPath old z k)]
        exact (condExp_add (integrable_frozenSmoothPath old z k)
          ((integrable_congr (ae_of_all (freshCubeLaw a b) fun _ ↦ mul_comm _ _)).mpr
            hprod_int) (freshFiltration a b k)).trans
          (by simpa only [Pi.add_apply, Pi.zero_apply, add_zero] using hbase.add hinczero)
      · have heq : frozenSmoothPath (a := a) (b := b) old z (k + 1) =
            frozenSmoothPath (a := a) (b := b) old z k := by
          funext v
          simp only [frozenSmoothPath,
            freshCutoff_eq_self hak hkb.le,
            freshCutoff_eq_self (by omega : a ≤ k + 1) hk1b]
          simpa [hp] using
            Ψ_recurrence (spliceFresh old v) z (Nat.succ_pos k)
        rw [heq]
        rw [condExp_of_stronglyMeasurable ((freshFiltration a b).le k)
          (stronglyMeasurable_frozenSmoothPath old z hab k)
          (integrable_frozenSmoothPath old z k)]


theorem frozenSmoothPath_martingale {a b : ℕ}
    (old : Omega) (z : ℕ) (hab : a ≤ b) :
    Martingale (frozenSmoothPath (a := a) (b := b) old z)
      (freshFiltration a b) (freshCubeLaw a b) := by
  apply martingale_nat
    (fun k ↦ stronglyMeasurable_frozenSmoothPath old z hab k)
    (integrable_frozenSmoothPath old z)
  intro k
  exact (condExp_frozenSmoothPath_succ old z hab k).symm


noncomputable def frozenSmoothTerminal {a b : ℕ} (old : Omega) (z : ℕ) :
    FreshCube a b → ℝ :=
  fun v ↦ Ψ (spliceFresh old v) z b



theorem frozenSmoothTerminal_eq_freshWalshExpansion {a b : ℕ}
    (old : Omega) (z : ℕ) (hab : a ≤ b) (v : FreshCube a b) :
    frozenSmoothTerminal (a := a) (b := b) old z v =
      freshWalshExpansion (spliceFresh old v) z a b := by
  exact Ψ_eq_freshWalshExpansion (spliceFresh old v) z hab

theorem stronglyMeasurable_frozenSmoothTerminal {a b : ℕ}
    (old : Omega) (z : ℕ) :
    StronglyMeasurable (frozenSmoothTerminal (a := a) (b := b) old z) := by
  exact (measurable_of_finite _).stronglyMeasurable


theorem stronglyMeasurable_id_freshFiltration_terminal (a b : ℕ) :
    StronglyMeasurable[freshFiltration a b b] (id : FreshCube a b → FreshCube a b) := by
  have hmeas : Measurable[freshFiltration a b b]
      (id : FreshCube a b → FreshCube a b) := by
    refine @measurable_pi_lambda (FreshCube a b) (FreshIndex a b) (fun _ ↦ Bool)
      (freshFiltration a b b) (fun _ ↦ inferInstance) id (fun q ↦ ?_)
    have hqb : q.1 ≤ b := (mem_freshPrimes.mp q.2).2.2
    have hq := (Filtration.stronglyAdapted_natural
      (stronglyMeasurable_freshReveal a b) q.1).mono
        ((freshFiltration a b).mono hqb)
    have heq : (fun v : FreshCube a b ↦ freshReveal a b q.1 v) =
        fun v ↦ v q := by
      funext v
      simp [freshReveal, q.2]
    change Measurable[freshFiltration a b b] (fun v : FreshCube a b ↦ v q)
    rw [← heq]
    simpa [freshFiltration] using hq.measurable
  exact hmeas.stronglyMeasurable



theorem stronglyMeasurable_frozenSmoothTerminal_at_terminal {a b : ℕ}
    (old : Omega) (z : ℕ) :
    StronglyMeasurable[freshFiltration a b b]
      (frozenSmoothTerminal (a := a) (b := b) old z) := by
  exact (stronglyMeasurable_frozenSmoothTerminal old z).comp_measurable
    (stronglyMeasurable_id_freshFiltration_terminal a b).measurable

theorem integrable_frozenSmoothTerminal {a b : ℕ}
    (old : Omega) (z : ℕ) :
    Integrable (frozenSmoothTerminal (a := a) (b := b) old z)
      (freshCubeLaw a b) := by
  exact Integrable.of_finite



noncomputable def frozenSmoothDoob {a b : ℕ} (old : Omega) (z : ℕ) :
    ℕ → FreshCube a b → ℝ :=
  fun k ↦ (freshCubeLaw a b)[
    frozenSmoothTerminal (a := a) (b := b) old z | freshFiltration a b k]

theorem frozenSmoothDoob_martingale {a b : ℕ} (old : Omega) (z : ℕ) :
    Martingale (frozenSmoothDoob (a := a) (b := b) old z)
      (freshFiltration a b) (freshCubeLaw a b) := by
  exact martingale_condExp
    (frozenSmoothTerminal (a := a) (b := b) old z)
    (freshFiltration a b) (freshCubeLaw a b)



theorem frozenSmoothDoob_terminal {a b : ℕ} (old : Omega) (z : ℕ) :
    frozenSmoothDoob (a := a) (b := b) old z b =
      frozenSmoothTerminal (a := a) (b := b) old z := by
  unfold frozenSmoothDoob
  exact condExp_of_stronglyMeasurable ((freshFiltration a b).le b)
    (stronglyMeasurable_frozenSmoothTerminal_at_terminal old z)
    (integrable_frozenSmoothTerminal old z)




theorem frozenSmoothDoob_ae_eq_frozenSmoothPath {a b k : ℕ}
    (old : Omega) (z : ℕ) (hab : a ≤ b) (hkb : k ≤ b) :
    frozenSmoothDoob (a := a) (b := b) old z k =ᵐ[freshCubeLaw a b]
      frozenSmoothPath (a := a) (b := b) old z k := by
  have hb : frozenSmoothPath (a := a) (b := b) old z b =
      frozenSmoothTerminal (a := a) (b := b) old z := by
    exact frozenSmoothPath_of_ge_b (a := a) (b := b) old z hab le_rfl
  have hmart := frozenSmoothPath_martingale old z hab
  unfold frozenSmoothDoob
  exact (condExp_congr_ae (ae_of_all (freshCubeLaw a b) fun v ↦
    congrFun hb.symm v)).trans (hmart.condExp_ae_eq hkb)







theorem frozenSmoothDoob_evenMoment_le {a b : ℕ}
    (old : Omega) (z r : ℕ) :
    ∫ v, finiteRunningMax
          (fun k v ↦ |frozenSmoothDoob (a := a) (b := b) old z k v| ^ r)
          b v ^ 2 ∂freshCubeLaw a b ≤
      4 * ∫ v, |frozenSmoothTerminal (a := a) (b := b) old z v| ^ (2 * r)
        ∂freshCubeLaw a b := by
  have hX := frozenSmoothDoob_martingale (a := a) (b := b) old z
  have hint : ∀ k, Integrable
      (fun v ↦ |frozenSmoothDoob (a := a) (b := b) old z k v| ^ r)
      (freshCubeLaw a b) := fun _ ↦ Integrable.of_finite
  have hbase : Integrable
      (fun v ↦ |frozenSmoothDoob (a := a) (b := b) old z b v| ^ r)
      (freshCubeLaw a b) := Integrable.of_finite
  have hterminal : MemLp
      (fun v ↦ |frozenSmoothDoob (a := a) (b := b) old z b v| ^ r) 2
      (freshCubeLaw a b) :=
    (memLp_two_iff_integrable_sq hbase.aestronglyMeasurable).2 Integrable.of_finite
  have h := Martingale.integral_sq_finiteRunningMax_abs_pow_le
    hX r b hint hterminal
  simpa only [frozenSmoothDoob_terminal] using h



theorem frozenSmoothPath_evenMoment_le {a b : ℕ}
    (old : Omega) (z r : ℕ) (hab : a ≤ b) :
    ∫ v, finiteRunningMax
          (fun k v ↦ |frozenSmoothPath (a := a) (b := b) old z k v| ^ r)
          b v ^ 2 ∂freshCubeLaw a b ≤
      4 * ∫ v, |frozenSmoothTerminal (a := a) (b := b) old z v| ^ (2 * r)
        ∂freshCubeLaw a b := by
  have hX := frozenSmoothPath_martingale old z hab
  have hint : ∀ k, Integrable
      (fun v ↦ |frozenSmoothPath (a := a) (b := b) old z k v| ^ r)
      (freshCubeLaw a b) := fun _ ↦ Integrable.of_finite
  have hbase : Integrable
      (fun v ↦ |frozenSmoothPath (a := a) (b := b) old z b v| ^ r)
      (freshCubeLaw a b) := Integrable.of_finite
  have hterminal : MemLp
      (fun v ↦ |frozenSmoothPath (a := a) (b := b) old z b v| ^ r) 2
      (freshCubeLaw a b) :=
    (memLp_two_iff_integrable_sq hbase.aestronglyMeasurable).2 Integrable.of_finite
  have h := Martingale.integral_sq_finiteRunningMax_abs_pow_le
    hX r b hint hterminal
  have hb : frozenSmoothPath (a := a) (b := b) old z b =
      frozenSmoothTerminal (a := a) (b := b) old z := by
    exact frozenSmoothPath_of_ge_b (a := a) (b := b) old z hab le_rfl
  simpa only [hb] using h



theorem frozenSmoothPath_evenMoment_le_freshWalsh {a b : ℕ}
    (old : Omega) (z r : ℕ) (hab : a ≤ b) :
    ∫ v, finiteRunningMax
          (fun k v ↦ |frozenSmoothPath (a := a) (b := b) old z k v| ^ r)
          b v ^ 2 ∂freshCubeLaw a b ≤
      4 * ∫ v,
        |freshWalshExpansion (spliceFresh old v) z a b| ^ (2 * r)
        ∂freshCubeLaw a b := by
  simpa only [frozenSmoothTerminal_eq_freshWalshExpansion old z hab] using
    frozenSmoothPath_evenMoment_le (a := a) (b := b) old z r hab



theorem frozenSmoothDoob_evenMoment_le_freshWalsh {a b : ℕ}
    (old : Omega) (z r : ℕ) (hab : a ≤ b) :
    ∫ v, finiteRunningMax
          (fun k v ↦ |frozenSmoothDoob (a := a) (b := b) old z k v| ^ r)
          b v ^ 2 ∂freshCubeLaw a b ≤
      4 * ∫ v,
        |freshWalshExpansion (spliceFresh old v) z a b| ^ (2 * r)
        ∂freshCubeLaw a b := by
  simpa only [frozenSmoothTerminal_eq_freshWalshExpansion old z hab] using
    frozenSmoothDoob_evenMoment_le (a := a) (b := b) old z r

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/SmoothMartingale.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory

namespace Erdos
namespace Problem520











def epsilonProcess (p : ℕ) (omega : Omega) : ℝ := ε omega p

theorem stronglyMeasurable_epsilonProcess (p : ℕ) :
    StronglyMeasurable (epsilonProcess p) :=
  (measurable_ε p).stronglyMeasurable


noncomputable def εFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Omega) :=
  Filtration.natural epsilonProcess stronglyMeasurable_epsilonProcess

theorem stronglyAdapted_epsilonProcess :
    StronglyAdapted εFiltration epsilonProcess :=
  Filtration.stronglyAdapted_natural stronglyMeasurable_epsilonProcess

theorem stronglyMeasurable_ε_filtration {q p : ℕ} (hqp : q ≤ p) :
    StronglyMeasurable[εFiltration p] (fun omega : Omega => ε omega q) := by
  exact (stronglyAdapted_epsilonProcess q).mono (εFiltration.mono hqp)



theorem stronglyMeasurable_freshCharacter_filtration {S : Finset ℕ} {p : ℕ}
    (hS : ∀ q ∈ S, q ≤ p) :
    StronglyMeasurable[εFiltration p]
      (fun omega : Omega => freshCharacter omega S) := by
  classical
  unfold freshCharacter
  exact Finset.stronglyMeasurable_fun_prod S fun q hq =>
    stronglyMeasurable_ε_filtration (hS q hq)

theorem stronglyMeasurable_freshCharacter (S : Finset ℕ) :
    StronglyMeasurable (fun omega : Omega => freshCharacter omega S) := by
  classical
  unfold freshCharacter
  exact Finset.stronglyMeasurable_fun_prod S fun q _ =>
    (measurable_ε q).stronglyMeasurable

@[simp] theorem abs_freshCharacter (omega : Omega) (S : Finset ℕ) :
    |freshCharacter omega S| = 1 := by
  rw [freshCharacter, Finset.abs_prod]
  simp

theorem integrable_freshCharacter (S : Finset ℕ) :
    Integrable (fun omega : Omega => freshCharacter omega S) μ := by
  apply Integrable.of_bound (stronglyMeasurable_freshCharacter S).aestronglyMeasurable 1
  exact ae_of_all μ fun omega => by simp [Real.norm_eq_abs]


theorem stronglyMeasurable_Ψ_filtration (z p : ℕ) :
    StronglyMeasurable[εFiltration p] (fun omega : Omega => Ψ omega z p) := by
  classical
  simp_rw [Ψ_eq_sum_squarefreeSmoothSets]
  apply Finset.stronglyMeasurable_fun_sum
  intro S hS
  apply stronglyMeasurable_freshCharacter_filtration
  intro q hq
  have hsub := (mem_squarefreeSmoothSets.mp hS).1 hq
  exact Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hsub).1

theorem stronglyAdapted_Ψ (z : ℕ) :
    StronglyAdapted εFiltration (fun p omega => Ψ omega z p) :=
  fun p => stronglyMeasurable_Ψ_filtration z p

theorem integrable_Ψ (z p : ℕ) :
    Integrable (fun omega : Omega => Ψ omega z p) μ := by
  classical
  simp_rw [Ψ_eq_sum_squarefreeSmoothSets]
  exact integrable_finsetSum _ fun S _ => integrable_freshCharacter S


theorem norm_Ψ_le_card (omega : Omega) (z p : ℕ) :
    ‖Ψ omega z p‖ ≤ (squarefreeSmoothSets z p).card := by
  rw [Ψ_eq_sum_squarefreeSmoothSets]
  calc
    ‖∑ S ∈ squarefreeSmoothSets z p, freshCharacter omega S‖ ≤
        ∑ S ∈ squarefreeSmoothSets z p, ‖freshCharacter omega S‖ :=
      norm_sum_le _ _
    _ = (squarefreeSmoothSets z p).card := by
      simp [Real.norm_eq_abs]


theorem memLp_two_Ψ (z p : ℕ) :
    MemLp (fun omega : Omega => Ψ omega z p) 2 μ := by
  apply MemLp.of_bound (p := (2 : ℝ≥0∞)) (μ := μ)
    ((stronglyMeasurable_Ψ_filtration z p).mono
      (εFiltration.le p)).aestronglyMeasurable
    ((squarefreeSmoothSets z p).card : ℝ)
  exact ae_of_all μ fun omega => norm_Ψ_le_card omega z p



theorem condExp_ε_succ_eq_zero (p : ℕ) :
    μ[fun omega : Omega => ε omega (p + 1) | εFiltration p] =ᵐ[μ]
      (0 : Omega → ℝ) := by
  have h := iIndepFun_ε.condExp_natural_ae_eq_of_lt
    stronglyMeasurable_epsilonProcess p.lt_succ_self
  change μ[epsilonProcess (p + 1) | εFiltration p] =ᵐ[μ] (0 : Omega → ℝ)
  change μ[epsilonProcess (p + 1) | εFiltration p] =ᵐ[μ]
      (fun _ ↦ ∫ ω, epsilonProcess (p + 1) ω ∂μ) at h
  have hz : (∫ ω, epsilonProcess (p + 1) ω ∂μ) = 0 := integral_ε _
  rw [hz] at h
  exact h


theorem condExp_Ψ_succ (z p : ℕ) :
    μ[fun omega : Omega => Ψ omega z (p + 1) | εFiltration p] =ᵐ[μ]
      fun omega => Ψ omega z p := by
  by_cases hp : (p + 1).Prime
  · let c : Omega → ℝ := fun omega => Ψ omega (z / (p + 1)) p
    have hc_meas : StronglyMeasurable[εFiltration p] c :=
      stronglyMeasurable_Ψ_filtration _ _
    have hc_int : Integrable c μ := integrable_Ψ _ _
    have heps_int : Integrable (fun omega : Omega => ε omega (p + 1)) μ :=
      integrable_ε _
    have hprod_int : Integrable
        (fun omega : Omega => c omega * ε omega (p + 1)) μ := by
      apply hc_int.mul_bdd (c := 1)
        (measurable_ε (p + 1)).aestronglyMeasurable
      exact ae_of_all μ fun omega => by simp [Real.norm_eq_abs]
    have hpull :
        μ[fun omega : Omega => c omega * ε omega (p + 1) | εFiltration p] =ᵐ[μ]
          fun omega => c omega *
            (μ[fun omega : Omega => ε omega (p + 1) | εFiltration p]) omega :=
      condExp_mul_of_stronglyMeasurable_left hc_meas hprod_int heps_int
    have hinczero :
        μ[fun omega : Omega => ε omega (p + 1) * c omega | εFiltration p] =ᵐ[μ]
          (0 : Omega → ℝ) := by
      calc
        μ[fun omega : Omega => ε omega (p + 1) * c omega | εFiltration p]
            =ᵐ[μ]
            μ[fun omega : Omega => c omega * ε omega (p + 1) | εFiltration p] :=
          condExp_congr_ae (ae_of_all μ fun omega => mul_comm _ _)
        _ =ᵐ[μ] fun omega => c omega *
            (μ[fun omega : Omega => ε omega (p + 1) | εFiltration p]) omega := hpull
        _ =ᵐ[μ] 0 := by
          filter_upwards [condExp_ε_succ_eq_zero p] with omega homega
          simp [homega]
    have hrec : (fun omega : Omega => Ψ omega z (p + 1)) =
        (fun omega => Ψ omega z p) +
          (fun omega => ε omega (p + 1) * c omega) := by
      funext omega
      simpa [c, hp] using Ψ_recurrence omega z (Nat.succ_pos p)
    rw [hrec]
    have hbase :
        μ[fun omega : Omega => Ψ omega z p | εFiltration p] =ᵐ[μ]
          fun omega => Ψ omega z p := by
      rw [condExp_of_stronglyMeasurable (εFiltration.le p)
        (stronglyMeasurable_Ψ_filtration z p) (integrable_Ψ z p)]
    exact (condExp_add (integrable_Ψ z p)
      ((integrable_congr (ae_of_all μ fun omega => mul_comm _ _)).mpr hprod_int)
      (εFiltration p)).trans
      (by simpa only [Pi.add_apply, Pi.zero_apply, add_zero] using hbase.add hinczero)
  · have hrec : (fun omega : Omega => Ψ omega z (p + 1)) =
        fun omega => Ψ omega z p := by
      funext omega
      simpa [hp] using Ψ_recurrence omega z (Nat.succ_pos p)
    rw [hrec]
    rw [condExp_of_stronglyMeasurable (εFiltration.le p)
      (stronglyMeasurable_Ψ_filtration z p) (integrable_Ψ z p)]


theorem martingale_Ψ (z : ℕ) :
    Martingale (fun p omega => Ψ omega z p) εFiltration μ := by
  apply martingale_nat (stronglyAdapted_Ψ z) (integrable_Ψ z)
  intro p
  exact (condExp_Ψ_succ z p).symm

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/ThinEuler.lean.
section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520


noncomputable def freshReciprocalSum (a b : ℕ) : ℝ :=
  ∑ p ∈ freshPrimes a b, (p : ℝ)⁻¹


noncomputable def freshBonamiWeight (t : ℝ) (S : Finset ℕ) : ℝ :=
  t ^ #S / (freshProduct S : ℝ)

theorem prod_div_cast_freshProduct (t : ℝ) (S : Finset ℕ) :
    (∏ p ∈ S, t / (p : ℝ)) = freshBonamiWeight t S := by
  simp [freshBonamiWeight, freshProduct, Finset.prod_div_distrib]



theorem sum_freshBonamiWeight_eq_eulerProduct (t : ℝ) (a b : ℕ) :
    (∑ S ∈ (freshPrimes a b).powerset, freshBonamiWeight t S) =
      ∏ p ∈ freshPrimes a b, (1 + t / (p : ℝ)) := by
  classical
  rw [show (∏ p ∈ freshPrimes a b, (1 + t / (p : ℝ))) =
      ∏ p ∈ freshPrimes a b, (t / (p : ℝ) + 1) by
    apply Finset.prod_congr rfl
    intro p _hp
    ring]
  rw [Finset.prod_add (fun p : ℕ => t / (p : ℝ)) (fun _ => 1)]
  simp only [Finset.prod_const_one, mul_one]
  exact Finset.sum_congr rfl fun S _hS =>
    (prod_div_cast_freshProduct t S).symm


theorem eulerProduct_le_exp_freshReciprocalSum
    {t : ℝ} (ht : 0 ≤ t) (a b : ℕ) :
    (∏ p ∈ freshPrimes a b, (1 + t / (p : ℝ))) ≤
      Real.exp (t * freshReciprocalSum a b) := by
  classical
  calc
    (∏ p ∈ freshPrimes a b, (1 + t / (p : ℝ)))
        ≤ ∏ p ∈ freshPrimes a b, Real.exp (t / (p : ℝ)) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            have hp0 : (0 : ℝ) < p := by
              exact_mod_cast (mem_freshPrimes.mp hp).1.pos
            exact add_nonneg zero_le_one (div_nonneg ht hp0.le)
          · intro p hp
            simpa [add_comm] using Real.add_one_le_exp (t / (p : ℝ))
    _ = Real.exp (∑ p ∈ freshPrimes a b, t / (p : ℝ)) := by
      rw [Real.exp_sum]
    _ = Real.exp (t * freshReciprocalSum a b) := by
      congr 1
      simp [freshReciprocalSum, div_eq_mul_inv, Finset.mul_sum]



theorem sum_freshBonamiWeight_le_exp
    {t C : ℝ} (ht : 0 ≤ t) {ell a b : ℕ} (_hell : 0 < ell)
    (hrecip : freshReciprocalSum a b ≤ C / ell) :
    (∑ S ∈ (freshPrimes a b).powerset, freshBonamiWeight t S) ≤
      Real.exp (C * t / ell) := by
  rw [sum_freshBonamiWeight_eq_eulerProduct]
  refine (eulerProduct_le_exp_freshReciprocalSum ht a b).trans ?_
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hrecip ht
  calc
    t * freshReciprocalSum a b ≤ t * (C / ell) := this
    _ = C * t / ell := by ring

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/OrthogonalMaximal.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal symmDiff

namespace Erdos
namespace Problem520










theorem measurable_f (n : ℕ) : Measurable fun omega : Omega => f omega n := by
  by_cases hn : Squarefree n
  · simp only [f, if_pos hn]
    exact Finset.measurable_fun_prod n.primeFactors fun p _ => measurable_ε p
  · simp [f, hn]

theorem integrable_f (n : ℕ) : Integrable (fun omega : Omega => f omega n) μ := by
  apply Integrable.of_bound (measurable_f n).aestronglyMeasurable 1
  filter_upwards [] with omega
  by_cases hn : Squarefree n
  · simp [f, hn]
  · simp [f, hn]

@[simp] theorem f_sq (omega : Omega) (n : ℕ) :
    f omega n ^ 2 = if Squarefree n then 1 else 0 := by
  by_cases hn : Squarefree n
  · rw [if_pos hn, f_eq_prod_primeFactors_of_squarefree omega hn,
      ← Finset.prod_pow]
    simp
  · simp [f, hn]

theorem integral_freshCharacter_of_nonempty (S : Finset ℕ)
    (hS : S.Nonempty) :
    ∫ omega, freshCharacter omega S ∂μ = 0 := by
  let X : S → Omega → ℝ := fun p omega => ε omega p.1
  have hX : iIndepFun X μ := by
    exact iIndepFun.precomp Subtype.val_injective iIndepFun_ε
  have hprod := hX.integral_fun_prod_eq_prod_integral
    (fun p => (measurable_ε p.1).aestronglyMeasurable)
  have hzero : ∏ p : S, ∫ omega, X p omega ∂μ = 0 := by
    apply Finset.prod_eq_zero (i := ⟨hS.choose, hS.choose_spec⟩)
    · exact Finset.mem_univ _
    · exact integral_ε hS.choose
  calc
    (∫ omega, freshCharacter omega S ∂μ) =
        ∫ omega, ∏ p : S, ε omega p.1 ∂μ := by
      congr 1
      funext omega
      exact (Finset.prod_coe_sort S (fun p => ε omega p)).symm
    _ = ∏ p : S, ∫ omega, X p omega ∂μ := hprod
    _ = 0 := hzero

theorem freshCharacter_mul (omega : Omega) (S T : Finset ℕ) :
    freshCharacter omega S * freshCharacter omega T =
      freshCharacter omega (S ∆ T) := by
  classical
  have hS : S = (S \ T) ∪ (S ∩ T) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdS : Disjoint (S \ T) (S ∩ T) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).2
  have hdT : Disjoint (T \ S) (S ∩ T) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).1
  have hdST : Disjoint (S \ T) (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  have hsymm : S ∆ T = (S \ T) ∪ (T \ S) := rfl
  have hcommon : freshCharacter omega (S ∩ T) ^ 2 = 1 := by
    unfold freshCharacter
    rw [← Finset.prod_pow]
    simp
  have hcharS : freshCharacter omega S =
      freshCharacter omega (S \ T) * freshCharacter omega (S ∩ T) := by
    calc
      freshCharacter omega S =
          freshCharacter omega ((S \ T) ∪ (S ∩ T)) :=
        congrArg (freshCharacter omega) hS
      _ = freshCharacter omega (S \ T) *
          freshCharacter omega (S ∩ T) := by
        unfold freshCharacter
        rw [Finset.prod_union hdS]
  have hcharT : freshCharacter omega T =
      freshCharacter omega (T \ S) * freshCharacter omega (S ∩ T) := by
    calc
      freshCharacter omega T =
          freshCharacter omega ((T \ S) ∪ (S ∩ T)) :=
        congrArg (freshCharacter omega) hT
      _ = freshCharacter omega (T \ S) *
          freshCharacter omega (S ∩ T) := by
        unfold freshCharacter
        rw [Finset.prod_union hdT]
  have hcharSymm : freshCharacter omega (S ∆ T) =
      freshCharacter omega (S \ T) * freshCharacter omega (T \ S) := by
    calc
      freshCharacter omega (S ∆ T) =
          freshCharacter omega ((S \ T) ∪ (T \ S)) :=
        congrArg (freshCharacter omega) hsymm
      _ = freshCharacter omega (S \ T) *
          freshCharacter omega (T \ S) := by
        unfold freshCharacter
        rw [Finset.prod_union hdST]
  rw [hcharS, hcharT, hcharSymm]
  calc
    freshCharacter omega (S \ T) * freshCharacter omega (S ∩ T) *
        (freshCharacter omega (T \ S) * freshCharacter omega (S ∩ T)) =
      freshCharacter omega (S \ T) * freshCharacter omega (T \ S) *
        freshCharacter omega (S ∩ T) ^ 2 := by ring
    _ = freshCharacter omega (S \ T) * freshCharacter omega (T \ S) := by
      rw [hcommon]
      ring


theorem integral_f_mul_f (m n : ℕ) :
    ∫ omega, f omega m * f omega n ∂μ =
      if Squarefree m ∧ Squarefree n ∧ m = n then 1 else 0 := by
  by_cases hm : Squarefree m
  · by_cases hn : Squarefree n
    · simp only [f, if_pos hm, if_pos hn]
      change (∫ omega,
        freshCharacter omega m.primeFactors *
          freshCharacter omega n.primeFactors ∂μ) = _
      simp_rw [freshCharacter_mul]
      by_cases hmn : m = n
      · subst n
        simp [hm, freshCharacter]
      · have hpf : m.primeFactors ≠ n.primeFactors := by
          intro h
          have hprod : (∏ p ∈ m.primeFactors, p) =
              ∏ p ∈ n.primeFactors, p :=
            congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) h
          exact hmn ((Nat.prod_primeFactors_of_squarefree hm).symm.trans
            (hprod.trans (Nat.prod_primeFactors_of_squarefree hn)))
        rw [if_neg (by tauto)]
        exact integral_freshCharacter_of_nonempty _
          (Finset.symmDiff_nonempty.mpr hpf)
    · rw [if_neg (by tauto)]
      simp_rw [f_eq_zero_of_not_squarefree _ hn]
      simp
  · rw [if_neg (by tauto)]
    simp_rw [f_eq_zero_of_not_squarefree _ hm]
    simp

theorem integrable_f_mul_f (m n : ℕ) :
    Integrable (fun omega : Omega => f omega m * f omega n) μ := by
  apply Integrable.of_bound
    ((measurable_f m).mul (measurable_f n)).aestronglyMeasurable 1
  filter_upwards [] with omega
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  have hm : |f omega m| ≤ 1 := by
    by_cases h : Squarefree m
    · rw [f_eq_prod_primeFactors_of_squarefree omega h, abs_prod]
      simp
    · simp [f, h]
  have hn : |f omega n| ≤ 1 := by
    by_cases h : Squarefree n
    · rw [f_eq_prod_primeFactors_of_squarefree omega h, abs_prod]
      simp
    · simp [f, h]
  nlinarith [abs_nonneg (f omega m), abs_nonneg (f omega n)]


noncomputable def fIntervalSum (omega : Omega) (a L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, f omega (a + k + 1)

theorem partialSum_add_sub (omega : Omega) (a L : ℕ) :
    partialSum omega (a + L) - partialSum omega a =
      fIntervalSum omega a L := by
  unfold partialSum fIntervalSum
  rw [Finset.sum_range_add]
  ring

theorem measurable_fIntervalSum (a L : ℕ) :
    Measurable fun omega : Omega => fIntervalSum omega a L := by
  unfold fIntervalSum
  exact Finset.measurable_fun_sum _ fun k _ => measurable_f _

theorem integrable_fIntervalSum_sq (a L : ℕ) :
    Integrable (fun omega : Omega => fIntervalSum omega a L ^ 2) μ := by
  unfold fIntervalSum
  rw [show (fun omega : Omega =>
      (∑ k ∈ Finset.range L, f omega (a + k + 1)) ^ 2) =
      fun omega =>
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          f omega (a + i + 1) * f omega (a + j + 1) by
    funext omega
    rw [pow_two, Finset.sum_mul_sum]]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_f_mul_f _ _



theorem integral_fIntervalSum_sq (a L : ℕ) :
    ∫ omega, fIntervalSum omega a L ^ 2 ∂μ =
      ∑ k ∈ Finset.range L, if Squarefree (a + k + 1) then 1 else 0 := by
  unfold fIntervalSum
  rw [show (fun omega : Omega =>
      (∑ k ∈ Finset.range L, f omega (a + k + 1)) ^ 2) =
      fun omega =>
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          f omega (a + i + 1) * f omega (a + j + 1) by
    funext omega
    rw [pow_two, Finset.sum_mul_sum],
    integral_finsetSum (Finset.range L)
      (fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_f_mul_f _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum (Finset.range L)
    (fun j _ => integrable_f_mul_f _ _)]
  by_cases hs : Squarefree (a + i + 1)
  · rw [if_pos hs]
    have hdiag :
        (∫ omega, f omega (a + i + 1) * f omega (a + i + 1) ∂μ) = 1 := by
      rw [integral_f_mul_f]
      simp [hs]
    rw [← hdiag]
    apply Finset.sum_eq_single i
    · intro j hj hji
      rw [integral_f_mul_f]
      rw [if_neg]
      rintro ⟨_hsi, _hsj, heq⟩
      apply hji
      omega
    · intro hiNot
      exact (hiNot hi).elim
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro j hj
    rw [integral_f_mul_f]
    simp [hs]

theorem integral_fIntervalSum_sq_le (a L : ℕ) :
    ∫ omega, fIntervalSum omega a L ^ 2 ∂μ ≤ L := by
  rw [integral_fIntervalSum_sq]
  calc
    (∑ k ∈ Finset.range L, if Squarefree (a + k + 1) then 1 else 0) ≤
        ∑ _k ∈ Finset.range L, (1 : ℝ) := by
      gcongr with k hk
      split_ifs <;> norm_num
    _ = L := by simp

theorem abs_f_le_one (omega : Omega) (n : ℕ) : |f omega n| ≤ 1 := by
  by_cases hn : Squarefree n
  · rw [f_eq_prod_primeFactors_of_squarefree omega hn, abs_prod]
    simp
  · simp [f, hn]

theorem abs_fIntervalSum_le (omega : Omega) (a L : ℕ) :
    |fIntervalSum omega a L| ≤ L := by
  unfold fIntervalSum
  calc
    |∑ k ∈ Finset.range L, f omega (a + k + 1)| ≤
        ∑ k ∈ Finset.range L, |f omega (a + k + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range L, (1 : ℝ) := by
      gcongr with k hk
      exact abs_f_le_one omega _
    _ = L := by simp

theorem fIntervalSum_add (omega : Omega) (a L R : ℕ) :
    fIntervalSum omega a (L + R) =
      fIntervalSum omega a L + fIntervalSum omega (a + L) R := by
  unfold fIntervalSum
  rw [Finset.sum_range_add]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro k hk
  congr 2
  omega



noncomputable def fIntervalPrefixMax (omega : Omega) (a L : ℕ) : ℝ :=
  (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one
    fun k => |fIntervalSum omega a k|

theorem fIntervalPrefixMax_nonneg (omega : Omega) (a L : ℕ) :
    0 ≤ fIntervalPrefixMax omega a L := by
  unfold fIntervalPrefixMax
  exact (abs_nonneg (fIntervalSum omega a 0)).trans
    (Finset.le_sup' (f := fun k => |fIntervalSum omega a k|)
      (by simp : 0 ∈ Finset.range (L + 1)))

theorem abs_fIntervalSum_le_prefixMax (omega : Omega) (a : ℕ)
    {k L : ℕ} (hk : k ≤ L) :
    |fIntervalSum omega a k| ≤ fIntervalPrefixMax omega a L := by
  unfold fIntervalPrefixMax
  exact Finset.le_sup' (fun k => |fIntervalSum omega a k|)
    (by simpa [Finset.mem_range] using Nat.lt_succ_of_le hk)

theorem fIntervalPrefixMax_le (omega : Omega) (a L : ℕ) :
    fIntervalPrefixMax omega a L ≤ L := by
  unfold fIntervalPrefixMax
  apply Finset.sup'_le
  intro k hk
  exact (abs_fIntervalSum_le omega a k).trans (by
    exact_mod_cast (Nat.le_of_lt_succ (by simpa using hk) : k ≤ L))

theorem measurable_fIntervalPrefixMax (a L : ℕ) :
    Measurable fun omega : Omega => fIntervalPrefixMax omega a L := by
  unfold fIntervalPrefixMax
  have hmeas : Measurable
      ((Finset.range (L + 1)).sup' Finset.nonempty_range_add_one
        (fun k => fun omega : Omega => |fIntervalSum omega a k|)) := by
    apply Finset.measurable_sup' Finset.nonempty_range_add_one
    intro k hk
    simpa only [Real.norm_eq_abs] using (measurable_fIntervalSum a k).norm
  convert hmeas using 1
  ext omega
  exact (Finset.sup'_apply Finset.nonempty_range_add_one
    (fun k => fun omega : Omega => |fIntervalSum omega a k|) omega).symm

theorem integrable_fIntervalPrefixMax_sq (a L : ℕ) :
    Integrable (fun omega : Omega => fIntervalPrefixMax omega a L ^ 2) μ := by
  refine Integrable.of_bound
    ((measurable_fIntervalPrefixMax a L).pow_const 2).aestronglyMeasurable
    ((L : ℝ) ^ 2) ?_
  filter_upwards [] with omega
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (fIntervalPrefixMax_nonneg omega a L)
    (fIntervalPrefixMax_le omega a L) 2



theorem fIntervalPrefixMax_le_split (omega : Omega) (a L R : ℕ) :
    fIntervalPrefixMax omega a (L + R) ≤
      max (fIntervalPrefixMax omega a L)
        (|fIntervalSum omega a L| + fIntervalPrefixMax omega (a + L) R) := by
  unfold fIntervalPrefixMax
  apply Finset.sup'_le
  intro k hk
  have hkLR : k ≤ L + R := by
    exact Nat.le_of_lt_succ (by simpa using hk)
  by_cases hkL : k ≤ L
  · exact (abs_fIntervalSum_le_prefixMax omega a hkL).trans
      (le_max_left _ _)
  · let r := k - L
    have hkr : k = L + r := by dsimp [r]; omega
    have hr : r ≤ R := by dsimp [r]; omega
    rw [hkr, fIntervalSum_add]
    calc
      |fIntervalSum omega a L + fIntervalSum omega (a + L) r| ≤
          |fIntervalSum omega a L| +
            |fIntervalSum omega (a + L) r| := abs_add_le _ _
      _ ≤ |fIntervalSum omega a L| +
          fIntervalPrefixMax omega (a + L) R :=
        (add_le_add) le_rfl
          (abs_fIntervalSum_le_prefixMax omega (a + L) hr)
      _ ≤ max (fIntervalPrefixMax omega a L)
          (|fIntervalSum omega a L| +
            fIntervalPrefixMax omega (a + L) R) := le_max_right _ _

private theorem max_sq_le_add_sq {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    max x y ^ 2 ≤ x ^ 2 + y ^ 2 := by
  by_cases hxy : x ≤ y
  · rw [max_eq_right hxy]
    nlinarith [sq_nonneg x]
  · rw [max_eq_left (le_of_not_ge hxy)]
    nlinarith [sq_nonneg y]

private theorem add_sq_le_weighted {q x y : ℝ} (hq : 0 < q) :
    (x + y) ^ 2 ≤ (q + 1) * x ^ 2 + (1 + 1 / q) * y ^ 2 := by
  have hmul : q * (x + y) ^ 2 ≤
      q * ((q + 1) * x ^ 2 + (1 + 1 / q) * y ^ 2) := by
    field_simp [hq.ne']
    nlinarith [sq_nonneg (q * x - y)]
  nlinarith [hmul]

theorem fIntervalPrefixMax_sq_le_split_weighted (omega : Omega)
    (a L R : ℕ) {q : ℝ} (hq : 0 < q) :
    fIntervalPrefixMax omega a (L + R) ^ 2 ≤
      fIntervalPrefixMax omega a L ^ 2 +
        (q + 1) * fIntervalSum omega a L ^ 2 +
        (1 + 1 / q) * fIntervalPrefixMax omega (a + L) R ^ 2 := by
  let A := fIntervalPrefixMax omega a L
  let B := fIntervalPrefixMax omega (a + L) R
  let S := fIntervalSum omega a L
  have hA : 0 ≤ A := fIntervalPrefixMax_nonneg omega a L
  have hB : 0 ≤ B := fIntervalPrefixMax_nonneg omega (a + L) R
  have hSB : 0 ≤ |S| + B := add_nonneg (abs_nonneg _) hB
  have hsplit : fIntervalPrefixMax omega a (L + R) ≤
      max A (|S| + B) := fIntervalPrefixMax_le_split omega a L R
  have hsquare : fIntervalPrefixMax omega a (L + R) ^ 2 ≤
      max A (|S| + B) ^ 2 :=
    pow_le_pow_left₀ (fIntervalPrefixMax_nonneg omega a (L + R)) hsplit 2
  calc
    fIntervalPrefixMax omega a (L + R) ^ 2 ≤
        max A (|S| + B) ^ 2 := hsquare
    _ ≤ A ^ 2 + (|S| + B) ^ 2 := max_sq_le_add_sq hA hSB
    _ ≤ A ^ 2 +
        ((q + 1) * |S| ^ 2 + (1 + 1 / q) * B ^ 2) := by
      gcongr
      exact add_sq_le_weighted hq
    _ = fIntervalPrefixMax omega a L ^ 2 +
        (q + 1) * fIntervalSum omega a L ^ 2 +
        (1 + 1 / q) * fIntervalPrefixMax omega (a + L) R ^ 2 := by
      dsimp [A, B, S]
      rw [sq_abs]
      ring

theorem integral_fIntervalPrefixMax_sq_le_length_sq (a L : ℕ) :
    ∫ omega, fIntervalPrefixMax omega a L ^ 2 ∂μ ≤ (L : ℝ) ^ 2 := by
  calc
    (∫ omega, fIntervalPrefixMax omega a L ^ 2 ∂μ) ≤
        ∫ _omega : Omega, (L : ℝ) ^ 2 ∂μ := by
      exact integral_mono
        (integrable_fIntervalPrefixMax_sq a L)
        (integrable_const ((L : ℝ) ^ 2)) fun omega =>
          pow_le_pow_left₀ (fIntervalPrefixMax_nonneg omega a L)
            (fIntervalPrefixMax_le omega a L) 2
    _ = (L : ℝ) ^ 2 := by simp



theorem integral_fIntervalPrefixMax_sq_pow_two_le (a d : ℕ) :
    ∫ omega, fIntervalPrefixMax omega a (2 ^ d) ^ 2 ∂μ ≤
      ((d + 1 : ℕ) : ℝ) ^ 2 * (2 ^ d : ℕ) := by
  induction d generalizing a with
  | zero =>
      simpa using integral_fIntervalPrefixMax_sq_le_length_sq a 1
  | succ d ih =>
      let N : ℕ := 2 ^ d
      let q : ℝ := (d + 1 : ℕ)
      have hq : 0 < q := by positivity
      have hpow : 2 ^ (d + 1) = N + N := by
        dsimp [N]
        rw [pow_succ]
        omega
      rw [hpow]
      have hpoint (omega : Omega) :
          fIntervalPrefixMax omega a (N + N) ^ 2 ≤
            fIntervalPrefixMax omega a N ^ 2 +
              (q + 1) * fIntervalSum omega a N ^ 2 +
              (1 + 1 / q) *
                fIntervalPrefixMax omega (a + N) N ^ 2 :=
        fIntervalPrefixMax_sq_le_split_weighted omega a N N hq
      have hAint := integrable_fIntervalPrefixMax_sq a N
      have hSint := integrable_fIntervalSum_sq a N
      have hBint := integrable_fIntervalPrefixMax_sq (a + N) N
      have hRint : Integrable (fun omega : Omega =>
          fIntervalPrefixMax omega a N ^ 2 +
            (q + 1) * fIntervalSum omega a N ^ 2 +
            (1 + 1 / q) * fIntervalPrefixMax omega (a + N) N ^ 2) μ :=
        (hAint.add (hSint.const_mul _)).add (hBint.const_mul _)
      calc
        (∫ omega, fIntervalPrefixMax omega a (N + N) ^ 2 ∂μ) ≤
            ∫ omega,
              fIntervalPrefixMax omega a N ^ 2 +
                (q + 1) * fIntervalSum omega a N ^ 2 +
                (1 + 1 / q) *
                  fIntervalPrefixMax omega (a + N) N ^ 2 ∂μ := by
          exact integral_mono
            (integrable_fIntervalPrefixMax_sq a (N + N)) hRint hpoint
        _ = (∫ omega, fIntervalPrefixMax omega a N ^ 2 ∂μ) +
              (q + 1) * (∫ omega, fIntervalSum omega a N ^ 2 ∂μ) +
              (1 + 1 / q) *
                (∫ omega, fIntervalPrefixMax omega (a + N) N ^ 2 ∂μ) := by
          calc
            (∫ omega,
                fIntervalPrefixMax omega a N ^ 2 +
                  (q + 1) * fIntervalSum omega a N ^ 2 +
                  (1 + 1 / q) *
                    fIntervalPrefixMax omega (a + N) N ^ 2 ∂μ) =
                (∫ omega,
                  fIntervalPrefixMax omega a N ^ 2 +
                    (q + 1) * fIntervalSum omega a N ^ 2 ∂μ) +
                ∫ omega, (1 + 1 / q) *
                  fIntervalPrefixMax omega (a + N) N ^ 2 ∂μ := by
              exact integral_add
                (hAint.add (hSint.const_mul _)) (hBint.const_mul _)
            _ = ((∫ omega, fIntervalPrefixMax omega a N ^ 2 ∂μ) +
                  ∫ omega, (q + 1) * fIntervalSum omega a N ^ 2 ∂μ) +
                ∫ omega, (1 + 1 / q) *
                  fIntervalPrefixMax omega (a + N) N ^ 2 ∂μ := by
              rw [integral_add hAint (hSint.const_mul _)]
            _ = _ := by rw [integral_const_mul, integral_const_mul]
        _ ≤ q ^ 2 * N + (q + 1) * N +
              (1 + 1 / q) * (q ^ 2 * N) := by
          gcongr
          · simpa [q, N] using ih (a := a)
          · exact integral_fIntervalSum_sq_le a N
          · simpa [q, N] using ih (a := a + N)
        _ ≤ (((d + 1) + 1 : ℕ) : ℝ) ^ 2 *
              ((N : ℝ) + (N : ℝ)) := by
          have hcast : (((d + 1) + 1 : ℕ) : ℝ) =
              ((d + 1 : ℕ) : ℝ) + 1 := by norm_num
          rw [hcast]
          dsimp [q]
          have hd : (0 : ℝ) < (d + 1 : ℕ) := by positivity
          field_simp
          nlinarith [show (0 : ℝ) ≤ N by positivity]
        _ = (((d + 1) + 1 : ℕ) : ℝ) ^ 2 * (N + N : ℕ) := by
          norm_cast

theorem fIntervalPrefixMax_mono_length (omega : Omega) (a : ℕ)
    {L R : ℕ} (hLR : L ≤ R) :
    fIntervalPrefixMax omega a L ≤ fIntervalPrefixMax omega a R := by
  unfold fIntervalPrefixMax
  apply Finset.sup'_le
  intro k hk
  exact Finset.le_sup' (fun k => |fIntervalSum omega a k|) (by
    have hkL : k ≤ L := Nat.le_of_lt_succ (by simpa using hk)
    simpa using Nat.lt_succ_of_le (hkL.trans hLR))

theorem integral_fIntervalPrefixMax_sq_le_of_le_pow_two
    (a L d : ℕ) (hL : L ≤ 2 ^ d) :
    ∫ omega, fIntervalPrefixMax omega a L ^ 2 ∂μ ≤
      ((d + 1 : ℕ) : ℝ) ^ 2 * (2 ^ d : ℕ) := by
  calc
    (∫ omega, fIntervalPrefixMax omega a L ^ 2 ∂μ) ≤
        ∫ omega, fIntervalPrefixMax omega a (2 ^ d) ^ 2 ∂μ := by
      apply integral_mono
        (integrable_fIntervalPrefixMax_sq a L)
        (integrable_fIntervalPrefixMax_sq a (2 ^ d))
      intro omega
      exact pow_le_pow_left₀ (fIntervalPrefixMax_nonneg omega a L)
        (fIntervalPrefixMax_mono_length omega a hL) 2
    _ ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * (2 ^ d : ℕ) :=
      integral_fIntervalPrefixMax_sq_pow_two_le a d


theorem measureReal_fIntervalPrefixMax_ge_le_of_le_pow_two
    (a L d : ℕ) (hL : L ≤ 2 ^ d) {u : ℝ} (hu : 0 < u) :
    μ.real {omega | u ≤ fIntervalPrefixMax omega a L} ≤
      (((d + 1 : ℕ) : ℝ) ^ 2 * (2 ^ d : ℕ)) / u ^ 2 := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ)
    (ae_of_all μ fun omega =>
      sq_nonneg (fIntervalPrefixMax omega a L))
    (integrable_fIntervalPrefixMax_sq a L) (u ^ 2)
  have hset : {omega | u ^ 2 ≤ fIntervalPrefixMax omega a L ^ 2} =
      {omega | u ≤ fIntervalPrefixMax omega a L} := by
    ext omega
    simpa only [Set.mem_setOf_eq] using
      (pow_le_pow_iff_left₀ hu.le
        (fIntervalPrefixMax_nonneg omega a L) (by norm_num : 2 ≠ 0))
  rw [hset] at hmarkov
  apply (le_div_iff₀ (sq_pos_of_pos hu)).2
  simpa only [mul_comm] using
    hmarkov.trans (integral_fIntervalPrefixMax_sq_le_of_le_pow_two a L d hL)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/LargestPrimeDecomposition.lean.
section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520











theorem freshPrimes_succ_right {a b : ℕ} (hab : a ≤ b) :
    freshPrimes a (b + 1) =
      if (b + 1).Prime then insert (b + 1) (freshPrimes a b)
      else freshPrimes a b := by
  classical
  split_ifs with hprime
  · ext p
    simp only [mem_freshPrimes, mem_insert]
    constructor
    · rintro ⟨hp, hap, hpb⟩
      by_cases heq : p = b + 1
      · exact Or.inl heq
      · exact Or.inr ⟨hp, hap, by omega⟩
    · rintro (rfl | ⟨hp, hap, hpb⟩)
      · exact ⟨hprime, by omega, le_rfl⟩
      · exact ⟨hp, hap, hpb.trans (Nat.le_succ b)⟩
  · ext p
    simp only [mem_freshPrimes]
    constructor
    · rintro ⟨hp, hap, hpb⟩
      exact ⟨hp, hap, by
        by_contra hle
        have : p = b + 1 := by omega
        exact hprime (this ▸ hp)⟩
    · rintro ⟨hp, hap, hpb⟩
      exact ⟨hp, hap, hpb.trans (Nat.le_succ b)⟩



theorem Ψ_eq_Ψ_add_freshPrimeSum (omega : Omega) (z : ℕ) {a b : ℕ}
    (hab : a ≤ b) :
    Ψ omega z b = Ψ omega z a +
      ∑ p ∈ freshPrimes a b, ε omega p * Ψ' omega (z / p) p := by
  classical
  induction b, hab using Nat.le_induction with
  | base =>
      have hempty : freshPrimes a a = ∅ := by
        ext p
        simp [mem_freshPrimes]
      simp [hempty]
  | @succ b hab ih =>
      have hpos : 0 < b + 1 := Nat.succ_pos b
      rw [Ψ_recurrence omega z hpos]
      simp only [Nat.add_sub_cancel]
      rw [ih, freshPrimes_succ_right hab]
      by_cases hprime : (b + 1).Prime
      · rw [if_pos hprime, if_pos hprime]
        have hnotmem : b + 1 ∉ freshPrimes a b := by
          simp [mem_freshPrimes]
        rw [sum_insert hnotmem]
        rw [Ψ'_eq_Ψ_pred omega (z / (b + 1)) hpos]
        simp only [Nat.add_sub_cancel]
        ring
      · rw [if_neg hprime, if_neg hprime]
        ring



theorem partialSum_eq_Ψ_self (omega : Omega) (N : ℕ) :
    partialSum omega N = Ψ omega N N := by
  classical
  have hsmooth : Nat.smoothNumbersUpTo N (N + 1) =
      (Finset.range N).image Nat.succ := by
    ext n
    rw [Nat.mem_smoothNumbersUpTo]
    constructor
    · rintro ⟨hnN, hsmooth⟩
      have hn0 : 0 < n := Nat.pos_of_ne_zero
        (Nat.ne_zero_of_mem_smoothNumbers hsmooth)
      rw [Finset.mem_image]
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro hn
      rw [Finset.mem_image] at hn
      rcases hn with ⟨k, hk, rfl⟩
      have hklt : k < N := Finset.mem_range.mp hk
      exact ⟨by omega,
        Nat.mem_smoothNumbers_of_lt (Nat.succ_pos k) (by omega)⟩
  unfold partialSum Ψ
  rw [hsmooth, Finset.sum_image]
  exact Nat.succ_injective.injOn


noncomputable def largestPrimeMain
    (omega : Omega) (x a b : ℕ) : ℝ :=
  ∑ p ∈ freshPrimes a b, ε omega p * Ψ' omega (x / p) p



noncomputable def largestPrimeQuadraticVariation
    (omega : Omega) (x a b : ℕ) : ℝ :=
  ∑ p ∈ freshPrimes a b, |Ψ' omega (x / p) p| ^ 2

theorem largestPrimeQuadraticVariation_nonneg
    (omega : Omega) (x a b : ℕ) :
    0 ≤ largestPrimeQuadraticVariation omega x a b := by
  unfold largestPrimeQuadraticVariation
  apply Finset.sum_nonneg
  intro p _hp
  exact sq_nonneg _



theorem partialSum_largestPrimeDecomposition (omega : Omega) (x y₀ : ℕ)
    (hy : y₀ ≤ x) :
    partialSum omega x = Ψ omega x y₀ +
      ∑ p ∈ freshPrimes y₀ x,
        ε omega p * Ψ' omega (x / p) p := by
  rw [partialSum_eq_Ψ_self]
  exact Ψ_eq_Ψ_add_freshPrimeSum omega x hy


theorem partialSum_eq_smooth_add_largestPrimeMain
    (omega : Omega) (x y₀ : ℕ) (hy : y₀ ≤ x) :
    partialSum omega x =
      Ψ omega x y₀ + largestPrimeMain omega x y₀ x := by
  simpa only [largestPrimeMain] using
    partialSum_largestPrimeDecomposition omega x y₀ hy

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceSliceCoordinate.lean.
section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144




theorem candidate_integral_coordinate_resonanceSlice_le
    {n : ℕ} (j : Fin (n + 1)) {a ε K : ℝ}
    (ha : a ≠ 0) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (b : (Fin n → ℝ) → ℝ) (hb : Measurable b) (m : ℤ)
    (lower upper : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℝ → ℝ)
    (hw : Measurable (w j))
    (hwi : ∀ i, IntegrableOn (w i) (Icc (lower i) (upper i)))
    (hwn : ∀ i x, x ∈ Icc (lower i) (upper i) → 0 ≤ w i x)
    (hwb : ∀ x ∈ Icc (lower j) (upper j), w j x ≤ K) :
    (∫ x, {x : Fin (n + 1) → ℝ | |a * x j + b (j.removeNth x) - (m : ℝ)| ≤ ε}.indicator
      (fun x => ∏ i, w i (x i)) x
        ∂Measure.pi (fun i => volume.restrict (Icc (lower i) (upper i)))) ≤
      ((2 * ε / |a|) * K) *
        ∏ i : Fin n, ∫ x in Icc (lower (j.succAbove i)) (upper (j.succAbove i)),
          w (j.succAbove i) x := by
  classical
  let μ : Fin (n + 1) → Measure ℝ := fun i => volume.restrict (Icc (lower i) (upper i))
  let ν : Measure (Fin n → ℝ) := Measure.pi fun i => μ (j.succAbove i)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  let F : (Fin (n + 1) → ℝ) → ℝ :=
    {x | |a * x j + b (j.removeNth x) - (m : ℝ)| ≤ ε}.indicator (fun x => ∏ i, w i (x i))
  have hp : MeasurePreserving e (Measure.pi μ) ((μ j).prod ν) :=
    measurePreserving_piFinSuccAbove μ j
  have heq : (fun z => F (e.symm z)) =
      (candidateAffineResonanceGraph a b m ε).indicator
        (fun z => w j z.1 * ∏ i : Fin n, w (j.succAbove i) (z.2 i)) := by
    funext z
    have hins : e.symm z = j.insertNth z.1 z.2 := rfl
    have hprod : (∏ i, w i (e.symm z i)) =
        w j z.1 * ∏ i : Fin n, w (j.succAbove i) (z.2 i) := by
      rw [Fin.prod_univ_succAbove _ j]
      simp [hins]
    by_cases hz : |a * z.1 + b z.2 - (m : ℝ)| ≤ ε
    · have hleft : e.symm z ∈ {x : Fin (n + 1) → ℝ |
          |a * x j + b (j.removeNth x) - (m : ℝ)| ≤ ε} := by simpa [hins] using hz
      have hright : z ∈ candidateAffineResonanceGraph a b m ε := hz
      change _ = (candidateAffineResonanceGraph a b m ε).indicator _ z
      rw [Set.indicator_of_mem hright]
      exact (Set.indicator_of_mem hleft _).trans hprod
    · have hleft : e.symm z ∉ {x : Fin (n + 1) → ℝ |
          |a * x j + b (j.removeNth x) - (m : ℝ)| ≤ ε} := by simpa [hins] using hz
      have hright : z ∉ candidateAffineResonanceGraph a b m ε := hz
      change _ = (candidateAffineResonanceGraph a b m ε).indicator _ z
      rw [Set.indicator_of_notMem hright]
      exact Set.indicator_of_notMem hleft _
  let V : (Fin n → ℝ) → ℝ := fun z => ∏ i, w (j.succAbove i) (z i)
  have hiV : Integrable V ν := Integrable.fintype_prod (fun i => hwi (j.succAbove i))
  have hnV : ∀ᵐ z ∂ν, 0 ≤ V z := by
    have hall : ∀ᵐ z ∂ν, ∀ i : Fin n,
        z i ∈ Icc (lower (j.succAbove i)) (upper (j.succAbove i)) := by
      apply (ae_all_iff).mpr
      intro i
      exact (Measure.tendsto_eval_ae_ae (μ := fun i : Fin n => μ (j.succAbove i))).eventually
        (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hall] with z hz
    exact Finset.prod_nonneg (fun i _ => hwn (j.succAbove i) (z i) (hz i))
  have h := candidate_integral_product_resonanceSlice_le ν ha hε hK b hb m (w j) hw
    (hwn j) hwb V hiV hnV
  change (∫ x, F x ∂Measure.pi μ) ≤ _
  rw [← hp.symm.integral_comp' F, heq]
  convert h using 1
  unfold V ν
  rw [integral_fintype_prod_eq_prod]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/Model.lean.
section

open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem1144






abbrev Omega := ℕ → Bool






noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false +
    (1 / 2 : ℝ≥0∞) • Measure.dirac true


instance coin_isProbabilityMeasure : IsProbabilityMeasure coin where
  measure_univ := by
    simp [coin, ENNReal.inv_two_add_inv_two]


noncomputable def mu : Measure Omega :=
  Measure.infinitePi fun _ : ℕ => coin


instance mu_isProbabilityMeasure : IsProbabilityMeasure mu := by
  dsimp [mu]
  infer_instance


theorem iIndepFun_coordinates :
    iIndepFun (fun p (omega : Omega) => omega p) mu := by
  simpa [mu] using
    (iIndepFun_infinitePi
      (P := fun _ : ℕ => coin)
      (X := fun _ : ℕ => id)
      (by fun_prop))


theorem map_eval_mu (p : ℕ) :
    mu.map (fun omega : Omega => omega p) = coin := by
  simpa [mu] using
    (Measure.infinitePi_map_eval (fun _ : ℕ => coin) p)


def eps (omega : Omega) (p : ℕ) : ℝ :=
  if omega p then 1 else -1


noncomputable def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1


theorem eps_eq_boolSign (omega : Omega) (p : ℕ) :
    eps omega p = boolSign (omega p) := rfl


theorem integrable_boolSign_pow (k : ℕ) :
    Integrable (fun b : Bool => boolSign b ^ k) coin := by
  refine
    Integrable.of_bound
      (by
        exact
          (measurable_of_finite fun b : Bool => boolSign b ^ k).aestronglyMeasurable)
      1 ?_
  exact ae_of_all _ fun b => by
    cases b <;> simp [boolSign]


theorem integral_boolSign_pow (k : ℕ) :
    ∫ b : Bool, boolSign b ^ k ∂coin = if Even k then 1 else 0 := by
  rw [integral_fintype (integrable_boolSign_pow k)]
  by_cases hk : Even k
  · rw [if_pos hk]
    simp [boolSign, coin, measureReal_def, ENNReal.toReal_inv, hk.neg_one_pow]
    norm_num
  · rw [if_neg hk]
    have hok : Odd k := Nat.not_even_iff_odd.mp hk
    simp [boolSign, coin, measureReal_def, ENNReal.toReal_inv, hok.neg_one_pow]


theorem integral_boolSign :
    ∫ b : Bool, boolSign b ∂coin = 0 := by
  simpa using integral_boolSign_pow 1


theorem measurable_eps (p : ℕ) :
    Measurable fun omega : Omega => eps omega p := by
  exact
    (measurable_of_finite boolSign).comp
      (measurable_pi_apply p)


@[simp] theorem eps_mul_self (omega : Omega) (p : ℕ) :
    eps omega p * eps omega p = 1 := by
  unfold eps
  by_cases h : omega p <;> simp [h]


@[simp] theorem eps_sq (omega : Omega) (p : ℕ) :
    eps omega p ^ 2 = 1 := by
  rw [pow_two, eps_mul_self]


noncomputable def sfKernel (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => n.factorization p % 2 = 1






noncomputable def f (omega : Omega) (n : ℕ) : ℝ :=
  ∏ p ∈ sfKernel n, eps omega p


theorem measurable_f (n : ℕ) :
    Measurable fun omega : Omega => f omega n := by
  unfold f
  exact Finset.measurable_prod _ fun p _ => measurable_eps p


@[simp] theorem f_one (omega : Omega) : f omega 1 = 1 := by
  simp [f, sfKernel]


@[simp] theorem f_mul_self (omega : Omega) (n : ℕ) :
    f omega n * f omega n = 1 := by
  rw [f, ← Finset.prod_mul_distrib]
  simp


@[simp] theorem f_sq (omega : Omega) (n : ℕ) :
    f omega n ^ 2 = 1 := by
  rw [pow_two, f_mul_self]


@[simp] theorem abs_f (omega : Omega) (n : ℕ) :
    |f omega n| = 1 := by
  rw [← Real.norm_eq_abs]
  rw [f, norm_prod]
  apply Finset.prod_eq_one
  intro p hp
  unfold eps
  by_cases h : omega p <;> simp [h]

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSlepianColumns.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Erdos.Problem1144

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


def candidateGaussianColumns {n : ℕ} (a : Fin n → E) (x : Fin n → ℝ) : E :=
  ∑ i, x i • a i

theorem candidate_continuous_gaussianColumns {n : ℕ} (a : Fin n → E) :
    Continuous (candidateGaussianColumns a) := by
  unfold candidateGaussianColumns
  fun_prop


theorem candidate_hasDerivAt_splitCoordinate {n : ℕ} (i j : Fin (n + 1))
    (t : ℝ) (y : Fin n → ℝ) : HasDerivAt
    (fun s => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      (s, y) j) (if j = i then 1 else 0) t := by
  classical
  by_cases h : j = i
  · subst j
    convert hasDerivAt_id t using 1 <;> (first | rfl | simp <;> rfl)
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
    subst j
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using hasDerivAt_const t (y k)



theorem candidate_hasDerivAt_gaussianColumns_split {n : ℕ}
    (a : Fin (n + 1) → E) (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    HasDerivAt (fun s => candidateGaussianColumns a
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (s, y)))
      (a i) t := by
  classical
  have h := HasDerivAt.sum (u := Finset.univ)
    (fun j _ => (candidate_hasDerivAt_splitCoordinate i j t y).smul_const (a j))
  convert h using 1
  · ext s; simp [candidateGaussianColumns]
  · simp


abbrev candidateGaussianHessian (f : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x


theorem candidate_gaussianHessian_norm_le {f : E → ℝ} {C : ℝ}
    (hC : ∀ x, ‖candidateGaussianHessian f x‖ ≤ C) (x v w : E) :
    ‖candidateGaussianHessian f x v w‖ ≤ C * ‖v‖ * ‖w‖ := by
  calc
    _ ≤ ‖candidateGaussianHessian f x v‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖candidateGaussianHessian f x‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ C * ‖v‖ * ‖w‖ := by gcongr; exact hC x



theorem candidate_gaussianColumns_directional_deriv {n : ℕ}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : Fin (n + 1) → E)
    (h : E) (c : ℝ) (i : Fin (n + 1)) : CandidateHasCoordinateDeriv i
    (fun x => fderiv ℝ f (h + c • candidateGaussianColumns a x) (a i))
    (fun x => c * candidateGaussianHessian f
      (h + c • candidateGaussianColumns a x) (a i) (a i)) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  intro t y
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let x := h + c • candidateGaussianColumns a (e.symm (t, y))
  have hx : HasDerivAt (fun s => h + c • candidateGaussianColumns a (e.symm (s, y)))
      (c • a i) t := by
    convert (hasDerivAt_const t h).add
      ((candidate_hasDerivAt_gaussianColumns_split a i t y).const_smul c) using 1
    simp only [zero_add]
  have hD := (hd.differentiable (by norm_num) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (a i) x)
  have hh := hD.comp_hasDerivAt t hx
  convert hh using 1 <;>
    simp [e, x, candidateGaussianHessian, ContinuousLinearMap.flip_apply, map_smul, Function.comp_def]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]



theorem candidate_gaussianColumns_integration_by_parts {n m : ℕ}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {C₁ C₂ : ℝ}
    (hC₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (hC₂ : ∀ x, ‖candidateGaussianHessian f x‖ ≤ C₂)
    (a : Fin (n + 1) → E) (b : Fin m → E) (c d : ℝ) (i : Fin (n + 1)) :
    (∫ z, z.1 i * fderiv ℝ f
        (d • candidateGaussianColumns b z.2 + c • candidateGaussianColumns a z.1) (a i)
      ∂((candidatePiGaussian (n + 1)).prod (candidatePiGaussian m))) =
    c * ∫ z, candidateGaussianHessian f
        (d • candidateGaussianColumns b z.2 + c • candidateGaussianColumns a z.1) (a i) (a i)
      ∂((candidatePiGaussian (n + 1)).prod (candidatePiGaussian m)) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : Continuous (candidateGaussianHessian f) :=
    (show ContDiff ℝ 0 (candidateGaussianHessian f) from hd.fderiv_right (by norm_num)).continuous
  let F := fun z : (Fin (n + 1) → ℝ) × (Fin m → ℝ) =>
    fderiv ℝ f (d • candidateGaussianColumns b z.2 + c • candidateGaussianColumns a z.1) (a i)
  let D := fun z : (Fin (n + 1) → ℝ) × (Fin m → ℝ) =>
    c * candidateGaussianHessian f
      (d • candidateGaussianColumns b z.2 + c • candidateGaussianColumns a z.1) (a i) (a i)
  have hlin : Continuous (fun z : (Fin (n + 1) → ℝ) × (Fin m → ℝ) ↦
      d • candidateGaussianColumns b z.2 + c • candidateGaussianColumns a z.1) :=
    (continuous_const.smul ((candidate_continuous_gaussianColumns b).comp continuous_snd)).add
      (continuous_const.smul ((candidate_continuous_gaussianColumns a).comp continuous_fst))
  have hF : Continuous F := (hd.continuous.comp hlin).clm_apply continuous_const
  have hD : Continuous D := continuous_const.mul
      (((hdd.comp hlin).clm_apply continuous_const).clm_apply continuous_const)
  have hFB : ∀ z, ‖F z‖ ≤ C₁ * ‖a i‖ := by
    intro z
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _))
  have hDB : ∀ z, ‖D z‖ ≤ |c| * (C₂ * ‖a i‖ * ‖a i‖) := by
    intro z
    dsimp [D]
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (candidate_gaussianHessian_norm_le hC₂ _ _ _) (abs_nonneg _)
  have hi : Integrable (fun z : (Fin (n + 1) → ℝ) × (Fin m → ℝ) => z.1 i)
      ((candidatePiGaussian (n + 1)).prod (candidatePiGaussian m)) :=
    (candidate_integrable_gaussian_coordinate i).comp_fst _
  have h := candidate_piGaussian_prod_integration_by_parts i
    (fun y => candidate_gaussianColumns_directional_deriv hf a
      (d • candidateGaussianColumns b y) c i)
    hF.measurable hD.measurable
    (fun x y => hFB (x, y)) (fun x y => hDB (x, y))
    (hi.mul_bdd hF.aestronglyMeasurable (ae_of_all _ hFB))
    (Integrable.of_bound hD.aestronglyMeasurable _ (ae_of_all _ hDB))
  simpa [F, D, integral_const_mul] using h

end

end Erdos.Problem1144

end
