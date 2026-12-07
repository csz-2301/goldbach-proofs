import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.Sentence

open Fol bSet
open scoped Flypitch

namespace Flypitch.Erdos501

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]



namespace Sem


def lt (ltR x y : bSet β) : β := mem (pair x y) ltR


def le (ltR x y : bSet β) : β := lt ltR x y ⊔ bv_eq x y


def app (f x y : bSet β) : β := mem (pair x y) f


def app2 (op x y z : bSet β) : β := mem (pair (pair x y) z) op


def isFun (dom cod f : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x dom) (⨆ y : bSet β, mem y cod ⊓
    (app f x y ⊓ ⨅ y' : bSet β, imp (app f x y') (bv_eq y' y)))


def isOp2 (R op : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (⨅ y : bSet β, imp (mem y R) (⨆ z : bSet β, mem z R ⊓
    (app2 op x y z ⊓ ⨅ z' : bSet β, imp (app2 op x y z') (bv_eq z' z))))


def succ (n m : bSet β) : β :=
  ⨅ z : bSet β, bihimp (mem z m) (mem z n ⊔ bv_eq z n)




def assoc (R op : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (⨅ y : bSet β, imp (mem y R) (⨅ z : bSet β, imp (mem z R) (
    ⨅ u : bSet β, ⨅ v : bSet β, ⨅ w : bSet β, ⨅ w' : bSet β,
      imp (app2 op x y u) (imp (app2 op u z v) (imp (app2 op y z w)
        (imp (app2 op x w w') (bv_eq v w')))))))


def comm (R op : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (⨅ y : bSet β, imp (mem y R) (⨅ u : bSet β,
    imp (app2 op x y u) (app2 op y x u)))


def ident (R op e : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (app2 op x e x)


def addInv (R plus zero : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (⨆ y : bSet β, mem y R ⊓ app2 plus x y zero)


def mulInv (R times zero one : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R)
    (imp ((bv_eq x zero)ᶜ) (⨆ y : bSet β, mem y R ⊓ app2 times x y one))


def distrib (R plus times : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (⨅ y : bSet β, imp (mem y R) (⨅ z : bSet β, imp (mem z R) (
    ⨅ u : bSet β, ⨅ v : bSet β, ⨅ w : bSet β, ⨅ t : bSet β, ⨅ t' : bSet β,
      imp (app2 plus y z u) (imp (app2 times x u v) (imp (app2 times x y w)
        (imp (app2 times x z t) (imp (app2 plus w t t') (bv_eq v t'))))))))


def irrefl (R ltR : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) ((lt ltR x x)ᶜ)


def trans (R ltR : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (⨅ y : bSet β, imp (mem y R) (⨅ z : bSet β, imp (mem z R)
    (imp (lt ltR x y) (imp (lt ltR y z) (lt ltR x z)))))


def total (R ltR : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (⨅ y : bSet β, imp (mem y R)
    (lt ltR x y ⊔ (bv_eq x y ⊔ lt ltR y x)))


def addCompat (R plus ltR : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (⨅ y : bSet β, imp (mem y R) (⨅ z : bSet β, imp (mem z R) (
    ⨅ u : bSet β, ⨅ v : bSet β,
      imp (lt ltR x y) (imp (app2 plus x z u) (imp (app2 plus y z v) (lt ltR u v))))))


def mulPos (R times ltR zero : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x R) (⨅ y : bSet β, imp (mem y R) (⨅ u : bSet β,
    imp (lt ltR zero x) (imp (lt ltR zero y) (imp (app2 times x y u) (lt ltR zero u)))))


def complete (R ltR : bSet β) : β :=
  ⨅ S : bSet β, imp (mem S (bv_powerset R))
    (imp ((bv_eq S bSet.empty)ᶜ)
      (imp (⨆ b : bSet β, mem b R ⊓ ⨅ s : bSet β, imp (mem s S) (le ltR s b))
        (⨆ u : bSet β, mem u R ⊓
          ((⨅ s : bSet β, imp (mem s S) (le ltR s u)) ⊓
            ⨅ v : bSet β, imp (mem v R)
              (imp (⨅ s : bSet β, imp (mem s S) (le ltR s v)) (le ltR u v))))))



def completeOrderedField (R plus times ltR zero one : bSet β) : β :=
  isOp2 R plus ⊓
  (isOp2 R times ⊓
  (mem zero R ⊓
  (mem one R ⊓
  (assoc R plus ⊓
  (comm R plus ⊓
  (ident R plus zero ⊓
  (addInv R plus zero ⊓
  (assoc R times ⊓
  (comm R times ⊓
  (ident R times one ⊓
  (mulInv R times zero one ⊓
  ((bv_eq zero one)ᶜ ⊓
  (distrib R plus times ⊓
  (irrefl R ltR ⊓
  (trans R ltR ⊓
  (total R ltR ⊓
  (addCompat R plus ltR ⊓
  (mulPos R times ltR zero ⊓
  complete R ltR))))))))))))))))))




def bounded (R ltR S : bSet β) : β :=
  ⨆ m₁ : bSet β, mem m₁ R ⊓ ⨆ m₂ : bSet β, mem m₂ R ⊓
    ⨅ y : bSet β, imp (mem y S) (lt ltR m₁ y ⊓ lt ltR y m₂)


def nondegenerate (ltR a b : bSet β) : β :=
  ⨅ n : bSet β, imp (mem n bSet.omega) (⨅ u : bSet β, ⨅ v : bSet β,
    imp (app a n u) (imp (app b n v) (lt ltR u v)))


def covers (ltR S a b : bSet β) : β :=
  ⨅ y : bSet β, imp (mem y S) (⨆ n : bSet β, mem n bSet.omega ⊓ ⨆ u : bSet β, ⨆ v : bSet β,
    app a n u ⊓ (app b n v ⊓ (lt ltR u y ⊓ lt ltR y v)))


def partialSums (plus a b s : bSet β) : β :=
  ⨅ n : bSet β, imp (mem n bSet.omega) (⨅ m : bSet β, imp (succ n m) (
    ⨅ u : bSet β, ⨅ v : bSet β, ⨅ w : bSet β, ⨅ w' : bSet β, ⨅ t : bSet β, ⨅ t' : bSet β,
      imp (app a n u) (imp (app b n v) (imp (app s n w) (imp (app s m w')
        (imp (app2 plus w' u t) (imp (app2 plus w v t') (bv_eq t t'))))))))


def sumsBounded (R ltR one s : bSet β) : β :=
  ⨆ r : bSet β, mem r R ⊓ (lt ltR r one ⊓
    ⨅ n : bSet β, imp (mem n bSet.omega) (⨅ w : bSet β, imp (app s n w) (le ltR w r)))


def outerMeasureLtOne (R plus ltR zero one S : bSet β) : β :=
  ⨆ a : bSet β, ⨆ b : bSet β, ⨆ s : bSet β,
    isFun bSet.omega R a ⊓
    (isFun bSet.omega R b ⊓
    (isFun bSet.omega R s ⊓
    (nondegenerate ltR a b ⊓
    (covers ltR S a b ⊓
    (app s bSet.empty zero ⊓
    (partialSums plus a b s ⊓
    sumsBounded R ltR one s))))))


def infinite (X : bSet β) : β :=
  ⨆ f : bSet β, isFun bSet.omega X f ⊓
    ⨅ n : bSet β, imp (mem n bSet.omega) (⨅ m : bSet β, imp (mem m bSet.omega)
      (⨅ u : bSet β, imp (app f n u) (imp (app f m u) (bv_eq n m))))


def independent (A X : bSet β) : β :=
  ⨅ x : bSet β, imp (mem x X) (⨅ y : bSet β, imp (mem y X)
    (imp ((bv_eq x y)ᶜ) (⨅ Ay : bSet β, imp (app A y Ay) ((mem x Ay)ᶜ))))




def erdosProperty (R plus ltR zero one : bSet β) : β :=
  ⨅ A : bSet β, imp (isFun R (bv_powerset R) A)
    (imp (⨅ x : bSet β, imp (mem x R) (⨅ Ax : bSet β, imp (app A x Ax)
        (bounded R ltR Ax ⊓ outerMeasureLtOne R plus ltR zero one Ax)))
      (⨆ X : bSet β, mem X (bv_powerset R) ⊓ (infinite X ⊓ independent A X)))


def erdos501 : β :=
  ⨅ R : bSet β, ⨅ plus : bSet β, ⨅ times : bSet β, ⨅ ltR : bSet β, ⨅ zero : bSet β,
    ⨅ one : bSet β,
      imp (completeOrderedField R plus times ltR zero one) (erdosProperty R plus ltR zero one)



def erdos501_ex : β :=
  ⨆ R : bSet β, ⨆ plus : bSet β, ⨆ times : bSet β, ⨆ ltR : bSet β, ⨆ zero : bSet β,
    ⨆ one : bSet β,
      completeOrderedField R plus times ltR zero one ⊓ erdosProperty R plus ltR zero one

end Sem





theorem realize_Erdos501_f : Fol.boolean_realize_sentence (V β) Erdos501_f = (Sem.erdos501 : β) := by
  simp only [Erdos501_f, toSentence, allF, exF, allIn, exIn, andF, orF, impF, iffF, notF, memF,
    eqF, varT, powT, pairT, omT, empT, ltF, leF, appF, app2F, isFunF, isOp2F, succF, andsF,
    CompleteOrderedFieldF, ErdosPropertyF, BoundedF, OuterMeasureLtOneF, InfiniteF, IndependentF,
    boolean_realize_sentence, boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_not, boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair', boolean_realize_bounded_term_Powerset',
    boolean_realize_bounded_term_omega', boolean_realize_bounded_term_emptyset',
    boolean_realize_bounded_term, DVec.nth, V_forall, V_exists, V_eq,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, reduceDIte]
  simp only [Sem.erdos501, Sem.completeOrderedField, Sem.erdosProperty, Sem.isOp2, Sem.isFun,
    Sem.assoc, Sem.comm, Sem.ident, Sem.addInv, Sem.mulInv, Sem.distrib, Sem.irrefl, Sem.trans,
    Sem.total, Sem.addCompat, Sem.mulPos, Sem.complete, Sem.bounded, Sem.outerMeasureLtOne,
    Sem.nondegenerate, Sem.covers, Sem.partialSums, Sem.sumsBounded, Sem.infinite,
    Sem.independent, Sem.succ, Sem.lt, Sem.le, Sem.app, Sem.app2]
  rfl




theorem forced_Erdos501_f_iff {Γ : β} :
    (Fol.forced_in Γ (V β) Erdos501_f) ↔
      ∀ R plus times ltR zero one : bSet β,
        Γ ⊓ Sem.completeOrderedField R plus times ltR zero one ≤
          Sem.erdosProperty R plus ltR zero one := by
  change Γ ≤ Fol.boolean_realize_sentence (V β) Erdos501_f ↔ _
  rw [realize_Erdos501_f]
  simp only [Sem.erdos501, le_iInf_iff, deduction_simp]


theorem realize_Erdos501_ex_f : Fol.boolean_realize_sentence (V β) Erdos501_ex_f = (Sem.erdos501_ex : β) := by
  simp only [Erdos501_ex_f, toSentence, allF, exF, allIn, exIn, andF, orF, impF, iffF, notF, memF,
    eqF, varT, powT, pairT, omT, empT, ltF, leF, appF, app2F, isFunF, isOp2F, succF, andsF,
    CompleteOrderedFieldF, ErdosPropertyF, BoundedF, OuterMeasureLtOneF, InfiniteF, IndependentF,
    boolean_realize_sentence, boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_not, boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair', boolean_realize_bounded_term_Powerset',
    boolean_realize_bounded_term_omega', boolean_realize_bounded_term_emptyset',
    boolean_realize_bounded_term, DVec.nth, V_forall, V_exists, V_eq,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, reduceDIte]
  simp only [Sem.erdos501_ex, Sem.completeOrderedField, Sem.erdosProperty, Sem.isOp2, Sem.isFun,
    Sem.assoc, Sem.comm, Sem.ident, Sem.addInv, Sem.mulInv, Sem.distrib, Sem.irrefl, Sem.trans,
    Sem.total, Sem.addCompat, Sem.mulPos, Sem.complete, Sem.bounded, Sem.outerMeasureLtOne,
    Sem.nondegenerate, Sem.covers, Sem.partialSums, Sem.sumsBounded, Sem.infinite,
    Sem.independent, Sem.succ, Sem.lt, Sem.le, Sem.app, Sem.app2]
  rfl


theorem forced_Erdos501_ex_f_iff {Γ : β} : (Fol.forced_in Γ (V β) Erdos501_ex_f) ↔ Γ ≤ Sem.erdos501_ex := by
  change Γ ≤ Fol.boolean_realize_sentence (V β) Erdos501_ex_f ↔ _
  rw [realize_Erdos501_ex_f]



theorem forced_Erdos501_ex_f_of {Γ : β} (R plus times ltR zero one : bSet β)
    (h : Γ ≤ Sem.completeOrderedField R plus times ltR zero one ⊓
      Sem.erdosProperty R plus ltR zero one) :
    Fol.forced_in Γ (V β) Erdos501_ex_f := by
  rw [forced_Erdos501_ex_f_iff, Sem.erdos501_ex]
  exact le_iSup_of_le R (le_iSup_of_le plus (le_iSup_of_le times (le_iSup_of_le ltR
    (le_iSup_of_le zero (le_iSup_of_le one h)))))

end Flypitch.Erdos501
