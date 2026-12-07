import Mathlib
import Conjectures.Erdos.P501V2.Erdos501.FOL.Statement
import Conjectures.Erdos.P501V2.Erdos501.FOL.Independence
import Conjectures.Erdos.P501V2.Erdos501.Closed

open scoped Classical
open FirstOrder FirstOrder.Language MeasureTheory
open scoped FirstOrder

namespace Desk501

abbrev L : FirstOrder.Language.{0,0} := ⟨(fun n => match n with | 0 => Bool | 1 => Bool | 2 => Unit | _ => Empty),
  (fun n => match n with | 2 => Unit | _ => Empty)⟩

abbrev Fm : Type := ∀ n : ℕ, L.BoundedFormula Empty n

abbrev Tm : Type := ∀ n : ℕ, L.Term (Empty ⊕ Fin n)

noncomputable def varT (ℓ : ℕ) : Tm :=
  letI := Classical.propDecidable;
  fun n => if h : ℓ < n then Term.var (Sum.inr ⟨ℓ, h⟩) else Term.func (false : L.Functions 0) Fin.elim0

noncomputable def empT : Tm := fun _ => Term.func (false : L.Functions 0) Fin.elim0

noncomputable def omT : Tm := fun _ => Term.func (true : L.Functions 0) Fin.elim0

noncomputable def powT (t : Tm) : Tm := fun n => Term.func (false : L.Functions 1) ![t n]

noncomputable def unionT (t : Tm) : Tm := fun n => Term.func (true : L.Functions 1) ![t n]

noncomputable def pairT (s t : Tm) : Tm := fun n => Term.func (Unit.unit : L.Functions 2) ![s n, t n]

noncomputable def memF (s t : Tm) : Fm := fun n => Relations.boundedFormula₂ (Unit.unit : L.Relations 2) (s n) (t n)

noncomputable def eqF (s t : Tm) : Fm := fun n => Term.bdEqual (s n) (t n)

noncomputable def andF (φ ψ : Fm) : Fm := fun n => φ n ⊓ ψ n

noncomputable def orF (φ ψ : Fm) : Fm := fun n => φ n ⊔ ψ n

noncomputable def impF (φ ψ : Fm) : Fm := fun n => (φ n).imp (ψ n)

noncomputable def iffF (φ ψ : Fm) : Fm := fun n => (φ n).iff (ψ n)

noncomputable def notF (φ : Fm) : Fm := fun n => (φ n).not

noncomputable def allF (φ : ℕ → Fm) : Fm := fun n => (φ n (n + 1)).all

noncomputable def exF (φ : ℕ → Fm) : Fm := fun n => (φ n (n + 1)).ex

noncomputable def allIn (t : Tm) (φ : ℕ → Fm) : Fm := allF fun x => impF (memF (varT x) t) (φ x)

noncomputable def exIn (t : Tm) (φ : ℕ → Fm) : Fm := exF fun x => andF (memF (varT x) t) (φ x)

noncomputable def andsF : List Fm → Fm
  | [] => notF (fun _ => ⊥)
  | [φ] => φ
  | φ :: φs => andF φ (andsF φs)

noncomputable def toSentence (φ : Fm) : L.Sentence := φ 0

noncomputable def subsetF (s t : Tm) : Fm := allF fun z => impF (memF (varT z) s) (memF (varT z) t)

noncomputable def axiomOfEmptyset : L.Sentence := toSentence <|
  allF fun x => notF (memF (varT x) empT)

noncomputable def axiomOfOrderedPairs : L.Sentence := toSentence <|
  allF fun x => allF fun y => allF fun z => allF fun w =>
    iffF (eqF (pairT (varT x) (varT y)) (pairT (varT z) (varT w)))
      (andF (eqF (varT x) (varT z)) (eqF (varT y) (varT w)))

noncomputable def axiomOfExtensionality : L.Sentence := toSentence <|
  allF fun x => allF fun y =>
    impF (allF fun z => iffF (memF (varT z) (varT x)) (memF (varT z) (varT y)))
      (eqF (varT x) (varT y))

noncomputable def axiomOfUnion : L.Sentence := toSentence <|
  allF fun u => allF fun x =>
    iffF (memF (varT x) (unionT (varT u)))
      (exF fun y => andF (memF (varT y) (varT u)) (memF (varT x) (varT y)))

noncomputable def axiomOfPowerset : L.Sentence := toSentence <|
  allF fun z => allF fun y =>
    iffF (memF (varT y) (powT (varT z)))
      (allF fun x => impF (memF (varT x) (varT y)) (memF (varT x) (varT z)))

noncomputable def ordF (a : ℕ) : Fm :=
  andF
    (andF
      (allF fun y => impF (memF (varT y) (varT a)) (allF fun z => impF (memF (varT z) (varT a))
        (orF (orF (eqF (varT y) (varT z)) (memF (varT y) (varT z))) (memF (varT z) (varT y)))))
      (allF fun y => impF (subsetF (varT y) (varT a)) (impF (notF (eqF (varT y) empT))
        (exF fun z => andF (memF (varT z) (varT y))
          (allF fun w => impF (memF (varT w) (varT y)) (notF (memF (varT w) (varT z))))))))
    (allF fun y => impF (memF (varT y) (varT a)) (subsetF (varT y) (varT a)))

noncomputable def axiomOfInfinity : L.Sentence := toSentence <|
  andF
    (andF
      (andF
        (memF empT omT)
        (allF fun x => impF (memF (varT x) omT)
          (exF fun y => andF (memF (varT y) omT) (memF (varT x) (varT y)))))
      (exF fun a => andF (ordF a) (eqF omT (varT a))))
    (allF fun a => impF (ordF a) (impF
      (andF (memF empT (varT a))
        (allF fun x => impF (memF (varT x) (varT a))
          (exF fun y => andF (memF (varT y) (varT a)) (memF (varT x) (varT y)))))
      (subsetF omT (varT a))))

noncomputable def axiomOfRegularity : L.Sentence := toSentence <|
  allF fun x => impF (notF (eqF (varT x) empT))
    (exF fun y => andF (memF (varT y) (varT x))
      (allF fun z => impF (memF (varT z) (varT x)) (notF (memF (varT z) (varT y)))))

noncomputable def zornsLemma : L.Sentence := toSentence <|
  allF fun x => impF (notF (eqF (varT x) empT)) (impF
    (allF fun y => impF
      (andF (subsetF (varT y) (varT x))
        (allF fun w₁ => allF fun w₂ =>
          impF (andF (memF (varT w₁) (varT y)) (memF (varT w₂) (varT y)))
            (orF (subsetF (varT w₁) (varT w₂)) (subsetF (varT w₂) (varT w₁)))))
      (memF (unionT (varT y)) (varT x)))
    (exF fun m => andF (memF (varT m) (varT x))
      (allF fun z => impF (memF (varT z) (varT x))
        (impF (subsetF (varT m) (varT z)) (eqF (varT m) (varT z))))))

noncomputable def collectionAxiom (n : ℕ) (ψ : L.BoundedFormula Empty (n + 2)) : L.Sentence :=
  BoundedFormula.alls (n := n + 1) <|
    BoundedFormula.imp
      (BoundedFormula.all (BoundedFormula.imp (Relations.boundedFormula₂ (Unit.unit : L.Relations 2) (Term.var (Sum.inr (Fin.ofNat _ (n + 1)))) (Term.var (Sum.inr (Fin.ofNat _ (n))))) (BoundedFormula.ex (ψ.liftAt 1 n))))
      (BoundedFormula.ex
        ((BoundedFormula.all (BoundedFormula.imp (Relations.boundedFormula₂ (Unit.unit : L.Relations 2) (Term.var (Sum.inr (Fin.ofNat _ (n + 2)))) (Term.var (Sum.inr (Fin.ofNat _ (n))))) (BoundedFormula.ex ((Relations.boundedFormula₂ (Unit.unit : L.Relations 2) (Term.var (Sum.inr (Fin.ofNat _ (n + 3)))) (Term.var (Sum.inr (Fin.ofNat _ (n + 1))))) ⊓ (ψ.liftAt 2 n))))) ⊓
         (BoundedFormula.all (BoundedFormula.imp (Relations.boundedFormula₂ (Unit.unit : L.Relations 2) (Term.var (Sum.inr (Fin.ofNat _ (n + 2)))) (Term.var (Sum.inr (Fin.ofNat _ (n + 1))))) (BoundedFormula.ex ((Relations.boundedFormula₂ (Unit.unit : L.Relations 2) (Term.var (Sum.inr (Fin.ofNat _ (n + 3)))) (Term.var (Sum.inr (Fin.ofNat _ (n))))) ⊓ (BoundedFormula.ex ((Term.bdEqual (Term.var (Sum.inr (Fin.ofNat _ (n + 4)))) (Term.var (Sum.inr (Fin.ofNat _ (n + 2))))) ⊓ (ψ.liftAt 3 n)))))))))

noncomputable def ZFC : L.Theory :=
  {axiomOfEmptyset, axiomOfOrderedPairs, axiomOfExtensionality, axiomOfUnion,
    axiomOfPowerset, axiomOfInfinity, axiomOfRegularity, zornsLemma} ∪
  ⋃ n : ℕ, Set.range (collectionAxiom n)

noncomputable def ltF (lt x y : Tm) : Fm := memF (pairT x y) lt

noncomputable def leF (lt x y : Tm) : Fm := orF (ltF lt x y) (eqF x y)

noncomputable def appF (f x y : Tm) : Fm := memF (pairT x y) f

noncomputable def app2F (op x y z : Tm) : Fm := memF (pairT (pairT x y) z) op

noncomputable def isFunF (dom cod f : Tm) : Fm :=
  allIn dom fun x => exIn cod fun y =>
    andF (appF f (varT x) (varT y))
      (allF fun y' => impF (appF f (varT x) (varT y')) (eqF (varT y') (varT y)))

noncomputable def isOp2F (R op : Tm) : Fm :=
  allIn R fun x => allIn R fun y => exIn R fun z =>
    andF (app2F op (varT x) (varT y) (varT z))
      (allF fun z' => impF (app2F op (varT x) (varT y) (varT z')) (eqF (varT z') (varT z)))

noncomputable def succF (n m : Tm) : Fm :=
  allF fun z => iffF (memF (varT z) m) (orF (memF (varT z) n) (eqF (varT z) n))

noncomputable def completeOrderedFieldF (R plus times lt zero one : Tm) : Fm :=
  andsF [
    isOp2F R plus,
    isOp2F R times,
    memF zero R,
    memF one R,
    allIn R fun x => allIn R fun y => allIn R fun z =>
      allF fun u => allF fun v => allF fun w => allF fun w' =>
        impF (app2F plus (varT x) (varT y) (varT u)) <| impF (app2F plus (varT u) (varT z) (varT v)) <|
        impF (app2F plus (varT y) (varT z) (varT w)) <| impF (app2F plus (varT x) (varT w) (varT w')) <|
        eqF (varT v) (varT w'),
    allIn R fun x => allIn R fun y => allF fun u =>
      impF (app2F plus (varT x) (varT y) (varT u)) (app2F plus (varT y) (varT x) (varT u)),
    allIn R fun x => app2F plus (varT x) zero (varT x),
    allIn R fun x => exIn R fun y => app2F plus (varT x) (varT y) zero,
    allIn R fun x => allIn R fun y => allIn R fun z =>
      allF fun u => allF fun v => allF fun w => allF fun w' =>
        impF (app2F times (varT x) (varT y) (varT u)) <| impF (app2F times (varT u) (varT z) (varT v)) <|
        impF (app2F times (varT y) (varT z) (varT w)) <| impF (app2F times (varT x) (varT w) (varT w')) <|
        eqF (varT v) (varT w'),
    allIn R fun x => allIn R fun y => allF fun u =>
      impF (app2F times (varT x) (varT y) (varT u)) (app2F times (varT y) (varT x) (varT u)),
    allIn R fun x => app2F times (varT x) one (varT x),
    allIn R fun x => impF (notF (eqF (varT x) zero)) (exIn R fun y => app2F times (varT x) (varT y) one),
    notF (eqF zero one),
    allIn R fun x => allIn R fun y => allIn R fun z =>
      allF fun u => allF fun v => allF fun w => allF fun t => allF fun t' =>
        impF (app2F plus (varT y) (varT z) (varT u)) <| impF (app2F times (varT x) (varT u) (varT v)) <|
        impF (app2F times (varT x) (varT y) (varT w)) <| impF (app2F times (varT x) (varT z) (varT t)) <|
        impF (app2F plus (varT w) (varT t) (varT t')) <| eqF (varT v) (varT t'),
    allIn R fun x => notF (ltF lt (varT x) (varT x)),
    allIn R fun x => allIn R fun y => allIn R fun z =>
      impF (ltF lt (varT x) (varT y)) <| impF (ltF lt (varT y) (varT z)) <| ltF lt (varT x) (varT z),
    allIn R fun x => allIn R fun y =>
      orF (ltF lt (varT x) (varT y)) (orF (eqF (varT x) (varT y)) (ltF lt (varT y) (varT x))),
    allIn R fun x => allIn R fun y => allIn R fun z => allF fun u => allF fun v =>
      impF (ltF lt (varT x) (varT y)) <| impF (app2F plus (varT x) (varT z) (varT u)) <|
      impF (app2F plus (varT y) (varT z) (varT v)) <| ltF lt (varT u) (varT v),
    allIn R fun x => allIn R fun y => allF fun u =>
      impF (ltF lt zero (varT x)) <| impF (ltF lt zero (varT y)) <|
      impF (app2F times (varT x) (varT y) (varT u)) <| ltF lt zero (varT u),
    allIn (powT R) fun S =>
      impF (notF (eqF (varT S) empT)) <|
      impF (exIn R fun b => allIn (varT S) fun s => leF lt (varT s) (varT b)) <|
      exIn R fun u =>
        andF (allIn (varT S) fun s => leF lt (varT s) (varT u))
          (allIn R fun v => impF (allIn (varT S) fun s => leF lt (varT s) (varT v))
            (leF lt (varT u) (varT v)))
  ]

noncomputable def boundedF (R lt S : Tm) : Fm :=
  exIn R fun m₁ => exIn R fun m₂ => allIn S fun y =>
    andF (ltF lt (varT m₁) (varT y)) (ltF lt (varT y) (varT m₂))

noncomputable def outerMeasureLtOneF (R plus lt zero one S : Tm) : Fm :=
  exF fun a => exF fun b => exF fun s => andsF [
    isFunF omT R (varT a),
    isFunF omT R (varT b),
    isFunF omT R (varT s),
    allIn omT fun n => allF fun u => allF fun v =>
      impF (appF (varT a) (varT n) (varT u)) <| impF (appF (varT b) (varT n) (varT v)) <|
      ltF lt (varT u) (varT v),
    allIn S fun y => exIn omT fun n => exF fun u => exF fun v =>
      andF (appF (varT a) (varT n) (varT u)) <| andF (appF (varT b) (varT n) (varT v)) <|
      andF (ltF lt (varT u) (varT y)) (ltF lt (varT y) (varT v)),
    appF (varT s) empT zero,
    allIn omT fun n => allF fun m => impF (succF (varT n) (varT m)) <|
      allF fun u => allF fun v => allF fun w => allF fun w' => allF fun t => allF fun t' =>
        impF (appF (varT a) (varT n) (varT u)) <| impF (appF (varT b) (varT n) (varT v)) <|
        impF (appF (varT s) (varT n) (varT w)) <| impF (appF (varT s) (varT m) (varT w')) <|
        impF (app2F plus (varT w') (varT u) (varT t)) <| impF (app2F plus (varT w) (varT v) (varT t')) <|
        eqF (varT t) (varT t'),
    exIn R fun r => andF (ltF lt (varT r) one)
      (allIn omT fun n => allF fun w => impF (appF (varT s) (varT n) (varT w)) (leF lt (varT w) (varT r)))
  ]

noncomputable def infiniteF (X : Tm) : Fm :=
  exF fun f => andF (isFunF omT X (varT f))
    (allIn omT fun n => allIn omT fun m => allF fun u =>
      impF (appF (varT f) (varT n) (varT u)) <| impF (appF (varT f) (varT m) (varT u)) <|
      eqF (varT n) (varT m))

noncomputable def independentF (A X : Tm) : Fm :=
  allIn X fun x => allIn X fun y => impF (notF (eqF (varT x) (varT y)))
    (allF fun Ay => impF (appF A (varT y) (varT Ay)) (notF (memF (varT x) (varT Ay))))

noncomputable def erdosPropertyF (R plus lt zero one : Tm) : Fm :=
  allF fun A => impF (isFunF R (powT R) (varT A)) <|
    impF (allIn R fun x => allF fun Ax => impF (appF (varT A) (varT x) (varT Ax))
      (andF (boundedF R lt (varT Ax)) (outerMeasureLtOneF R plus lt zero one (varT Ax)))) <|
    exIn (powT R) fun X => andF (infiniteF (varT X)) (independentF (varT A) (varT X))

noncomputable def Erdos501 : L.Sentence :=
  toSentence <|
    allF fun R => allF fun plus => allF fun times => allF fun lt => allF fun zeroR => allF fun oneR =>
      impF (completeOrderedFieldF (varT R) (varT plus) (varT times) (varT lt) (varT zeroR) (varT oneR))
        (erdosPropertyF (varT R) (varT plus) (varT lt) (varT zeroR) (varT oneR))

def onFun : (n : ℕ) → Desk501.L.Functions n → Erdos501.FOL.L.Functions n
  | 0, b => match b with | false => Erdos501.FOL.Func.emptyset | true => Erdos501.FOL.Func.omega
  | 1, b => match b with | false => Erdos501.FOL.Func.powerset | true => Erdos501.FOL.Func.union
  | 2, _ => Erdos501.FOL.Func.pair
  | _ + 3, e => e.elim

def onRel : (n : ℕ) → Desk501.L.Relations n → Erdos501.FOL.L.Relations n
  | 0, e => e.elim
  | 1, e => e.elim
  | 2, _ => Erdos501.FOL.Rel.mem
  | _ + 3, e => e.elim

def toLHom : Desk501.L →ᴸ Erdos501.FOL.L where
  onFunction := fun {n} f => onFun n f
  onRelation := fun {n} r => onRel n r

def invFun : (n : ℕ) → Erdos501.FOL.L.Functions n → Desk501.L.Functions n
  | _, Erdos501.FOL.Func.emptyset => false
  | _, Erdos501.FOL.Func.omega => true
  | _, Erdos501.FOL.Func.powerset => false
  | _, Erdos501.FOL.Func.union => true
  | _, Erdos501.FOL.Func.pair => Unit.unit

def invRel : (n : ℕ) → Erdos501.FOL.L.Relations n → Desk501.L.Relations n
  | _, Erdos501.FOL.Rel.mem => Unit.unit

def invLHom : Erdos501.FOL.L →ᴸ Desk501.L where
  onFunction := fun {n} f => invFun n f
  onRelation := fun {n} r => invRel n r

theorem invFun_onFun : ∀ (n : ℕ) (f : Desk501.L.Functions n), invFun n (onFun n f) = f
  | 0, false => rfl
  | 0, true => rfl
  | 1, false => rfl
  | 1, true => rfl
  | 2, Unit.unit => rfl
  | _ + 3, e => e.elim

theorem onFun_invFun : ∀ (n : ℕ) (f : Erdos501.FOL.L.Functions n), onFun n (invFun n f) = f
  | _, Erdos501.FOL.Func.emptyset => rfl
  | _, Erdos501.FOL.Func.omega => rfl
  | _, Erdos501.FOL.Func.powerset => rfl
  | _, Erdos501.FOL.Func.union => rfl
  | _, Erdos501.FOL.Func.pair => rfl

theorem invRel_onRel : ∀ (n : ℕ) (r : Desk501.L.Relations n), invRel n (onRel n r) = r
  | 0, e => e.elim
  | 1, e => e.elim
  | 2, Unit.unit => rfl
  | _ + 3, e => e.elim

theorem onRel_invRel : ∀ (n : ℕ) (r : Erdos501.FOL.L.Relations n), onRel n (invRel n r) = r
  | _, Erdos501.FOL.Rel.mem => rfl

theorem deskEquiv_left_inv : invLHom.comp toLHom = LHom.id Desk501.L := by
  apply LHom.funext
  · funext n f
    exact invFun_onFun n f
  · funext n r
    exact invRel_onRel n r

theorem deskEquiv_right_inv : toLHom.comp invLHom = LHom.id Erdos501.FOL.L := by
  apply LHom.funext
  · funext n f
    exact onFun_invFun n f
  · funext n r
    exact onRel_invRel n r

def deskEquiv : Desk501.L ≃ᴸ Erdos501.FOL.L where
  toLHom := toLHom
  invLHom := invLHom
  left_inv := deskEquiv_left_inv
  right_inv := deskEquiv_right_inv

def trT (t : Desk501.Tm) : Erdos501.FOL.Tm := fun n => deskEquiv.toLHom.onTerm (t n)

def trF (φ : Desk501.Fm) : Erdos501.FOL.Fm := fun n => deskEquiv.toLHom.onBoundedFormula (φ n)

theorem onFun_zero_false : onFun 0 false = Erdos501.FOL.Func.emptyset := rfl

theorem onFun_zero_true : onFun 0 true = Erdos501.FOL.Func.omega := rfl

theorem onFun_one_false : onFun 1 false = Erdos501.FOL.Func.powerset := rfl

theorem onFun_one_true : onFun 1 true = Erdos501.FOL.Func.union := rfl

theorem onFun_two (u : Unit) : onFun 2 u = Erdos501.FOL.Func.pair := rfl

theorem onRel_two (u : Unit) : onRel 2 u = Erdos501.FOL.Rel.mem := rfl

theorem onTerm_var {α : Type} (a : α) :
    deskEquiv.toLHom.onTerm (Term.var a : Desk501.L.Term α) = Term.var a := rfl

theorem onTerm_func {α : Type} {n : ℕ} (f : Desk501.L.Functions n)
    (ts : Fin n → Desk501.L.Term α) :
    deskEquiv.toLHom.onTerm (Term.func f ts) =
      Term.func (onFun n f) (fun i => deskEquiv.toLHom.onTerm (ts i)) := rfl

theorem onTerm_vec1 {α : Type} (a : Desk501.L.Term α) :
    (fun i : Fin 1 => deskEquiv.toLHom.onTerm (![a] i)) = ![deskEquiv.toLHom.onTerm a] := by
  funext i
  fin_cases i
  rfl

theorem onTerm_vec2 {α : Type} (a b : Desk501.L.Term α) :
    (fun i : Fin 2 => deskEquiv.toLHom.onTerm (![a, b] i)) =
      ![deskEquiv.toLHom.onTerm a, deskEquiv.toLHom.onTerm b] := by
  funext i
  fin_cases i
  · rfl
  · rfl

theorem trT_empT : trT Desk501.empT = Erdos501.FOL.empT := by
  funext n
  simp only [trT, Desk501.empT, Erdos501.FOL.empT]
  rw [onTerm_func]
  rw [onFun_zero_false]
  congr 1
  funext i
  exact Fin.elim0 i

theorem trT_omT : trT Desk501.omT = Erdos501.FOL.omT := by
  funext n
  simp only [trT, Desk501.omT, Erdos501.FOL.omT]
  rw [onTerm_func]
  rw [onFun_zero_true]
  congr 1
  funext i
  exact Fin.elim0 i

theorem trT_powT (t : Desk501.Tm) : trT (Desk501.powT t) = Erdos501.FOL.powT (trT t) := by
  funext n
  simp only [trT, Desk501.powT, Erdos501.FOL.powT]
  rw [onTerm_func, onFun_one_false]
  congr 1
  exact onTerm_vec1 (t n)

theorem trT_unionT (t : Desk501.Tm) : trT (Desk501.unionT t) = Erdos501.FOL.unionT (trT t) := by
  funext n
  simp only [trT, Desk501.unionT, Erdos501.FOL.unionT]
  rw [onTerm_func, onFun_one_true]
  congr 1
  exact onTerm_vec1 (t n)

theorem trT_pairT (s t : Desk501.Tm) :
    trT (Desk501.pairT s t) = Erdos501.FOL.pairT (trT s) (trT t) := by
  funext n
  simp only [trT, Desk501.pairT, Erdos501.FOL.pairT]
  rw [onTerm_func, onFun_two]
  congr 1
  exact onTerm_vec2 (s n) (t n)

theorem trT_varT (ℓ : ℕ) : trT (Desk501.varT ℓ) = Erdos501.FOL.varT ℓ := by
  funext n
  simp only [trT, Desk501.varT, Erdos501.FOL.varT]
  by_cases h : ℓ < n
  · rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rw [onTerm_func, onFun_zero_false]
    congr 1
    funext i
    exact Fin.elim0 i

theorem onBF_falsum {n : ℕ} :
    deskEquiv.toLHom.onBoundedFormula (⊥ : Desk501.L.BoundedFormula Empty n) = ⊥ := rfl

theorem onBF_bdEqual {n : ℕ} (t₁ t₂ : Desk501.L.Term (Empty ⊕ Fin n)) :
    deskEquiv.toLHom.onBoundedFormula (Term.bdEqual t₁ t₂) =
      Term.bdEqual (deskEquiv.toLHom.onTerm t₁) (deskEquiv.toLHom.onTerm t₂) := rfl

theorem onBF_imp {n : ℕ} (φ ψ : Desk501.L.BoundedFormula Empty n) :
    deskEquiv.toLHom.onBoundedFormula (φ.imp ψ) =
      (deskEquiv.toLHom.onBoundedFormula φ).imp (deskEquiv.toLHom.onBoundedFormula ψ) := rfl

theorem onBF_all {n : ℕ} (φ : Desk501.L.BoundedFormula Empty (n + 1)) :
    deskEquiv.toLHom.onBoundedFormula φ.all =
      (deskEquiv.toLHom.onBoundedFormula φ).all := rfl

theorem onBF_not {n : ℕ} (φ : Desk501.L.BoundedFormula Empty n) :
    deskEquiv.toLHom.onBoundedFormula φ.not =
      (deskEquiv.toLHom.onBoundedFormula φ).not := rfl

theorem onBF_inf {n : ℕ} (φ ψ : Desk501.L.BoundedFormula Empty n) :
    deskEquiv.toLHom.onBoundedFormula (φ ⊓ ψ) =
      (deskEquiv.toLHom.onBoundedFormula φ) ⊓ (deskEquiv.toLHom.onBoundedFormula ψ) := rfl

theorem onBF_sup {n : ℕ} (φ ψ : Desk501.L.BoundedFormula Empty n) :
    deskEquiv.toLHom.onBoundedFormula (φ ⊔ ψ) =
      (deskEquiv.toLHom.onBoundedFormula φ) ⊔ (deskEquiv.toLHom.onBoundedFormula ψ) := rfl

theorem onBF_iff {n : ℕ} (φ ψ : Desk501.L.BoundedFormula Empty n) :
    deskEquiv.toLHom.onBoundedFormula (φ.iff ψ) =
      (deskEquiv.toLHom.onBoundedFormula φ).iff (deskEquiv.toLHom.onBoundedFormula ψ) := rfl

theorem onBF_ex {n : ℕ} (φ : Desk501.L.BoundedFormula Empty (n + 1)) :
    deskEquiv.toLHom.onBoundedFormula φ.ex =
      (deskEquiv.toLHom.onBoundedFormula φ).ex := rfl

theorem onBF_rel₂ {n : ℕ} (r : Desk501.L.Relations 2)
    (t₁ t₂ : Desk501.L.Term (Empty ⊕ Fin n)) :
    deskEquiv.toLHom.onBoundedFormula (Relations.boundedFormula₂ r t₁ t₂) =
      Relations.boundedFormula₂ (deskEquiv.toLHom.onRelation r)
        (deskEquiv.toLHom.onTerm t₁) (deskEquiv.toLHom.onTerm t₂) := by
  simp only [Relations.boundedFormula₂, Relations.boundedFormula, LHom.onBoundedFormula]
  change BoundedFormula.rel (deskEquiv.toLHom.onRelation r)
      (fun i => deskEquiv.toLHom.onTerm (![t₁, t₂] i)) =
    BoundedFormula.rel (deskEquiv.toLHom.onRelation r) ![deskEquiv.toLHom.onTerm t₁, deskEquiv.toLHom.onTerm t₂]
  rw [onTerm_vec2]

theorem toLHom_onRelation_two (u : Desk501.L.Relations 2) :
    deskEquiv.toLHom.onRelation u = Erdos501.FOL.Rel.mem := rfl

theorem trF_memF (s t : Desk501.Tm) :
    trF (Desk501.memF s t) = Erdos501.FOL.memF (trT s) (trT t) := by
  funext n
  simp only [trF, trT, Desk501.memF, Erdos501.FOL.memF]
  rw [onBF_rel₂, toLHom_onRelation_two]

theorem trF_eqF (s t : Desk501.Tm) :
    trF (Desk501.eqF s t) = Erdos501.FOL.eqF (trT s) (trT t) := by
  funext n
  simp only [trF, trT, Desk501.eqF, Erdos501.FOL.eqF]
  rw [onBF_bdEqual]

theorem trF_andF (φ ψ : Desk501.Fm) :
    trF (Desk501.andF φ ψ) = Erdos501.FOL.andF (trF φ) (trF ψ) := by
  funext n
  simp only [trF, Desk501.andF, Erdos501.FOL.andF]
  rw [onBF_inf]

theorem trF_orF (φ ψ : Desk501.Fm) :
    trF (Desk501.orF φ ψ) = Erdos501.FOL.orF (trF φ) (trF ψ) := by
  funext n
  simp only [trF, Desk501.orF, Erdos501.FOL.orF]
  rw [onBF_sup]

theorem trF_impF (φ ψ : Desk501.Fm) :
    trF (Desk501.impF φ ψ) = Erdos501.FOL.impF (trF φ) (trF ψ) := by
  funext n
  simp only [trF, Desk501.impF, Erdos501.FOL.impF]
  rw [onBF_imp]

theorem trF_iffF (φ ψ : Desk501.Fm) :
    trF (Desk501.iffF φ ψ) = Erdos501.FOL.iffF (trF φ) (trF ψ) := by
  funext n
  simp only [trF, Desk501.iffF, Erdos501.FOL.iffF]
  rw [onBF_iff]

theorem trF_notF (φ : Desk501.Fm) :
    trF (Desk501.notF φ) = Erdos501.FOL.notF (trF φ) := by
  funext n
  simp only [trF, Desk501.notF, Erdos501.FOL.notF]
  rw [onBF_not]

theorem trF_allF (φ : ℕ → Desk501.Fm) :
    trF (Desk501.allF φ) = Erdos501.FOL.allF fun x => trF (φ x) := by
  funext n
  simp only [trF, Desk501.allF, Erdos501.FOL.allF]
  rw [onBF_all]

theorem trF_exF (φ : ℕ → Desk501.Fm) :
    trF (Desk501.exF φ) = Erdos501.FOL.exF fun x => trF (φ x) := by
  funext n
  simp only [trF, Desk501.exF, Erdos501.FOL.exF]
  rw [onBF_ex]

theorem trF_allIn (t : Desk501.Tm) (φ : ℕ → Desk501.Fm) :
    trF (Desk501.allIn t φ) = Erdos501.FOL.allIn (trT t) fun x => trF (φ x) := by
  simp only [Desk501.allIn, Erdos501.FOL.allIn]
  rw [trF_allF]
  congr 1
  funext x
  rw [trF_impF, trF_memF, trT_varT]

theorem trF_exIn (t : Desk501.Tm) (φ : ℕ → Desk501.Fm) :
    trF (Desk501.exIn t φ) = Erdos501.FOL.exIn (trT t) fun x => trF (φ x) := by
  simp only [Desk501.exIn, Erdos501.FOL.exIn]
  rw [trF_exF]
  congr 1
  funext x
  rw [trF_andF, trF_memF, trT_varT]

theorem trF_subsetF (s t : Desk501.Tm) :
    trF (Desk501.subsetF s t) = Erdos501.FOL.subsetF (trT s) (trT t) := by
  simp only [Desk501.subsetF, Erdos501.FOL.subsetF]
  rw [trF_allF]
  congr 1
  funext z
  rw [trF_impF, trF_memF, trF_memF, trT_varT]





theorem onTerm_relabel {α β : Type} (g : α → β) (t : Desk501.L.Term α) :
    deskEquiv.toLHom.onTerm (t.relabel g) =
      (deskEquiv.toLHom.onTerm t).relabel g := by
  induction t with
  | var a => rfl
  | func f ts ih =>
      show Term.func (onFun _ f) (fun i => deskEquiv.toLHom.onTerm ((ts i).relabel g)) =
        Term.func (onFun _ f) (fun i => (deskEquiv.toLHom.onTerm (ts i)).relabel g)
      congr 1
      funext i
      exact ih i

theorem onTerm_liftAt {α : Type} {n : ℕ} (n' m : ℕ) (t : Desk501.L.Term (α ⊕ Fin n)) :
    deskEquiv.toLHom.onTerm (t.liftAt n' m) =
      (deskEquiv.toLHom.onTerm t).liftAt n' m := by
  unfold Term.liftAt
  exact onTerm_relabel _ t

theorem onBF_castLE {α : Type} {m : ℕ} (φ : Desk501.L.BoundedFormula α m) :
    ∀ {n : ℕ} (h : m ≤ n),
      deskEquiv.toLHom.onBoundedFormula (φ.castLE h) =
        (deskEquiv.toLHom.onBoundedFormula φ).castLE h := by
  induction φ with
  | falsum => intro n h; rfl
  | equal t₁ t₂ =>
      intro n h
      show BoundedFormula.equal
          (deskEquiv.toLHom.onTerm (t₁.relabel (Sum.map id (Fin.castLE h))))
          (deskEquiv.toLHom.onTerm (t₂.relabel (Sum.map id (Fin.castLE h)))) =
        BoundedFormula.equal
          ((deskEquiv.toLHom.onTerm t₁).relabel (Sum.map id (Fin.castLE h)))
          ((deskEquiv.toLHom.onTerm t₂).relabel (Sum.map id (Fin.castLE h)))
      rw [onTerm_relabel, onTerm_relabel]
  | rel R ts =>
      intro n h
      show BoundedFormula.rel (deskEquiv.toLHom.onRelation R)
          (fun i => deskEquiv.toLHom.onTerm ((ts i).relabel (Sum.map id (Fin.castLE h)))) =
        BoundedFormula.rel (deskEquiv.toLHom.onRelation R)
          (fun i => (deskEquiv.toLHom.onTerm (ts i)).relabel (Sum.map id (Fin.castLE h)))
      congr 1
      funext i
      exact onTerm_relabel _ (ts i)
  | imp f₁ f₂ ih₁ ih₂ =>
      intro n h
      show (deskEquiv.toLHom.onBoundedFormula (f₁.castLE h)).imp
          (deskEquiv.toLHom.onBoundedFormula (f₂.castLE h)) =
        ((deskEquiv.toLHom.onBoundedFormula f₁).castLE h).imp
          ((deskEquiv.toLHom.onBoundedFormula f₂).castLE h)
      rw [ih₁ h, ih₂ h]
  | all f ih =>
      intro n h
      show (deskEquiv.toLHom.onBoundedFormula (f.castLE (by omega))).all =
        ((deskEquiv.toLHom.onBoundedFormula f).castLE (by omega)).all
      rw [ih (by omega)]

theorem onBF_liftAt {α : Type} {n : ℕ} (n' m : ℕ) (φ : Desk501.L.BoundedFormula α n) :
    deskEquiv.toLHom.onBoundedFormula (φ.liftAt n' m) =
      (deskEquiv.toLHom.onBoundedFormula φ).liftAt n' m := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
      show BoundedFormula.equal
          (deskEquiv.toLHom.onTerm (t₁.liftAt n' m))
          (deskEquiv.toLHom.onTerm (t₂.liftAt n' m)) =
        BoundedFormula.equal
          ((deskEquiv.toLHom.onTerm t₁).liftAt n' m)
          ((deskEquiv.toLHom.onTerm t₂).liftAt n' m)
      rw [onTerm_liftAt, onTerm_liftAt]
  | rel R ts =>
      show BoundedFormula.rel (deskEquiv.toLHom.onRelation R)
          (fun i => deskEquiv.toLHom.onTerm ((ts i).liftAt n' m)) =
        BoundedFormula.rel (deskEquiv.toLHom.onRelation R)
          (fun i => (deskEquiv.toLHom.onTerm (ts i)).liftAt n' m)
      congr 1
      funext i
      exact onTerm_liftAt n' m (ts i)
  | imp f₁ f₂ ih₁ ih₂ =>
      show (deskEquiv.toLHom.onBoundedFormula (f₁.liftAt n' m)).imp
          (deskEquiv.toLHom.onBoundedFormula (f₂.liftAt n' m)) =
        ((deskEquiv.toLHom.onBoundedFormula f₁).liftAt n' m).imp
          ((deskEquiv.toLHom.onBoundedFormula f₂).liftAt n' m)
      rw [ih₁, ih₂]
  | all f ih =>
      show (deskEquiv.toLHom.onBoundedFormula ((f.liftAt n' m).castLE (by omega))).all =
        (((deskEquiv.toLHom.onBoundedFormula f).liftAt n' m).castLE (by omega)).all
      rw [onBF_castLE, ih]

theorem onBF_alls {α : Type} :
    ∀ {n : ℕ} (φ : Desk501.L.BoundedFormula α n),
      deskEquiv.toLHom.onBoundedFormula (BoundedFormula.alls φ) =
        BoundedFormula.alls (deskEquiv.toLHom.onBoundedFormula φ)
  | 0, φ => rfl
  | n + 1, φ => by
      rw [BoundedFormula.alls.eq_2, BoundedFormula.alls.eq_2]
      rw [onBF_alls φ.all]
      rfl



abbrev trS (φ : Desk501.L.Sentence) : Erdos501.FOL.L.Sentence := deskEquiv.toLHom.onSentence φ

theorem trS_toSentence (φ : Desk501.Fm) :
    trS (Desk501.toSentence φ) = Erdos501.FOL.toSentence (trF φ) := rfl

theorem trF_falsum :
    trF (fun n => (⊥ : Desk501.L.BoundedFormula Empty n)) =
      (fun n => (⊥ : Erdos501.FOL.L.BoundedFormula Empty n)) := by
  funext n
  exact onBF_falsum

theorem trF_andsF (l : List Desk501.Fm) :
    trF (Desk501.andsF l) = Erdos501.FOL.andsF (l.map trF) := by
  induction l using Desk501.andsF.induct with
  | case1 =>
      rw [Desk501.andsF.eq_1]
      simp only [List.map_nil, Erdos501.FOL.andsF.eq_1]
      show Erdos501.FOL.notF (trF (fun n => (⊥ : Desk501.L.BoundedFormula Empty n))) =
        Erdos501.FOL.notF (fun n => (⊥ : Erdos501.FOL.L.BoundedFormula Empty n))
      rw [trF_falsum]
  | case2 φ =>
      rw [Desk501.andsF.eq_2]
      simp only [List.map_cons, List.map_nil, Erdos501.FOL.andsF.eq_2]
  | case3 φ φs h ih =>
      rw [Desk501.andsF.eq_3 φ φs h]
      simp only [List.map_cons]
      have hmap : ¬ (φs.map trF = []) := by
        intro h'
        apply h
        cases φs with
        | nil => rfl
        | cons a as => simp at h'
      rw [Erdos501.FOL.andsF.eq_3 (trF φ) (φs.map trF) hmap, trF_andF, ih]

theorem trF_ltF (lt x y : Desk501.Tm) :
    trF (Desk501.ltF lt x y) = Erdos501.FOL.ltF (trT lt) (trT x) (trT y) := by
  simp only [Desk501.ltF, Erdos501.FOL.ltF, trF_memF, trT_pairT]

theorem trF_leF (lt x y : Desk501.Tm) :
    trF (Desk501.leF lt x y) = Erdos501.FOL.leF (trT lt) (trT x) (trT y) := by
  simp only [Desk501.leF, Erdos501.FOL.leF, trF_orF, trF_ltF, trF_eqF]

theorem trF_appF (f x y : Desk501.Tm) :
    trF (Desk501.appF f x y) = Erdos501.FOL.appF (trT f) (trT x) (trT y) := by
  simp only [Desk501.appF, Erdos501.FOL.appF, trF_memF, trT_pairT]

theorem trF_app2F (op x y z : Desk501.Tm) :
    trF (Desk501.app2F op x y z) = Erdos501.FOL.app2F (trT op) (trT x) (trT y) (trT z) := by
  simp only [Desk501.app2F, Erdos501.FOL.app2F, trF_memF, trT_pairT]

theorem trF_isFunF (dom cod f : Desk501.Tm) :
    trF (Desk501.isFunF dom cod f) = Erdos501.FOL.isFunF (trT dom) (trT cod) (trT f) := by
  simp only [Desk501.isFunF, Erdos501.FOL.isFunF, trF_allIn, trF_exIn, trF_andF, trF_appF,
    trT_varT, trF_allF, trF_impF, trF_eqF]

theorem trF_isOp2F (R op : Desk501.Tm) :
    trF (Desk501.isOp2F R op) = Erdos501.FOL.isOp2F (trT R) (trT op) := by
  simp only [Desk501.isOp2F, Erdos501.FOL.isOp2F, trF_allIn, trF_exIn, trF_andF, trF_app2F,
    trT_varT, trF_allF, trF_impF, trF_eqF]

theorem trF_succF (n m : Desk501.Tm) :
    trF (Desk501.succF n m) = Erdos501.FOL.succF (trT n) (trT m) := by
  simp only [Desk501.succF, Erdos501.FOL.succF, trF_allF, trF_iffF, trF_memF, trT_varT,
    trF_orF, trF_eqF]

theorem trF_ordF (a : ℕ) : trF (Desk501.ordF a) = Erdos501.FOL.ordF a := by
  simp only [Desk501.ordF, Erdos501.FOL.ordF, trF_andF, trF_allF, trF_impF, trF_memF,
    trF_orF, trF_eqF, trT_varT, trF_subsetF, trF_notF, trF_exF, trT_empT]

theorem trF_completeOrderedFieldF (R plus times lt zero one : Desk501.Tm) :
    trF (Desk501.completeOrderedFieldF R plus times lt zero one) =
      Erdos501.FOL.completeOrderedFieldF (trT R) (trT plus) (trT times) (trT lt)
        (trT zero) (trT one) := by
  try simp only [Desk501.completeOrderedFieldF, Erdos501.FOL.completeOrderedFieldF, trF_andsF,
    List.map_cons, List.map_nil, trF_isOp2F, trF_memF, trF_allIn, trF_allF, trF_impF,
    trF_app2F, trT_varT, trF_notF, trF_eqF, trF_ltF, trF_orF, trF_exIn, trF_leF, trT_powT,
    trF_andF, trT_empT, trT_omT]
  try dsimp only
  try simp only [Desk501.completeOrderedFieldF, Erdos501.FOL.completeOrderedFieldF, trF_andsF,
    List.map_cons, List.map_nil, trF_isOp2F, trF_memF, trF_allIn, trF_allF, trF_impF,
    trF_app2F, trT_varT, trF_notF, trF_eqF, trF_ltF, trF_orF, trF_exIn, trF_leF, trT_powT,
    trF_andF, trT_empT, trT_omT]

theorem trF_boundedF (R lt S : Desk501.Tm) :
    trF (Desk501.boundedF R lt S) = Erdos501.FOL.boundedF (trT R) (trT lt) (trT S) := by
  simp only [Desk501.boundedF, Erdos501.FOL.boundedF, trF_exIn, trF_allIn, trF_andF,
    trF_ltF, trT_varT]

theorem trF_outerMeasureLtOneF (R plus lt zero one S : Desk501.Tm) :
    trF (Desk501.outerMeasureLtOneF R plus lt zero one S) =
      Erdos501.FOL.outerMeasureLtOneF (trT R) (trT plus) (trT lt) (trT zero) (trT one) (trT S) := by
  try simp only [Desk501.outerMeasureLtOneF, Erdos501.FOL.outerMeasureLtOneF, trF_exF, trF_andsF,
    List.map_cons, List.map_nil, trF_isFunF, trT_omT, trF_allIn, trF_allF, trF_impF, trF_appF,
    trT_varT, trF_ltF, trF_exIn, trF_succF, trF_app2F, trF_eqF, trF_leF, trT_empT, trF_andF,
    trF_exF, trF_orF]
  try dsimp only
  try simp only [Desk501.outerMeasureLtOneF, Erdos501.FOL.outerMeasureLtOneF, trF_exF, trF_andsF,
    List.map_cons, List.map_nil, trF_isFunF, trT_omT, trF_allIn, trF_allF, trF_impF, trF_appF,
    trT_varT, trF_ltF, trF_exIn, trF_succF, trF_app2F, trF_eqF, trF_leF, trT_empT, trF_andF,
    trF_exF, trF_orF]

theorem trF_infiniteF (X : Desk501.Tm) :
    trF (Desk501.infiniteF X) = Erdos501.FOL.infiniteF (trT X) := by
  simp only [Desk501.infiniteF, Erdos501.FOL.infiniteF, trF_exF, trF_andF, trF_isFunF,
    trT_omT, trT_omT, trF_allIn, trF_allF, trF_impF, trF_appF, trT_varT, trF_eqF]

theorem trF_independentF (A X : Desk501.Tm) :
    trF (Desk501.independentF A X) = Erdos501.FOL.independentF (trT A) (trT X) := by
  simp only [Desk501.independentF, Erdos501.FOL.independentF, trF_allIn, trF_impF, trF_notF,
    trF_eqF, trT_varT, trF_allF, trF_appF, trF_memF]

theorem trF_erdosPropertyF (R plus lt zero one : Desk501.Tm) :
    trF (Desk501.erdosPropertyF R plus lt zero one) =
      Erdos501.FOL.erdosPropertyF (trT R) (trT plus) (trT lt) (trT zero) (trT one) := by
  simp only [Desk501.erdosPropertyF, Erdos501.FOL.erdosPropertyF, trF_allF, trF_impF,
    trF_isFunF, trT_powT, trT_varT, trF_allIn, trF_appF, trF_andF, trF_boundedF,
    trF_outerMeasureLtOneF, trF_exIn, trF_infiniteF, trF_independentF]

theorem fin_clean_21 (n : ℕ) :
    (Fin.ofNat ((n + 1) + 1) (n + 1) : Fin ((n + 1) + 1)) = ⟨n + 1, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_clean_20 (n : ℕ) :
    (Fin.ofNat ((n + 1) + 1) n : Fin ((n + 1) + 1)) = ⟨n, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_clean_32 (n : ℕ) :
    (Fin.ofNat (((n + 1) + 1) + 1) (n + 2) : Fin (((n + 1) + 1) + 1)) =
      ⟨n + 2, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_clean_30 (n : ℕ) :
    (Fin.ofNat (((n + 1) + 1) + 1) n : Fin (((n + 1) + 1) + 1)) = ⟨n, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_clean_31 (n : ℕ) :
    (Fin.ofNat (((n + 1) + 1) + 1) (n + 1) : Fin (((n + 1) + 1) + 1)) =
      ⟨n + 1, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_clean_43 (n : ℕ) :
    (Fin.ofNat ((((n + 1) + 1) + 1) + 1) (n + 3) : Fin ((((n + 1) + 1) + 1) + 1)) =
      ⟨n + 3, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_clean_41 (n : ℕ) :
    (Fin.ofNat ((((n + 1) + 1) + 1) + 1) (n + 1) : Fin ((((n + 1) + 1) + 1) + 1)) =
      ⟨n + 1, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_clean_40 (n : ℕ) :
    (Fin.ofNat ((((n + 1) + 1) + 1) + 1) n : Fin ((((n + 1) + 1) + 1) + 1)) =
      ⟨n, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_clean_54 (n : ℕ) :
    (Fin.ofNat (((((n + 1) + 1) + 1) + 1) + 1) (n + 4) :
        Fin (((((n + 1) + 1) + 1) + 1) + 1)) = ⟨n + 4, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_clean_52 (n : ℕ) :
    (Fin.ofNat (((((n + 1) + 1) + 1) + 1) + 1) (n + 2) :
        Fin (((((n + 1) + 1) + 1) + 1) + 1)) = ⟨n + 2, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt (by omega)

theorem collectionAxiom_clean (n : ℕ) (ψ : Desk501.L.BoundedFormula Empty (n + 2)) :
    Desk501.collectionAxiom n ψ =
      (        BoundedFormula.alls (n := n + 1) <|
        BoundedFormula.imp
        (BoundedFormula.all (BoundedFormula.imp (Relations.boundedFormula₂ (Unit.unit : Desk501.L.Relations 2) (Term.var (Sum.inr ⟨n + 1, by omega⟩)) (Term.var (Sum.inr ⟨n, by omega⟩))) (BoundedFormula.ex (ψ.liftAt 1 n))))
        (BoundedFormula.ex
        ((BoundedFormula.all (BoundedFormula.imp (Relations.boundedFormula₂ (Unit.unit : Desk501.L.Relations 2) (Term.var (Sum.inr ⟨n + 2, by omega⟩)) (Term.var (Sum.inr ⟨n, by omega⟩))) (BoundedFormula.ex ((Relations.boundedFormula₂ (Unit.unit : Desk501.L.Relations 2) (Term.var (Sum.inr ⟨n + 3, by omega⟩)) (Term.var (Sum.inr ⟨n + 1, by omega⟩))) ⊓ (ψ.liftAt 2 n))))) ⊓
        (BoundedFormula.all (BoundedFormula.imp (Relations.boundedFormula₂ (Unit.unit : Desk501.L.Relations 2) (Term.var (Sum.inr ⟨n + 2, by omega⟩)) (Term.var (Sum.inr ⟨n + 1, by omega⟩))) (BoundedFormula.ex ((Relations.boundedFormula₂ (Unit.unit : Desk501.L.Relations 2) (Term.var (Sum.inr ⟨n + 3, by omega⟩)) (Term.var (Sum.inr ⟨n, by omega⟩))) ⊓ (BoundedFormula.ex ((Term.bdEqual (Term.var (Sum.inr ⟨n + 4, by omega⟩)) (Term.var (Sum.inr ⟨n + 2, by omega⟩))) ⊓ (ψ.liftAt 3 n)))))))))
) := by
  unfold Desk501.collectionAxiom
  simp only [fin_clean_21, fin_clean_20, fin_clean_32, fin_clean_30, fin_clean_31,
    fin_clean_43, fin_clean_41, fin_clean_40, fin_clean_54, fin_clean_52]

theorem onSentence_collectionAxiom (n : ℕ) (ψ : Desk501.L.BoundedFormula Empty (n + 2)) :
    trS (Desk501.collectionAxiom n ψ) =
      Erdos501.FOL.collectionAxiom n (deskEquiv.toLHom.onBoundedFormula ψ) := by
  rw [collectionAxiom_clean]
  simp only [trS, LHom.onSentence, LHom.onFormula, Erdos501.FOL.collectionAxiom,
    onBF_alls, onBF_imp, onBF_all, onBF_ex, onBF_inf, onBF_rel₂, onTerm_var, onBF_liftAt,
    onBF_bdEqual, toLHom_onRelation_two]


theorem onSentence_axiomOfEmptyset :
    trS Desk501.axiomOfEmptyset = Erdos501.FOL.axiomOfEmptyset := by
  simp only [Desk501.axiomOfEmptyset, Erdos501.FOL.axiomOfEmptyset, trS_toSentence,
    trF_allF, trF_notF, trF_memF, trT_varT, trT_empT]

theorem onSentence_axiomOfOrderedPairs :
    trS Desk501.axiomOfOrderedPairs = Erdos501.FOL.axiomOfOrderedPairs := by
  simp only [Desk501.axiomOfOrderedPairs, Erdos501.FOL.axiomOfOrderedPairs, trS_toSentence,
    trF_allF, trF_iffF, trF_eqF, trT_pairT, trF_andF, trT_varT]

theorem onSentence_axiomOfExtensionality :
    trS Desk501.axiomOfExtensionality = Erdos501.FOL.axiomOfExtensionality := by
  simp only [Desk501.axiomOfExtensionality, Erdos501.FOL.axiomOfExtensionality, trS_toSentence,
    trF_allF, trF_impF, trF_iffF, trF_memF, trF_eqF, trT_varT]

theorem onSentence_axiomOfUnion :
    trS Desk501.axiomOfUnion = Erdos501.FOL.axiomOfUnion := by
  simp only [Desk501.axiomOfUnion, Erdos501.FOL.axiomOfUnion, trS_toSentence,
    trF_allF, trF_iffF, trF_memF, trT_unionT, trF_exF, trF_andF, trT_varT]

theorem onSentence_axiomOfPowerset :
    trS Desk501.axiomOfPowerset = Erdos501.FOL.axiomOfPowerset := by
  simp only [Desk501.axiomOfPowerset, Erdos501.FOL.axiomOfPowerset, trS_toSentence,
    trF_allF, trF_iffF, trF_memF, trT_powT, trF_impF, trT_varT]

theorem onSentence_axiomOfInfinity :
    trS Desk501.axiomOfInfinity = Erdos501.FOL.axiomOfInfinity := by
  simp only [Desk501.axiomOfInfinity, Erdos501.FOL.axiomOfInfinity, trS_toSentence,
    trF_andF, trF_memF, trT_empT, trT_omT, trF_allF, trF_impF, trF_exF, trF_ordF, trF_eqF,
    trF_subsetF, trT_varT, trT_empT, trT_omT]

theorem onSentence_axiomOfRegularity :
    trS Desk501.axiomOfRegularity = Erdos501.FOL.axiomOfRegularity := by
  simp only [Desk501.axiomOfRegularity, Erdos501.FOL.axiomOfRegularity, trS_toSentence,
    trF_allF, trF_impF, trF_notF, trF_eqF, trF_exF, trF_andF, trF_memF, trT_varT, trT_empT]

theorem onSentence_zornsLemma :
    trS Desk501.zornsLemma = Erdos501.FOL.zornsLemma := by
  simp only [Desk501.zornsLemma, Erdos501.FOL.zornsLemma, trS_toSentence,
    trF_allF, trF_impF, trF_andF, trF_subsetF, trF_memF, trF_orF, trT_unionT, trF_exF,
    trF_eqF, trT_varT, trT_empT, trF_notF]

theorem onSentence_Erdos501 :
    trS Desk501.Erdos501 = Erdos501.FOL.Erdos501 := by
  simp only [Desk501.Erdos501, Erdos501.FOL.Erdos501, trS_toSentence, trF_allF, trF_impF,
    trF_completeOrderedFieldF, trF_erdosPropertyF, trT_varT]

theorem onSentence_not (φ : Desk501.L.Sentence) :
    trS (BoundedFormula.not φ) = BoundedFormula.not (trS φ) := rfl

theorem onSentence_not_Erdos501 :
    trS (BoundedFormula.not Desk501.Erdos501) = BoundedFormula.not Erdos501.FOL.Erdos501 := by
  rw [onSentence_not, onSentence_Erdos501]

theorem onSentence_image_range_collectionAxiom (n : ℕ) :
    deskEquiv.toLHom.onSentence '' Set.range (Desk501.collectionAxiom n) =
      Set.range (Erdos501.FOL.collectionAxiom n) := by
  rw [← Set.range_comp]
  have h : (deskEquiv.toLHom.onSentence ∘ Desk501.collectionAxiom n) =
      (Erdos501.FOL.collectionAxiom n) ∘ fun ψ =>
        deskEquiv.toLHom.onBoundedFormula ψ := by
    funext ψ
    exact onSentence_collectionAxiom n ψ
  rw [h, Set.range_comp]
  have hsurj : Function.Surjective (fun ψ : Desk501.L.BoundedFormula Empty (n + 2) =>
      deskEquiv.toLHom.onBoundedFormula ψ) := by
    intro ψ
    refine ⟨deskEquiv.invLHom.onBoundedFormula ψ, ?_⟩
    change (deskEquiv.toLHom.onBoundedFormula ∘ deskEquiv.invLHom.onBoundedFormula) ψ = ψ
    rw [← LHom.comp_onBoundedFormula, deskEquiv.right_inv, LHom.id_onBoundedFormula]
    rfl
  rw [Set.range_eq_univ.mpr hsurj]
  exact Set.image_univ

theorem onTheory_ZFC :
    deskEquiv.toLHom.onTheory Desk501.ZFC = Erdos501.FOL.ZFC := by
  simp only [Desk501.ZFC, Erdos501.FOL.ZFC, LHom.onTheory]
  rw [Set.image_union]
  congr 1
  · simp only [Set.image_insert_eq, Set.image_singleton, onSentence_axiomOfEmptyset,
      onSentence_axiomOfOrderedPairs, onSentence_axiomOfExtensionality, onSentence_axiomOfUnion,
      onSentence_axiomOfPowerset, onSentence_axiomOfInfinity, onSentence_axiomOfRegularity,
      onSentence_zornsLemma]
  · rw [Set.image_iUnion]
    congr 1
    funext n
    exact onSentence_image_range_collectionAxiom n

noncomputable def claim : Prop :=
  (¬ (Desk501.ZFC ⊨ᵇ Desk501.Erdos501)) ∧ (¬ (Desk501.ZFC ⊨ᵇ ∼Desk501.Erdos501)) ∧
    ∀ A : ℝ → Set ℝ, (∀ x, IsClosed (A x)) → (∀ x, volume (A x) < 1) →
      ∃ X : Finset ℝ, X.card = 3 ∧ (X : Set ℝ).Pairwise (fun x y => x ∉ A y)

theorem desk_models_imp (h : Desk501.ZFC ⊨ᵇ Desk501.Erdos501) :
    Erdos501.FOL.ZFC ⊨ᵇ Erdos501.FOL.Erdos501 := by
  rw [Theory.models_sentence_iff] at h ⊢
  intro M
  letI := deskEquiv.toLHom.reduct M
  have hZ : M ⊨ Desk501.ZFC := by
    have h1 : M ⊨ deskEquiv.toLHom.onTheory Desk501.ZFC := by
      rw [onTheory_ZFC]
      exact M.is_model
    exact (LHom.onTheory_model (M := (M : Type)) (φ := deskEquiv.toLHom)
      (T := Desk501.ZFC)).1 h1
  have hs : M ⊨ Desk501.Erdos501 := h (Theory.ModelType.of Desk501.ZFC M)
  have hlib : M ⊨ deskEquiv.toLHom.onSentence Desk501.Erdos501 :=
    (LHom.realize_onSentence (M := (M : Type)) (φ := deskEquiv.toLHom) (ψ := Desk501.Erdos501)).2 hs
  rw [show deskEquiv.toLHom.onSentence Desk501.Erdos501 = Erdos501.FOL.Erdos501
    from onSentence_Erdos501] at hlib
  exact hlib

theorem desk_models_not_imp (h : Desk501.ZFC ⊨ᵇ ∼Desk501.Erdos501) :
    Erdos501.FOL.ZFC ⊨ᵇ ∼Erdos501.FOL.Erdos501 := by
  rw [Theory.models_sentence_iff] at h ⊢
  intro M
  letI := deskEquiv.toLHom.reduct M
  have hZ : M ⊨ Desk501.ZFC := by
    have h1 : M ⊨ deskEquiv.toLHom.onTheory Desk501.ZFC := by
      rw [onTheory_ZFC]
      exact M.is_model
    exact (LHom.onTheory_model (M := (M : Type)) (φ := deskEquiv.toLHom)
      (T := Desk501.ZFC)).1 h1
  have hs : M ⊨ ∼Desk501.Erdos501 := h (Theory.ModelType.of Desk501.ZFC M)
  have hlib : M ⊨ deskEquiv.toLHom.onSentence (∼Desk501.Erdos501) :=
    (LHom.realize_onSentence (M := (M : Type)) (φ := deskEquiv.toLHom) (ψ := ∼Desk501.Erdos501)).2 hs
  rw [show deskEquiv.toLHom.onSentence (∼Desk501.Erdos501) = ∼Erdos501.FOL.Erdos501
    from onSentence_not_Erdos501] at hlib
  exact hlib


theorem inv_comp_to_sentence (φ : Desk501.L.Sentence) :
    deskEquiv.invLHom.onSentence (deskEquiv.toLHom.onSentence φ) = φ := by
  change (deskEquiv.invLHom.onBoundedFormula ∘ deskEquiv.toLHom.onBoundedFormula) φ = φ
  rw [← LHom.comp_onBoundedFormula, deskEquiv.left_inv, LHom.id_onBoundedFormula]
  rfl

theorem inv_onSentence_Erdos501 :
    deskEquiv.invLHom.onSentence Erdos501.FOL.Erdos501 = Desk501.Erdos501 := by
  rw [← onSentence_Erdos501]
  exact inv_comp_to_sentence Desk501.Erdos501

theorem inv_onSentence_not (φ : Erdos501.FOL.L.Sentence) :
    deskEquiv.invLHom.onSentence (BoundedFormula.not φ) =
      BoundedFormula.not (deskEquiv.invLHom.onSentence φ) := rfl

theorem inv_onSentence_not_Erdos501 :
    deskEquiv.invLHom.onSentence (BoundedFormula.not Erdos501.FOL.Erdos501) =
      BoundedFormula.not Desk501.Erdos501 := by
  rw [inv_onSentence_not, inv_onSentence_Erdos501]

theorem inv_comp_to_theory (T : Desk501.L.Theory) :
    deskEquiv.invLHom.onTheory (deskEquiv.toLHom.onTheory T) = T := by
  simp only [LHom.onTheory]
  rw [Set.image_image]
  rw [show (fun x => deskEquiv.invLHom.onSentence (deskEquiv.toLHom.onSentence x)) = id from
    funext fun x => inv_comp_to_sentence x]
  exact Set.image_id T

theorem inv_onTheory_ZFC :
    deskEquiv.invLHom.onTheory Erdos501.FOL.ZFC = Desk501.ZFC := by
  rw [← onTheory_ZFC]
  exact inv_comp_to_theory Desk501.ZFC

theorem lib_models_imp (h : Erdos501.FOL.ZFC ⊨ᵇ Erdos501.FOL.Erdos501) :
    Desk501.ZFC ⊨ᵇ Desk501.Erdos501 := by
  rw [Theory.models_sentence_iff] at h ⊢
  intro M
  letI := deskEquiv.invLHom.reduct M
  have hZ : M ⊨ Erdos501.FOL.ZFC := by
    have h1 : M ⊨ deskEquiv.invLHom.onTheory Erdos501.FOL.ZFC := by
      rw [inv_onTheory_ZFC]
      exact M.is_model
    exact (LHom.onTheory_model (M := (M : Type)) (φ := deskEquiv.invLHom)
      (T := Erdos501.FOL.ZFC)).1 h1
  have hs : M ⊨ Erdos501.FOL.Erdos501 := h (Theory.ModelType.of Erdos501.FOL.ZFC M)
  have hlib : M ⊨ deskEquiv.invLHom.onSentence Erdos501.FOL.Erdos501 :=
    (LHom.realize_onSentence (M := (M : Type)) (φ := deskEquiv.invLHom)
      (ψ := Erdos501.FOL.Erdos501)).2 hs
  rw [show deskEquiv.invLHom.onSentence Erdos501.FOL.Erdos501 = Desk501.Erdos501
    from inv_onSentence_Erdos501] at hlib
  exact hlib

theorem lib_models_not_imp (h : Erdos501.FOL.ZFC ⊨ᵇ ∼Erdos501.FOL.Erdos501) :
    Desk501.ZFC ⊨ᵇ ∼Desk501.Erdos501 := by
  rw [Theory.models_sentence_iff] at h ⊢
  intro M
  letI := deskEquiv.invLHom.reduct M
  have hZ : M ⊨ Erdos501.FOL.ZFC := by
    have h1 : M ⊨ deskEquiv.invLHom.onTheory Erdos501.FOL.ZFC := by
      rw [inv_onTheory_ZFC]
      exact M.is_model
    exact (LHom.onTheory_model (M := (M : Type)) (φ := deskEquiv.invLHom)
      (T := Erdos501.FOL.ZFC)).1 h1
  have hs : M ⊨ ∼Erdos501.FOL.Erdos501 := h (Theory.ModelType.of Erdos501.FOL.ZFC M)
  have hlib : M ⊨ deskEquiv.invLHom.onSentence (∼Erdos501.FOL.Erdos501) :=
    (LHom.realize_onSentence (M := (M : Type)) (φ := deskEquiv.invLHom)
      (ψ := ∼Erdos501.FOL.Erdos501)).2 hs
  rw [show deskEquiv.invLHom.onSentence (∼Erdos501.FOL.Erdos501) = ∼Desk501.Erdos501
    from inv_onSentence_not_Erdos501] at hlib
  exact hlib

theorem claim_imp (h : Desk501.claim) :
    (¬ (Erdos501.FOL.ZFC ⊨ᵇ Erdos501.FOL.Erdos501)) ∧
      (¬ (Erdos501.FOL.ZFC ⊨ᵇ ∼Erdos501.FOL.Erdos501)) ∧
      (∀ A : ℝ → Set ℝ, (∀ x, IsClosed (A x)) → (∀ x, volume (A x) < 1) →
        ∃ X : Finset ℝ, X.card = 3 ∧ (X : Set ℝ).Pairwise (fun x y => x ∉ A y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlib
    exact h.1 (lib_models_imp hlib)
  · intro hlib
    exact h.2.1 (lib_models_not_imp hlib)
  · intro A hA hvol
    exact Erdos501.erdos501_three A hA hvol

end Desk501
