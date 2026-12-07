import Conjectures.Erdos.P501V2.Flypitch4.Zfc

open Fol

namespace Flypitch.Erdos501




abbrev Fm : Type 1 := ∀ n : ℕ, bounded_formula L_ZFC n


abbrev Tm : Type 1 := ∀ n : ℕ, bounded_term L_ZFC n



def varT (ℓ : ℕ) : Tm := fun n =>
  if h : ℓ < n then bd_var ⟨n - 1 - ℓ, by omega⟩ else emptyset'


def empT : Tm := fun _ => emptyset'


def omT : Tm := fun _ => omega'


def powT (t : Tm) : Tm := fun n => Powerset (t n)


def pairT (s t : Tm) : Tm := fun n => pair' (s n) (t n)


def memF (s t : Tm) : Fm := fun n => mem' (s n) (t n)


def eqF (s t : Tm) : Fm := fun n => bd_equal (s n) (t n)

def andF (φ ψ : Fm) : Fm := fun n => bd_and (φ n) (ψ n)
def orF (φ ψ : Fm) : Fm := fun n => bd_or (φ n) (ψ n)
def impF (φ ψ : Fm) : Fm := fun n => bd_imp (φ n) (ψ n)
def iffF (φ ψ : Fm) : Fm := fun n => bd_biimp (φ n) (ψ n)
def notF (φ : Fm) : Fm := fun n => bd_not (φ n)


def allF (φ : ℕ → Fm) : Fm := fun n => bd_all (φ n (n + 1))


def exF (φ : ℕ → Fm) : Fm := fun n => bd_ex (φ n (n + 1))


def allIn (t : Tm) (φ : ℕ → Fm) : Fm := allF fun x => impF (memF (varT x) t) (φ x)


def exIn (t : Tm) (φ : ℕ → Fm) : Fm := exF fun x => andF (memF (varT x) t) (φ x)


def andsF : List Fm → Fm
  | [] => notF (fun _ => bd_falsum)
  | [φ] => φ
  | φ :: φs => andF φ (andsF φs)


def toSentence (φ : Fm) : sentence L_ZFC := φ 0





def ltF (lt x y : Tm) : Fm := memF (pairT x y) lt


def leF (lt x y : Tm) : Fm := orF (ltF lt x y) (eqF x y)


def appF (f x y : Tm) : Fm := memF (pairT x y) f


def app2F (op x y z : Tm) : Fm := memF (pairT (pairT x y) z) op



def isFunF (dom cod f : Tm) : Fm :=
  allIn dom fun x => exIn cod fun y =>
    andF (appF f (varT x) (varT y))
      (allF fun y' => impF (appF f (varT x) (varT y')) (eqF (varT y') (varT y)))



def isOp2F (R op : Tm) : Fm :=
  allIn R fun x => allIn R fun y => exIn R fun z =>
    andF (app2F op (varT x) (varT y) (varT z))
      (allF fun z' => impF (app2F op (varT x) (varT y) (varT z')) (eqF (varT z') (varT z)))


def succF (n m : Tm) : Fm :=
  allF fun z => iffF (memF (varT z) m) (orF (memF (varT z) n) (eqF (varT z) n))







def CompleteOrderedFieldF (R plus times lt zero one : Tm) : Fm :=
  andsF [
    isOp2F R plus,
    isOp2F R times,
    memF zero R,
    memF one R,
    
    allIn R fun x => allIn R fun y => allIn R fun z =>
      allF fun u => allF fun v => allF fun w => allF fun w' =>
        impF (app2F plus (varT x) (varT y) (varT u))
          (impF (app2F plus (varT u) (varT z) (varT v))
            (impF (app2F plus (varT y) (varT z) (varT w))
              (impF (app2F plus (varT x) (varT w) (varT w'))
                (eqF (varT v) (varT w'))))),
    
    allIn R fun x => allIn R fun y => allF fun u =>
      impF (app2F plus (varT x) (varT y) (varT u))
        (app2F plus (varT y) (varT x) (varT u)),
    
    allIn R fun x => app2F plus (varT x) zero (varT x),
    
    allIn R fun x => exIn R fun y => app2F plus (varT x) (varT y) zero,
    
    allIn R fun x => allIn R fun y => allIn R fun z =>
      allF fun u => allF fun v => allF fun w => allF fun w' =>
        impF (app2F times (varT x) (varT y) (varT u))
          (impF (app2F times (varT u) (varT z) (varT v))
            (impF (app2F times (varT y) (varT z) (varT w))
              (impF (app2F times (varT x) (varT w) (varT w'))
                (eqF (varT v) (varT w'))))),
    
    allIn R fun x => allIn R fun y => allF fun u =>
      impF (app2F times (varT x) (varT y) (varT u))
        (app2F times (varT y) (varT x) (varT u)),
    
    allIn R fun x => app2F times (varT x) one (varT x),
    
    allIn R fun x => impF (notF (eqF (varT x) zero))
      (exIn R fun y => app2F times (varT x) (varT y) one),
    
    notF (eqF zero one),
    
    allIn R fun x => allIn R fun y => allIn R fun z =>
      allF fun u => allF fun v => allF fun w => allF fun t => allF fun t' =>
        impF (app2F plus (varT y) (varT z) (varT u))
          (impF (app2F times (varT x) (varT u) (varT v))
            (impF (app2F times (varT x) (varT y) (varT w))
              (impF (app2F times (varT x) (varT z) (varT t))
                (impF (app2F plus (varT w) (varT t) (varT t'))
                  (eqF (varT v) (varT t')))))),
    
    allIn R fun x => notF (ltF lt (varT x) (varT x)),
    
    allIn R fun x => allIn R fun y => allIn R fun z =>
      impF (ltF lt (varT x) (varT y))
        (impF (ltF lt (varT y) (varT z)) (ltF lt (varT x) (varT z))),
    
    allIn R fun x => allIn R fun y =>
      orF (ltF lt (varT x) (varT y))
        (orF (eqF (varT x) (varT y)) (ltF lt (varT y) (varT x))),
    
    allIn R fun x => allIn R fun y => allIn R fun z => allF fun u => allF fun v =>
      impF (ltF lt (varT x) (varT y))
        (impF (app2F plus (varT x) (varT z) (varT u))
          (impF (app2F plus (varT y) (varT z) (varT v)) (ltF lt (varT u) (varT v)))),
    
    allIn R fun x => allIn R fun y => allF fun u =>
      impF (ltF lt zero (varT x))
        (impF (ltF lt zero (varT y))
          (impF (app2F times (varT x) (varT y) (varT u)) (ltF lt zero (varT u)))),
    
    allIn (powT R) fun S =>
      impF (notF (eqF (varT S) empT))
        (impF (exIn R fun b => allIn (varT S) fun s => leF lt (varT s) (varT b))
          (exIn R fun u =>
            andF (allIn (varT S) fun s => leF lt (varT s) (varT u))
              (allIn R fun v =>
                impF (allIn (varT S) fun s => leF lt (varT s) (varT v))
                  (leF lt (varT u) (varT v)))))
  ]





def BoundedF (R lt S : Tm) : Fm :=
  exIn R fun m₁ => exIn R fun m₂ => allIn S fun y =>
    andF (ltF lt (varT m₁) (varT y)) (ltF lt (varT y) (varT m₂))






def OuterMeasureLtOneF (R plus lt zero one S : Tm) : Fm :=
  exF fun a => exF fun b => exF fun s => andsF [
    isFunF omT R (varT a),
    isFunF omT R (varT b),
    isFunF omT R (varT s),
    
    allIn omT fun n => allF fun u => allF fun v =>
      impF (appF (varT a) (varT n) (varT u))
        (impF (appF (varT b) (varT n) (varT v)) (ltF lt (varT u) (varT v))),
    
    allIn S fun y => exIn omT fun n => exF fun u => exF fun v =>
      andF (appF (varT a) (varT n) (varT u))
        (andF (appF (varT b) (varT n) (varT v))
          (andF (ltF lt (varT u) (varT y)) (ltF lt (varT y) (varT v)))),
    
    appF (varT s) empT zero,
    
    allIn omT fun n => allF fun m => impF (succF (varT n) (varT m))
      (allF fun u => allF fun v => allF fun w => allF fun w' => allF fun t => allF fun t' =>
        impF (appF (varT a) (varT n) (varT u))
          (impF (appF (varT b) (varT n) (varT v))
            (impF (appF (varT s) (varT n) (varT w))
              (impF (appF (varT s) (varT m) (varT w'))
                (impF (app2F plus (varT w') (varT u) (varT t))
                  (impF (app2F plus (varT w) (varT v) (varT t'))
                    (eqF (varT t) (varT t')))))))),
    
    exIn R fun r => andF (ltF lt (varT r) one)
      (allIn omT fun n => allF fun w =>
        impF (appF (varT s) (varT n) (varT w)) (leF lt (varT w) (varT r)))
  ]


def InfiniteF (X : Tm) : Fm :=
  exF fun f => andF (isFunF omT X (varT f))
    (allIn omT fun n => allIn omT fun m => allF fun u =>
      impF (appF (varT f) (varT n) (varT u))
        (impF (appF (varT f) (varT m) (varT u)) (eqF (varT n) (varT m))))



def IndependentF (A X : Tm) : Fm :=
  allIn X fun x => allIn X fun y => impF (notF (eqF (varT x) (varT y)))
    (allF fun Ay => impF (appF A (varT y) (varT Ay)) (notF (memF (varT x) (varT Ay))))




def ErdosPropertyF (R plus lt zero one : Tm) : Fm :=
  allF fun A => impF (isFunF R (powT R) (varT A))
    (impF (allIn R fun x => allF fun Ax => impF (appF (varT A) (varT x) (varT Ax))
        (andF (BoundedF R lt (varT Ax)) (OuterMeasureLtOneF R plus lt zero one (varT Ax))))
      (exIn (powT R) fun X => andF (InfiniteF (varT X)) (IndependentF (varT A) (varT X))))




def Erdos501_f : sentence L_ZFC :=
  toSentence <|
    allF fun R => allF fun plus => allF fun times => allF fun lt => allF fun zeroR => allF fun oneR =>
      impF (CompleteOrderedFieldF (varT R) (varT plus) (varT times) (varT lt) (varT zeroR) (varT oneR))
        (ErdosPropertyF (varT R) (varT plus) (varT lt) (varT zeroR) (varT oneR))










def Erdos501_ex_f : sentence L_ZFC :=
  toSentence <|
    exF fun R => exF fun plus => exF fun times => exF fun lt => exF fun zeroR => exF fun oneR =>
      andF (CompleteOrderedFieldF (varT R) (varT plus) (varT times) (varT lt) (varT zeroR) (varT oneR))
        (ErdosPropertyF (varT R) (varT plus) (varT lt) (varT zeroR) (varT oneR))

end Flypitch.Erdos501
