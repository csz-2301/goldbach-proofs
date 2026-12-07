import Mathlib
import Conjectures.Goldbach.LiouvilleReflectedMoments

/-!
L-goldbach-blue-reflected-damped-moebius-prefixes.

Source: the verified module Conjectures.Goldbach.LiouvilleReflectedMoments by zhenlongyuan.
Its final assembly proves the Blue bound with budget scale N; one intermediate step of that
assembly already bounds every damped Moebius layer by scale N / 4, which is this task with
the constant 1/4.  The three assembly steps below are verbatim copies of
GoldbachOffline.BlueAggregateBudget.blue_of_signed_and_fourth_budget,
GoldbachOffline.BlueSignedOnly.blue_of_raw_signed_budget and
GoldbachOffline.BlueDyadicOnly.blue_of_dyadic_cancellation from that module, with their
conclusion Blue replaced by hvTarget.  The first step replaces blue_of_centered_moment_budget:
it keeps the single layer a = 1 of the centered moment budget at l = 0, q = d = 1, r = 0 and
uses the public lemma muLayer_le_centered_moments.  The analytic input is the same as in
blue_from_two_tight_groups: dyadicCancellation_of_tight_polylog_progressions applied to
tight_half_plane_of_pinned_GRH, genuine_tight_polylog_of_two_groups, tight_first_group and
tight_second_group.
-/

section
open Finset ArithmeticFunction
namespace GoldbachOffline.BlueInterface
open DampedLayers
def hvTarget:Prop:= ∃ N₀:ℕ, ∀ N≥ N₀,Even N-> ∀ u:ℕ,u≤ N-> ∀ t:ℝ,0≤ t->t≤ 1->
  |muLayer N 0 u 1 0 1 t| <=scale N/4
end GoldbachOffline.BlueInterface
end

section
open Finset ArithmeticFunction
namespace GoldbachOffline.BlueMoments
open DampedLayers BlueInterface SparseCutoffInterface ReflectedSieveEndgame SignedWindows
open CenteredMomentBudget
theorem hv_centered_moment : ∃ A:ℝ,0< A/\
    ((∃ N₀:ℕ, ∀ N≥ N₀,Even N->
      ∀ l u:ℕ,l≤ u->u≤ N-> ∀ q d:ℕ,0< q->0< d->
        (q:ℝ)<=Real.log ((N:ℝ)+2)->(d:ℝ)<=Real.log ((N:ℝ)+2)->Nat.Coprime N d->
        ∀ r:ℕ,r< q->Nat.Coprime q r-> ∃ J:ℕ->ℝ,
          (∀ a∈Icc 1 (thinCutoff A N),Nat.Coprime N (d*a)->0< J a)/\
          (∑ a∈(Icc 1 (thinCutoff A N)).filter (fun a=>Nat.Coprime N (d*a)),
            layerMomentCost N l u q r (d*a) (J a))<=scale N/4)->hvTarget):=by
  classical
  obtain ⟨A,hA,M,hTail⟩ :=eventual_thin_cutoff
  refine ⟨A,hA,?_⟩
  rintro ⟨N₀,hInput⟩
  refine ⟨max (max M N₀) 1,fun N hN hEven u huN t ht0 ht1=> ?_⟩
  have hNM:M<=N:=(le_max_left M N₀).trans ((le_max_left _ 1).trans hN)
  have hNN:N₀<=N:=(le_max_right M N₀).trans ((le_max_left _ 1).trans hN)
  have hN1:1<=N:=(le_max_right _ 1).trans hN
  obtain ⟨hK,_,_,_⟩ :=hTail N hNM
  have hlog:(1:ℝ)<=Real.log ((N:ℝ)+2):=by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3:(3:ℝ)<=(N:ℝ)+2:=by
      have h1:(1:ℝ)<=(N:ℝ):=by exact_mod_cast hN1
      linarith
    have he:=Real.exp_one_lt_d9
    linarith
  have hlog1:((1:ℕ):ℝ)<=Real.log ((N:ℝ)+2):=by rw [Nat.cast_one];exact hlog
  obtain ⟨J,hJ,hB⟩ :=hInput N hNN hEven 0 u (Nat.zero_le u) huN 1 1 Nat.one_pos Nat.one_pos
    hlog1 hlog1 (Nat.coprime_one_right N) 0 Nat.one_pos (Nat.coprime_one_left 0)
  have h1K:(1:ℕ)∈Icc 1 (thinCutoff A N):=mem_Icc.mpr ⟨le_rfl,hK⟩
  have hU1:Nat.Coprime N (1*1):=by rw [mul_one];exact Nat.coprime_one_right N
  have hJ1:0< J 1:=hJ 1 h1K hU1
  have hLayer:|muLayer N 0 u 1 0 1 t| <=layerMomentCost N 0 u 1 0 (1*1) (J 1):=by
    rw [mul_one];exact muLayer_le_centered_moments hJ1 ht0 ht1
  have hmem:(1:ℕ)∈(Icc 1 (thinCutoff A N)).filter (fun a=>Nat.Coprime N (1*a)):=
    mem_filter.mpr ⟨h1K,hU1⟩
  have hnonneg : ∀ a∈(Icc 1 (thinCutoff A N)).filter (fun a=>Nat.Coprime N (1*a)),
      0<=layerMomentCost N 0 u 1 0 (1*a) (J a):=by
    intro a ha
    obtain ⟨haI,haU⟩ :=mem_filter.mp ha
    exact (abs_nonneg _).trans (muLayer_le_centered_moments (t:=0) (hJ a haI haU) le_rfl zero_le_one)
  exact hLayer.trans ((single_le_sum hnonneg hmem).trans hB)
end GoldbachOffline.BlueMoments
end

section
open Finset ArithmeticFunction
namespace GoldbachOffline.BlueAggregateBudget
open DampedLayers BlueInterface ReflectedSieveEndgame BlueMoments CenteredMomentBudget
open FourthMomentOnly AggregateScale TotientBudget
theorem hv_signed_and_fourth : ∃ A:ℝ,0< A/\
    ((∃ C₀ C₄:ℝ,0≤ C₀/\0≤ C₄/\ ∃ N₀:ℕ, ∀ N≥ N₀,Even N->
      ∀ l u:ℕ,l≤ u->u≤ N-> ∀ q d:ℕ,0< q->0< d->
      (q:ℝ)<=Real.log ((N:ℝ)+2)->(d:ℝ)<=Real.log ((N:ℝ)+2)->Nat.Coprime N d->
      ∀ r:ℕ,r< q->Nat.Coprime q r-> ∃ J:ℕ->ℝ,
        (∀ a∈Icc 1 (thinCutoff A N),Nat.Coprime N (d*a)->0< J a)/\
        signedBudget N l u q r d (thinCutoff A N) J<=scale N/8/\
        massBudget N l u q r d (thinCutoff A N)<=C₀*primeCount N/\
        fourthBudget N l u q r d (thinCutoff A N) J<=C₄*primeCount N/(loglog N)^2)->hvTarget):=by
  obtain ⟨A,hA,hB⟩ :=hv_centered_moment
  refine ⟨A,hA,?_⟩
  rintro ⟨C₀,C₄,hC₀,hC₄,N₀,hI⟩
  obtain ⟨T,_,hT⟩ :=exists_threshold_unsignedCost C₀ C₄ (1/8) hC₀ hC₄ (by norm_num)
  obtain ⟨M,hM⟩ :=eventually_loglog_ge T
  apply hB
  refine ⟨max N₀ M,fun N hN hEven l u hlu huN q d hq hd hql hdl hU r hr hrU=> ?_⟩
  obtain ⟨J,hJ,hS,h0,h4⟩ :=hI N ((le_max_left N₀ M).trans hN) hEven
    l u hlu huN q d hq hd hql hdl hU r hr hrU
  refine ⟨J,hJ,?_⟩
  let K:=thinCutoff A N
  have hP:0<=primeCount N:=by unfold primeCount;positivity
  have hUs:=hT (P:=primeCount N) (hM N ((le_max_right N₀ M).trans hN)) hP
    (massBudget_nonneg N l u q r d K) (fourthBudget_nonneg N l u q r d K J) h0 h4
  change (∑ a∈unitLayers N d K,layerMomentCost N l u q r (d*a) (J a))<=scale N/4
  have hscale:primeCount N/loglog N=scale N:=rfl
  rw [hscale] at hUs
  exact (layerCost_sum_le N l u q r d K J).trans (by linarith only [hS,hUs])
end GoldbachOffline.BlueAggregateBudget
end

section
open Finset Filter Real ArithmeticFunction
open scoped Classical
noncomputable section
namespace GoldbachOffline.BlueSignedOnly
open DampedLayers BlueInterface ReflectedSieveEndgame BlueAggregateBudget
open BlueUnsigned RawSigned
theorem hv_raw_signed : ∃ A:ℝ,0< A/\
    ((∃ N₀:ℕ, ∀ N≥ N₀,Even N->
      ∀ l u:ℕ,l≤ u->u≤ N-> ∀ q d:ℕ,0< q->0< d->
        (q:ℝ)<=Real.log ((N:ℝ)+2)->(d:ℝ)<=Real.log ((N:ℝ)+2)->Nat.Coprime N d->
        ∀ r:ℕ,r< q->Nat.Coprime q r->
        remainingSignedBudget N l u q r d (thinCutoff A N)<=scale N/48)->hvTarget):=by
  obtain ⟨A,hA,hClose⟩ :=hv_signed_and_fourth
  refine ⟨A,hA,?_⟩
  rintro ⟨NS,hS⟩
  obtain ⟨C₀,C₄,hC₀,hC₄,hU⟩ :=eventual_unsigned_budgets A
  obtain ⟨NU,hNU⟩ :=eventually_atTop.mp hU
  have hn:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hLog:=Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  obtain ⟨NL,hNL⟩ :=eventually_atTop.mp (hLog.eventually_ge_atTop 1)
  apply hClose
  refine ⟨C₀,C₄,hC₀,hC₄,max NU (max NS NL),?_⟩
  intro N hN hEven l u hlu huN q d hq hd hqs hds hND r hr hrc
  have hL₁:1<=Real.log (Real.log (N:ℝ)):=hNL N (by omega)
  have hL:0< Real.log (Real.log (N:ℝ)):=zero_lt_one.trans_le hL₁
  let K:=thinCutoff A N
  obtain ⟨J,hJ,hMom⟩ :=hNU N (by omega) q d r hq hd hqs hds hND hr hrc
  obtain ⟨hMass,hFourth⟩ :=hMom l u
  have hPos (a:ℕ) (ha:a∈Icc 1 K) (hND' : Nat.Coprime N (d*a)):0< J a:=
    (hJ a (mem_filter.mpr ⟨ha,hND'⟩)).2
  have hBound:signedBudget N l u q r d K J<=6*remainingSignedBudget N l u q r d K:=by
    unfold signedBudget remainingSignedBudget
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a ha
    exact centered_cost_le_raw _ _ _ hL (hJ a ha).1
  have hSigned:=hS N (by omega) hEven l u hlu huN q d hq hd hqs hds hND r hr hrc
  exact ⟨J,hPos,by linarith only [hBound,hSigned],hMass,hFourth⟩
end GoldbachOffline.BlueSignedOnly
end
end

section
open Finset Filter Real
open scoped Classical
noncomputable section
namespace GoldbachOffline.BlueDyadicOnly
open GoldbachOffline
open BlueInterface BlueSignedOnly BlueVMWindows BlueAggregateBudget ReflectedSieveEndgame
open FiniteSignedBudget DyadicBand DebtAbsorb AbsoluteLayers ThinError MassWindows WeightedWindows
theorem hv_dyadic (hD:DyadicCancellation):hvTarget:=by
  obtain ⟨C,c,hC,hc,hCancel⟩ :=hD
  obtain ⟨A,hA,hBlue⟩ :=hv_raw_signed
  obtain ⟨U,hU,hAbs⟩ :=eventually_abs_mass A
  have hn:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hL:=Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  apply hBlue
  apply eventually_atTop.mp
  filter_upwards [hCancel,hAbs,eventually_band,eventually_thin_error A 0 (by norm_num),
    eventually_less_than_budget A C U hC hU hc (show (0:ℝ)<1/48 by norm_num),
    hL.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)]
    with N hVM hMass hBand hSize hDebt hL1 hN2
  intro hEven l u hlu huN q d hq hd hqs hds hND r hr hrc
  have hlog:0< Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (show 1< N by omega))
  have hγ:0< Real.log (N:ℝ)/2:=by positivity
  have hγA:Real.log (N:ℝ)/2<=Real.log (cutoff N:ℝ):=(hBand.2.2 _ le_rfl).1
  have hη:0<=C/(Real.log (N:ℝ))^c:=by positivity
  have hF:=remainingSignedBudget_le_from_dyadic (K:=thinCutoff A N) (d:=d)
    hlu hBand.1 hN2 hγ hγA hη hL1 (U:=U*primeCount N)
    (fun j hj=>hMass q d r j hq hd hr hrc hqs hds hj) (by
      intro a ha j hj x hx hxn
      obtain ⟨ha',hUnit⟩ :=mem_filter.mp ha
      obtain ⟨ha1,haK⟩ :=mem_Icc.mp ha'
      exact hVM hEven q r (d*a) j x hq hr (Nat.mul_pos hd ha1) hrc.symm hUnit hqs
        (hSize.2.2.2.2 d a hds haK) hj hx hxn)
  exact hF.trans (hDebt.trans_eq (by ring))
end GoldbachOffline.BlueDyadicOnly
end
end

theorem GoldbachOffline.BlueInterface.hv_target_proved : GoldbachOffline.BlueInterface.hvTarget :=
  GoldbachOffline.BlueDyadicOnly.hv_dyadic
    (GoldbachOffline.BlueDyadicOnly.dyadicCancellation_of_tight_polylog_progressions
      GoldbachOffline.BlueDyadicOnly.tight_half_plane_of_pinned_GRH (c:=1/20) (by norm_num)
      (fun j hj k _ => GoldbachOffline.SparseMarkedAssembly.genuine_tight_polylog_of_two_groups hj
        (fun K _ => GoldbachOffline.SparseMarkedAssembly.tight_first_group hj k K)
        (fun K _ => GoldbachOffline.SparseMarkedAssembly.tight_second_group hj k K)))

theorem Conjectures.Goldbach.BlueReflectedDampedMoebiusPrefixes :
(
by
  classical
  exact
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let P := (Finset.range N).filter Nat.Prime
      ∀ u : ℕ, u ≤ N → ∀ t : ℝ, (1/2 : ℝ) ≤ t → t ≤ 1 →
        |∑ p ∈ P.filter (fun p => p ≤ u),
          (ArithmeticFunction.moebius (N-p) : ℝ) *
            t ^ ArithmeticFunction.cardFactors (N-p)| ≤
          (P.card : ℝ) / (4 * Real.log (Real.log ((N : ℝ) + 16)))
) := by
  obtain ⟨N₀,hN₀⟩ :=GoldbachOffline.BlueInterface.hv_target_proved
  refine ⟨max N₀ 4,le_max_right _ _,fun N hN hEven => ?_⟩
  intro P u huN t ht ht'
  have h:=hN₀ N ((le_max_left _ _).trans hN) hEven u huN t (by linarith) ht'
  have hset:GoldbachOffline.DampedLayers.selected N 0 u 1 0 1=P.filter (fun p => p ≤ u):=by
    ext p
    simp only [GoldbachOffline.DampedLayers.selected,P,Finset.mem_filter,Finset.mem_Ioc,
      Finset.mem_range,Nat.mod_one,one_pow,one_dvd,and_true]
    constructor
    · rintro ⟨⟨_,hpu⟩,hp,hpN⟩
      exact ⟨⟨hpN,hp⟩,hpu⟩
    · rintro ⟨⟨hpN,hp⟩,hpu⟩
      exact ⟨⟨hp.pos,hpu⟩,hp,hpN⟩
  have hmu:GoldbachOffline.DampedLayers.muLayer N 0 u 1 0 1 t=
      ∑ p ∈ P.filter (fun p => p ≤ u),
        (ArithmeticFunction.moebius (N-p) : ℝ) * t ^ ArithmeticFunction.cardFactors (N-p):=by
    unfold GoldbachOffline.DampedLayers.muLayer GoldbachOffline.DampedLayers.muDamped
    rw [hset]
    simp only [one_pow,Nat.div_one]
  have hscale:GoldbachOffline.BlueInterface.scale N/4=
      (P.card : ℝ) / (4 * Real.log (Real.log ((N : ℝ) + 16))):=by
    unfold GoldbachOffline.BlueInterface.scale
    rw [div_div,mul_comm (Real.log (Real.log ((N:ℝ)+16))) 4]
  rw [<-hmu,<-hscale]
  exact h
