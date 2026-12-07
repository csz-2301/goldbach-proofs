import Conjectures.Goldbach.LiouvilleReflectedMoments

open Finset Filter ArithmeticFunction
open GoldbachOffline
open BlueInterface BlueDyadicOnly SparseMarkedAssembly BlueAggregateBudget DampedLayers
open BlueVMWindows BlueSignedOnly AbsoluteLayers DyadicBand FiniteSignedBudget DebtAbsorb
open ThinError RawSigned WeightedWindows SignedWindows ReflectedSieveEndgame
open BlueUnsigned AggregateScale BlueMoments
open DebtScale LoglogScales
open scoped Topology

namespace GoldbachSquareLayers

private theorem checkedDyadic : DyadicCancellation := by
  apply dyadicCancellation_of_tight_polylog_progressions tight_half_plane_of_pinned_GRH
    (c := 1/20) (by norm_num)
  intro j hj k _
  exact genuine_tight_polylog_of_two_groups hj (fun K _ => tight_first_group hj k K) (fun K _ => tight_second_group hj k K)

section
open Real
private theorem prime_lower {N:ℕ} (hN:16<=N) :
    (N:ℝ)*Real.log 2/(2*Real.log N)<=primeCount N:=by
  have hNm:4<=N-1:=by omega
  have hlog:0< Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (show 1< N by omega))
  have hlog' : 0< Real.log ((N-1:ℕ):ℝ):=Real.log_pos (by exact_mod_cast (show 1< N-1 by omega))
  have hmono:Real.log ((N-1:ℕ):ℝ)<=Real.log (N:ℝ):=
    Real.log_le_log (by exact_mod_cast (show 0< N-1 by omega)) (by exact_mod_cast Nat.sub_le N 1)
  have hhalf:(N:ℝ)/2<=((N-1:ℕ):ℝ):=by
    have hreal:(N:ℝ)<=2*((N-1:ℕ):ℝ):=by exact_mod_cast (show N<=2*(N-1) by omega)
    linarith
  have hep:(range N).filter Nat.Prime=(N-1).primesLE:=by
    rw [Nat.primesLE_eq_filter_range,(show N-1+1=N by omega)]
  calc
    _=((N:ℝ)/2)*Real.log 2/Real.log N:=by ring
    _<=(((N-1:ℕ):ℝ)*Real.log 2)/Real.log N:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (Real.log_pos (by norm_num)).le) hlog.le
    _<=(((N-1:ℕ):ℝ)*Real.log 2)/Real.log ((N-1:ℕ):ℝ):=
      div_le_div_of_nonneg_left (by positivity) hlog' hmono
    _<=_:=by
      unfold primeCount
      rw [hep,Nat.primesLE_card_eq_primeCounting]
      exact Chebyshev.pi_ge_of_four_le hNm
private theorem squared_budget (A C U:ℝ) (hC:0<=C) (hU:0<=U)
    {c ε:ℝ} (hc:0< c) (hε:0< ε) : ∀ᶠ N:ℕ in atTop,
    3*(thinCutoff A N:ℝ)*scalarDebt N (cutoff N) (Real.log (N:ℝ)/2) (C/(Real.log (N:ℝ))^c) +
      6*(Real.log 2/(Real.log (N:ℝ)/2))*(U*primeCount N)<=ε*(primeCount N/(loglog N)^2):=by
  let M:=A^2+1
  let s:=Real.log 2
  have hs:0< s:=Real.log_pos (by norm_num)
  have hM:0<=M:=by dsimp only [M];positivity
  let b:=6*M*bottomCoeff/s
  let d:=24*M*C/s
  let f:=12*s*U
  have hb:0<=b:=by dsimp only [b];exact div_nonneg (by exact mul_nonneg (by positivity) bottomCoeff_nonneg) hs.le
  have hd:0<=d:=by dsimp only [d];positivity
  have hf:0<=f:=by dsimp only [f];positivity
  let δ:=ε/(1+b+d+f)
  have hδ:0< δ:=by dsimp only [δ];positivity
  have hnCast:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hz:=Real.tendsto_log_atTop.comp hnCast
  obtain ⟨NW,hNW⟩ :=eventually_loglog_ge 1
  filter_upwards [eventually_scalar_debt C c hC,eventually_ge_atTop (16:ℕ),hz.eventually_ge_atTop 1,
    (eventually_ge_atTop NW).mono hNW,eventually_loglog_pow_div_lt 4 (by norm_num:(0:ℝ)<3) hδ,
    eventually_loglog_pow_div_lt 4 hc hδ,eventually_loglog_pow_div_lt 2 (by norm_num:(0:ℝ)<1) hδ]
    with N hDebt hN hz1 hW1 hδ1 hδ2 hδ3
  let n:=(N:ℝ)
  let z:=Real.log n
  let W:=loglog N
  let K:=thinCutoff A N
  let P:=primeCount N
  change 1<=z at hz1
  have hz0:0< z:=by linarith
  have hn0:0<=n:=by positivity
  have hW0:0< W:=zero_lt_one.trans_le hW1
  have hP:0<=P:=by unfold P primeCount;positivity
  have hK:(K:ℝ)<=M*W^2:=by
    have hceil:(K:ℝ)<(A*W)^2+1:=Nat.ceil_lt_add_one (by positivity)
    have hW2:1<=W^2:=one_le_pow₀ hW1
    dsimp only [M]
    nlinarith only [hceil,hW2]
  have hnz:n/z<=2*P/s:=by
    have h:=prime_lower hN
    change n*s/(2*z)<=P at h
    have h' :=(div_le_iff₀ (show 0<2*z by positivity)).1 h
    apply (div_le_div_iff₀ hz0 hs).2
    linarith only [h']
  let D:=bottomCoeff*n/z^4+4*C*n/z^(1+c:ℝ)
  have hD:0<=D:=by
    dsimp only [D]
    exact add_nonneg (div_nonneg (mul_nonneg bottomCoeff_nonneg hn0) (by positivity)) (by positivity)
  have hV:3*(K:ℝ)*scalarDebt N (cutoff N) (z/2) (C/z^c)<=
      (b*(W^4/z^3)+d*(W^4/z^c))*(P/W^2):=by
    have hVM:0<=3*M*bottomCoeff*W^2/z^3+12*M*C*W^2/z^c:=by
      positivity [bottomCoeff_nonneg]
    calc
      _<=3*(K:ℝ)*D:=mul_le_mul_of_nonneg_left hDebt (by positivity)
      _<=3*(M*W^2)*D:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) hD
      _=(3*M*bottomCoeff*W^2/z^3+12*M*C*W^2/z^c)*(n/z):=by
        dsimp [D]
        rw [Real.rpow_add hz0,Real.rpow_one]
        ring
      _<=(3*M*bottomCoeff*W^2/z^3+12*M*C*W^2/z^c)*(2*P/s):=mul_le_mul_of_nonneg_left hnz hVM
      _=(b*(W^4/z^3)+d*(W^4/z^c))*(P/W^2):=by
        dsimp only [b,d]
        field_simp [hs.ne',hW0.ne',hz0.ne']
        <;> ring
  have hAbs:6*(s/(z/2))*(U*P)=f*(W^2/z)*(P/W^2):=by
    dsimp only [f]
    field_simp [hz0.ne',hW0.ne']
    <;> ring
  have h₁:W^4/z^3<=δ:=by
    have hh:=hδ1.le
    change W^4/z^(3:ℝ)<=δ at hh
    simpa only [Real.rpow_ofNat] using hh
  have h₂:W^4/z^c<=δ:=hδ2.le
  have h₃:W^2/z<=δ:=by
    have hh:=hδ3.le
    change W^2/z^(1:ℝ)<=δ at hh
    simpa only [Real.rpow_one,pow_one] using hh
  have hF:b*(W^4/z^3)+d*(W^4/z^c)+f*(W^2/z)<=ε:=by
    calc
      _<=b*δ+d*δ+f*δ:=add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h₁ hb) (mul_le_mul_of_nonneg_left h₂ hd))
        (mul_le_mul_of_nonneg_left h₃ hf)
      _=(b+d+f)*δ:=by ring
      _<=_:=by
        dsimp only [δ]
        rw [<-mul_div_assoc]
        exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hε.le])
  change 3*(K:ℝ)*scalarDebt N (cutoff N) (z/2) (C/z^c)+6*(s/(z/2))*(U*P)<=ε*(P/W^2)
  rw [hAbs]
  exact ((add_le_add hV le_rfl).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hF (div_nonneg hP (sq_nonneg _)))

end
private theorem signed_control (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ l u : ℕ, l ≤ u → u ≤ N → ∀ q d : ℕ, 0 < q → 0 < d →
      (q:ℝ) ≤ Real.log ((N:ℝ)+2) → (d:ℝ) ≤ Real.log ((N:ℝ)+2) → Nat.Coprime N d →
      ∀ r : ℕ, r < q → Nat.Coprime q r →
        remainingSignedBudget N l u q r d (thinCutoff A N) ≤ primeCount N / (loglog N)^2 := by
  obtain ⟨C,c,hC,hc,hCancel⟩ :=checkedDyadic
  obtain ⟨U,hU,hAbs⟩ :=eventually_abs_mass A
  have hn:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hL:=Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  filter_upwards [hCancel,hAbs,eventually_band,eventually_thin_error A 0 (by norm_num),
    squared_budget A C U hC hU hc (show (0:ℝ)<1 by norm_num),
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


private theorem selected_layers (N u d : ℕ) :
    selected N 0 u 1 0 d =
      ((range N).filter Nat.Prime).filter (fun p => p ≤ u ∧ d^2 ∣ N-p) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hI,hPrime,hN,_,hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hN,hPrime⟩,(mem_Ioc.mp hI).2,hd⟩
  · intro hp
    obtain ⟨hP,hu,hd⟩ := mem_filter.mp hp
    obtain ⟨hN,hPrime⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hPrime.pos,hu⟩,hPrime,mem_range.mp hN,Nat.mod_one _,hd⟩

private theorem nonunit_bound {N u d : ℕ} (h : ¬Nat.Coprime N d) :
    |∑ p ∈ selected N 0 u 1 0 d, (moebius ((N-p)/d^2) : ℝ)| ≤ 1 := by
  classical
  have hCard : (selected N 0 u 1 0 d).card ≤ 1 := by
    simpa only [card_singleton] using card_le_card
      (selected_nonunit_square (l := 0) (u := u) (q := 1) (r := 0) h)
  calc
    _ ≤ ∑ p ∈ selected N 0 u 1 0 d, |(moebius ((N-p)/d^2) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ selected N 0 u 1 0 d, (1 : ℝ) :=
      sum_le_sum (fun _ _ => by exact_mod_cast abs_moebius_le_one)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hCard

private theorem finite_layers (N u D K : ℕ) (hDK : D ≤ K)
    (hL : 0 ≤ Real.log (Real.log (N:ℝ))) :
    (∑ d ∈ (Icc 3 D).filter Odd,
      |∑ p ∈ selected N 0 u 1 0 d, (moebius ((N-p)/d^2) : ℝ)|) ≤
      remainingSignedBudget N 0 u 1 0 1 K + K := by
  classical
  let F (a : ℕ) := rawCost (selected N 0 u 1 0 a)
    (fun p => (moebius ((N-p)/a^2) : ℝ)) (fun p => cardFactors ((N-p)/a^2))
    (Real.log (Real.log (N:ℝ)))
  let V (a : ℕ) := |∑ p ∈ selected N 0 u 1 0 a, (moebius ((N-p)/a^2) : ℝ)|
  have hSub : (Icc 3 D).filter Odd ⊆ Icc 1 K := by
    intro a ha
    obtain ⟨halo,hahi⟩ := mem_Icc.mp (mem_filter.mp ha).1
    exact mem_Icc.mpr ⟨by omega,hahi.trans hDK⟩
  have hEach (a : ℕ) : V a ≤ (if N.Coprime a then F a else 0) + 1 := by
    by_cases h : N.Coprime a
    · rw [if_pos h]
      have hF : V a ≤ F a := by
        simp only [V,F,rawCost,raw,pow_zero,mul_one]
        exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      linarith only [hF]
    · rw [if_neg h,zero_add]
      exact nonunit_bound h
  calc
    _ ≤ ∑ a ∈ Icc 1 K, V a :=
      sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ a ∈ Icc 1 K, ((if N.Coprime a then F a else 0) + 1) :=
      sum_le_sum (fun a _ => hEach a)
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
      simp only [remainingSignedBudget,unitLayers,one_mul,F]

private theorem scalar_one {N A : ℕ} (hN : 2 ≤ N) (hA : 0 < A) :
    1 ≤ scalarDebt N A (Real.log (N:ℝ)/2) 0 := by
  have hNat : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hLogN : (1:ℝ) ≤ Nat.log 2 N := by exact_mod_cast hNat
  have hW : (1:ℝ) ≤ (Nat.log 2 N:ℝ)^2 := one_le_pow₀ hLogN
  have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hz : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hFirst : (1:ℝ) ≤ (A:ℝ) * (Nat.log 2 N:ℝ)^2 := one_le_mul_of_one_le_of_one_le hA' hW
  unfold scalarDebt
  dsimp only
  have hMid : 0 ≤ 2 * (0/(Real.log (N:ℝ)/2) + (Nat.log 2 N:ℝ)^2/(A:ℝ)) * (N:ℝ) := by positivity
  have hLast : 0 ≤ (2/(Real.log (N:ℝ)/2))*((Nat.sqrt N*(Nat.log 2 N+1):ℕ):ℝ)*Real.log (N:ℝ)*(Nat.log 2 N:ℝ)^2 := by positivity
  linarith only [hFirst,hMid,hLast]

private theorem cutoff_control :
    ∀ᶠ N : ℕ in atTop, (thinCutoff 1 N : ℝ) ≤ primeCount N / (loglog N)^2 := by
  filter_upwards [squared_budget 1 0 0 (by norm_num) (by norm_num)
    (c:=1) (by norm_num) (ε:=1) (by norm_num),eventually_band,eventually_ge_atTop (2:ℕ)]
    with N hDebt hBand hN
  simp only [zero_div,zero_mul,mul_zero,add_zero,one_mul] at hDebt
  have hScalar := scalar_one hN hBand.1
  have hK : (0:ℝ) ≤ thinCutoff 1 N := by positivity
  have hMul := mul_le_mul_of_nonneg_left hScalar (show 0 ≤ 3*(thinCutoff 1 N:ℝ) by positivity)
  linarith only [hMul,hDebt,hK]

end GoldbachSquareLayers
open GoldbachSquareLayers

theorem Conjectures.Goldbach.BlueMoebiusSquareLayerSum : (
by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let P := (Finset.range N).filter Nat.Prime
      let L := Real.log (Real.log ((N : ℝ) + 16))
      let D := ⌊L^2⌋₊
      ∀ u : ℕ, u ≤ N →
        (∑ d ∈ (Finset.Icc 3 D).filter Odd,
          |∑ p ∈ P.filter (fun p => p ≤ u ∧ d^2 ∣ N-p),
            (ArithmeticFunction.moebius ((N-p)/d^2) : ℝ)|) ≤ C * (P.card : ℝ) / L^2
) := by

  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp (signed_control 1)
  obtain ⟨K₀,hK⟩ := eventually_atTop.mp cutoff_control
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz := Real.tendsto_log_atTop.comp hn
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp hz).eventually_ge_atTop 0)
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (hz.eventually_ge_atTop 1)
  refine ⟨2,by norm_num,max 4 (max M (max K₀ (max T Z))),le_max_left ..,?_⟩
  intro N hN hEven
  dsimp only
  intro u hu
  have hNM : M ≤ N := by omega
  have hNK : K₀ ≤ N := by omega
  have hNT : T ≤ N := by omega
  have hNZ : Z ≤ N := by omega
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hSize : (1:ℝ) ≤ Real.log ((N:ℝ)+2) :=
    (hZ N hNZ).trans (Real.log_le_log hNp (by linarith))
  have hSigned := hM N hNM hEven 0 u (Nat.zero_le _) hu 1 1 (by decide) (by decide)
    (by simpa using hSize) (by simpa using hSize) (by simp) 0 (by decide) (by decide)
  have hDK : ⌊(loglog N)^2⌋₊ ≤ thinCutoff 1 N := by
    simpa only [thinCutoff,loglog,one_mul] using Nat.floor_le_ceil ((loglog N)^2)
  have h := finite_layers N u _ _ hDK (hT N hNT)
  simp_rw [selected_layers] at h
  exact h.trans ((add_le_add hSigned (hK N hNK)).trans_eq (by unfold primeCount loglog; ring))
