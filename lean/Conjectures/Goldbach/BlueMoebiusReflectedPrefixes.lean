import Conjectures.Goldbach.LiouvilleReflectedMoments

open Finset Filter ArithmeticFunction
open GoldbachOffline
open BlueInterface BlueDyadicOnly SparseMarkedAssembly
open BlueAggregateBudget DampedLayers BlueVMWindows BlueSignedOnly
open AbsoluteLayers DyadicBand FiniteSignedBudget DebtAbsorb ThinError RawSigned
open WeightedWindows SignedWindows ReflectedSieveEndgame
open scoped Topology

namespace GoldbachOffline.BluePrefixRate

private theorem checkedDyadic : DyadicCancellation := by
  apply dyadicCancellation_of_tight_polylog_progressions tight_half_plane_of_pinned_GRH
    (c := 1/20) (by norm_num)
  intro j hj k _
  exact genuine_tight_polylog_of_two_groups hj (fun K _ => tight_first_group hj k K) (fun K _ => tight_second_group hj k K)

private theorem selectedOne (N y q r : ℕ) :
    selected N 0 y q r 1 = ((range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ Nat.mod p q = r) := by
  ext p
  simp only [selected, mem_filter, mem_Ioc, mem_range, one_pow, one_dvd, and_true]
  constructor
  · rintro ⟨⟨_, hy⟩, hp, hN, hr⟩
    exact ⟨⟨hN, hp⟩, hy, hr⟩
  · rintro ⟨⟨hN, hp⟩, hy, hr⟩
    exact ⟨⟨hp.pos, hy⟩, hp, hN, hr⟩

private theorem firstCost {N y q r K : ℕ} {L : ℝ} (hK : 0 < K) (hL : 0 ≤ L) :
    |∑ p ∈ selected N 0 y q r 1, (moebius (N - p) : ℝ)| ≤
      ∑ a ∈ unitLayers N 1 K, rawCost (selected N 0 y q r (1*a))
        (fun p => (moebius ((N-p)/(1*a)^2) : ℝ))
        (fun p => cardFactors ((N-p)/(1*a)^2)) L := by
  classical
  let F := fun a => rawCost (selected N 0 y q r (1*a))
        (fun p => (moebius ((N-p)/(1*a)^2) : ℝ))
        (fun p => cardFactors ((N-p)/(1*a)^2)) L
  have hOne : 1 ∈ unitLayers N 1 K := by
    simpa [unitLayers] using (Nat.succ_le_of_lt hK)
  calc
    _ ≤ F 1 := by
      simp only [F, rawCost, raw, mul_one, one_pow, Nat.div_one, pow_zero]
      exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
    _ ≤ ∑ a ∈ unitLayers N 1 K, F a :=
      single_le_sum (fun a _ => by unfold F rawCost; positivity) hOne

private theorem oneOfNonunit {N y q r : ℕ} (h : ¬Nat.Coprime q r) :
    |∑ p ∈ selected N 0 y q r 1, (moebius (N-p) : ℝ)| ≤ 1 := by
  classical
  have hCard : (selected N 0 y q r 1).card ≤ 1 := by
    simpa only [card_singleton] using card_le_card
      (selected_nonunit_residue (N := N) (l := 0) (u := y) (d := 1) h)
  calc
    _ ≤ ∑ p ∈ selected N 0 y q r 1, |(moebius (N-p) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ selected N 0 y q r 1, (1 : ℝ) :=
      sum_le_sum (fun _ _ => by exact_mod_cast abs_moebius_le_one)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hCard

end GoldbachOffline.BluePrefixRate

open GoldbachOffline.BluePrefixRate

theorem Conjectures.Goldbach.BlueMoebiusReflectedPrefixes :
(
by
  classical
  exact
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∀ y q r : ℕ, y ≤ N → 0 < q → (q : ℝ) ≤ Real.log ((N : ℝ)+2) → r < q →
        let P := (Finset.range N).filter Nat.Prime
        |∑ p ∈ P.filter (fun p => p ≤ y ∧ Nat.mod p q = r), (ArithmeticFunction.moebius (N-p) : ℝ)|
          ≤ (P.card : ℝ)/(2*Real.log (Real.log ((N : ℝ)+16)))
) := by
  classical
  obtain ⟨C,c,hC,hc,hCancel⟩ := checkedDyadic
  obtain ⟨A,_,NThin,hThin⟩ := eventual_thin_cutoff
  obtain ⟨U,hU,hAbs⟩ := eventually_abs_mass A
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  have hZ := Real.tendsto_log_atTop.comp hn
  have hAll : ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ Even N →
      ∀ y q r : ℕ, y ≤ N → 0 < q → (q : ℝ) ≤ Real.log ((N : ℝ)+2) → r < q →
      |∑ p ∈ selected N 0 y q r 1, (moebius (N-p) : ℝ)| ≤ scale N/2 := by
    filter_upwards [hCancel,hAbs,eventually_band,eventually_thin_error A 0 (by norm_num),
      eventually_less_than_budget A C U hC hU hc (show (0 : ℝ) < 1/2 by norm_num),
      hL.eventually_ge_atTop 1,hZ.eventually_ge_atTop 1,eventually_ge_atTop (4 : ℕ),
      (eventually_ge_atTop NThin).mono hThin]
      with N hVM hMass hBand hSize hDebt hL1 hZ1 hN4 hThinN
    simp only [Function.comp_apply] at hL1 hZ1
    rintro ⟨_, hEven⟩ y q r hy hq hqs hr
    by_cases hrc : Nat.Coprime q r
    · have hγ : 0 < Real.log (N:ℝ)/2 := by linarith
      have hγA : Real.log (N:ℝ)/2 ≤ Real.log (cutoff N:ℝ) := (hBand.2.2 _ le_rfl).1
      have hη : 0 ≤ C/(Real.log (N:ℝ))^c := by positivity
      have hd : (1 : ℝ) ≤ Real.log ((N:ℝ)+2) :=
        hZ1.trans (Real.log_le_log (by positivity) (by linarith))
      have hF := remainingSignedBudget_le_from_dyadic (K := thinCutoff A N) (d := 1)
        (show 0 ≤ y from Nat.zero_le _) hBand.1 (show 2 ≤ N by omega) hγ hγA hη hL1
        (U := U*primeCount N) (q := q) (r := r)
        (fun j hj => hMass q 1 r j hq (by decide) hr hrc hqs (by simpa using hd) hj) (by
          intro a ha j hj x hx hxn
          obtain ⟨ha', hUnit⟩ := mem_filter.mp ha
          obtain ⟨ha1, haK⟩ := mem_Icc.mp ha'
          exact hVM hEven q r (1*a) j x hq hr (Nat.mul_pos (by decide) ha1)
            hrc.symm hUnit hqs (hSize.2.2.2.2 1 a (by simpa using hd) haK) hj hx hxn)
      have hFirst := firstCost (N := N) (y := y) (q := q) (r := r) hThinN.1
        (zero_le_one.trans hL1)
      exact hFirst.trans (hF.trans (hDebt.trans_eq (by ring)))
    · have hCard := oneOfNonunit (N := N) (y := y) hrc
      have hPos : (1:ℝ) ≤ (thinCutoff A N : ℝ) := by exact_mod_cast hThinN.1
      exact hCard.trans (by linarith only [hPos,hThinN.2.2.1])
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hAll
  refine ⟨max 4 N₀,le_max_left ..,?_⟩
  intro N hN hEven y q r hy hq hqs hr
  dsimp only
  rw [← selectedOne]
  have hN4 : 4 ≤ N := (le_max_left 4 N₀).trans hN
  have hB := hN₀ N ((le_max_right 4 N₀).trans hN) ⟨hN4,hEven⟩ y q r hy hq hqs hr
  exact hB.trans_eq (by unfold scale; ring)

