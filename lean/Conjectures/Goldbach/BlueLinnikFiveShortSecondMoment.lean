import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.BlueLinnikFiveShiftSecondMoment

/- Adapt the sieve calculation in CentralSelberg.central_upper to the full
   convolution. The local-factor second moment is the verified five-shift bound. -/
namespace LinnikFiveShort

open Finset Filter OAI.Problem337 CentralSelberg

noncomputable section

def correction (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

lemma correction_eq (n : ℕ) : correction n = singular n := by
  apply Finset.prod_congr rfl
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  have hn : (p:ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

lemma main_term (n y : ℕ) (hn0 : 0 < n) (he' : 2 ∣ n) (hy : 2 ≤ y)
    (hlog : Real.log (n:ℝ) ≤ 32 * Real.log ((y:ℝ)+1)) :
    (((n-1:ℕ):ℝ) / GoldbachSelberg.denominator n (primorial y) (y^8)) *
      (Real.log n)^2 ≤ 4096 * (n:ℝ) * singular n := by
  have zpos : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  let D := GoldbachSelberg.denominator n (primorial y) (y^8)
  have hD : 0 < D := GoldbachSelberg.denominator_pos n _ he' (squarefree_primorial _) zpos
  have hsing := singular_one_le n
  have hDen : (Real.log n)^2 ≤ 4096 * singular n * D := by
    have hp : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hsq := pow_le_pow_left₀ hp hlog 2
    have hEu := euler_mass n y he' hn0
    have hcut := retained n y he' hy
    change _ ≤ 2 * singular n * mass n y at hEu
    change mass n y ≤ 2 * D at hcut
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := singular n) (by linarith)]
  have hnle : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  calc
    _ ≤ ((n:ℝ)/D)*(Real.log n)^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnle hD.le) (sq_nonneg _)
    _ ≤ ((n:ℝ)/D)*(4096*singular n*D) := mul_le_mul_of_nonneg_left hDen (by positivity)
    _ = _ := by field_simp


def wt (p : ℕ) : ℝ := if p.Prime then Real.log p else 0
def conv (m : ℕ) : ℝ := ∑ p ∈ range (m+1), wt p * wt (m-p)

lemma weight_nn (p : ℕ) : 0 ≤ wt p := by
  unfold wt
  split
  · rename_i h
    exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

lemma conv_nn (m : ℕ) : 0 ≤ conv m :=
  sum_nonneg fun _ _ => mul_nonneg (weight_nn _) (weight_nn _)

lemma pairs (m : ℕ) (hm : 2 ≤ m) :
    conv m ≤ ((PrimePairSieve.primePairs m).card : ℝ) * (Real.log m)^2 := by
  let A := range (m+1)
  calc
    _ ≤ ∑ p ∈ A, if p ∈ PrimePairSieve.primePairs m then (Real.log m)^2 else 0 := by
      refine sum_le_sum fun p hp => ?_
      have hp' := mem_range.mp hp
      by_cases h : p.Prime
      · by_cases k : (m-p).Prime
        · have hmem : p ∈ PrimePairSieve.primePairs m :=
            mem_filter.mpr ⟨mem_Icc.mpr ⟨h.one_le, by have := k.one_le; omega⟩, h, k⟩
          rw [ite_eq_left hmem, pow_two]
          refine mul_le_mul ?_ ?_ (weight_nn _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
          · simpa [wt, h] using Real.log_le_log (by exact_mod_cast h.pos : (0:ℝ)<p)
              (by exact_mod_cast (show p ≤ m by omega) : (p:ℝ) ≤ m)
          · simpa [wt, k] using Real.log_le_log (by exact_mod_cast k.pos : (0:ℝ)<(m-p:ℕ))
              (by exact_mod_cast Nat.sub_le m p : ((m-p:ℕ):ℝ) ≤ m)
        · simp [wt, k, PrimePairSieve.primePairs]
      · simp [wt, h, PrimePairSieve.primePairs]
    _ = ((A.filter (· ∈ PrimePairSieve.primePairs m)).card:ℝ)*(Real.log m)^2 := by
      rw [← sum_filter]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (fun p hp => (mem_filter.mp hp).2))) (sq_nonneg _)

lemma eventual :
    ∃ X : ℕ, ∀ m ≥ X, Even m → conv m ≤ 4114 * (m:ℝ) * correction m := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp scales
  refine ⟨max X 2, ?_⟩
  intro m hm he
  have hm2 : 2 ≤ m := (le_max_right ..).trans hm
  obtain ⟨y,hy,hlog,herr⟩ := hX m ((le_max_left ..).trans hm)
  have he' := even_iff_two_dvd.mp he
  have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  have hfirst := main_term m y (by omega) he' hy hlog
  have hcard : ((Nat.primesLE y).card:ℝ) ≤ y := by
    exact_mod_cast (card_le_card (s := y.primesLE) (t := Icc 1 y) (fun p hp =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,(Nat.mem_primesLE.mp hp).1⟩)).trans_eq (by simp)
  have hs := GoldbachSelberg.primePairs_le m (primorial y) he' (squarefree_primorial _) hz
  rw [primeFactors_primorial] at hs
  have hbc := mul_le_mul_of_nonneg_right hcard (sq_nonneg (Real.log m))
  have hsn := mul_le_mul_of_nonneg_left (singular_one_le m) (Nat.cast_nonneg (α:=ℝ) m)
  have hP := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log m))
  rw [correction_eq]
  nlinarith only [pairs m hm2, hP, hbc, herr, hfirst, hsn]

lemma uniform : ∃ B : ℝ, 0 < B ∧ ∀ n m : ℕ, 1 ≤ n → m ≤ n → Even m →
    conv m ≤ B * (n:ℝ) * correction m := by
  obtain ⟨X,hX⟩ := eventual
  let F := ∑ m ∈ range X, conv m
  have hF : 0 ≤ F := sum_nonneg (fun m _ => conv_nn m)
  refine ⟨4114+F, by linarith, ?_⟩
  intro n m hn hmn he
  have hc : 1 ≤ correction m := by rw [correction_eq]; exact singular_one_le m
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hx : X ≤ m
  · exact (hX m hx he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (Nat.cast_le.mpr hmn) (Nat.cast_nonneg _) (by linarith)) (by linarith))
  · have h : conv m ≤ F :=
      single_le_sum (f := conv) (fun j _ => conv_nn j) (mem_range.mpr (by omega : m < X))
    exact h.trans ((show F ≤ 4114 + F by linarith).trans
      ((le_mul_of_one_le_right (by linarith) hn').trans
        (le_mul_of_one_le_right (by positivity) hc)))

end
end LinnikFiveShort

open LinnikFiveShort Finset in
theorem Conjectures.Goldbach.BlueLinnikFiveShortSecondMoment : (by
  classical
  exact
    let w := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
    let R := fun m : ℕ => ∑ p ∈ Finset.range (m+1), w p*w (m-p)
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
    let L := Nat.log 2 n / 20
    let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
    ∑ d ∈ D.filter (fun d => d < n), (R (n-d))^2 ≤ K*(n:ℝ)^2*(L:ℝ)^5) := by
  classical
  intro w R
  obtain ⟨B, hB, hb⟩ := uniform
  obtain ⟨C,hC,X,hX,hD⟩ := Conjectures.Goldbach.BlueLinnikFiveShiftSecondMoment
  refine ⟨B^2*C, by positivity, X, hX, ?_⟩
  intro n hn he L D
  let A := D.filter (fun d => d < n)
  have hs : ∑ d ∈ A, (correction (n-d))^2 ≤ C*(A.card:ℝ) := hD n hn he
  have hcard : A.card ≤ L^5 := by
    calc
      _ ≤ D.card := card_filter_le _ _
      _ ≤ ((Icc 1 L).powersetCard 5).card := card_image_le
      _ = L.choose 5 := by rw [card_powersetCard]; simp
      _ ≤ _ := Nat.choose_le_pow _ _
  have hs' := hs.trans (mul_le_mul_of_nonneg_left
    (show (A.card:ℝ) ≤ (L:ℝ)^5 by exact_mod_cast hcard) hC.le)
  have pe (d) (hd : d ∈ A) : Even (n-d) := by
    obtain ⟨J, hJ, rfl⟩ := mem_image.mp (mem_filter.mp hd).1
    apply even_iff_two_dvd.mpr
    have hsum : 2 ∣ ∑ j ∈ J, (2:ℕ)^j := by
      refine Finset.dvd_sum fun j hj => dvd_pow_self 2 ?_
      have := (mem_Icc.mp ((mem_powersetCard.mp hJ).1 hj)).1
      omega
    have hn2 := even_iff_two_dvd.mp he
    omega
  calc
    _ ≤ ∑ d ∈ A, (B * (n:ℝ))^2 * (correction (n-d))^2 := by
      refine sum_le_sum fun d hd => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (conv_nn _) (hb n (n-d) (by omega) (Nat.sub_le n d) (pe d hd)) 2
    _ = (B * (n:ℝ))^2 * ∑ d ∈ A, (correction (n-d))^2 := by rw [mul_sum]
    _ ≤ (B * (n:ℝ))^2 * (C * (L:ℝ)^5) := mul_le_mul_of_nonneg_left hs' (sq_nonneg _)
    _ = _ := by ring
