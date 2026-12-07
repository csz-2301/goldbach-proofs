import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset

namespace Conjectures.Goldbach.B22MoebiusCentering_aux

noncomputable section

def muOver (F a : ℕ) : ℝ :=
  if a.Coprime F then (ArithmeticFunction.moebius a : ℝ) / a else 0

def coprimeMoebiusMean (X F : ℕ) : ℝ := ∑ a ∈ Icc 1 X, muOver F a

/-- This is the inner zero-frequency factor after dividing out the common divisor. -/
def coprimePairMean (X F : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, if a.Coprime b then muOver F a * muOver F b else 0

theorem moebius_sum_on_gcd {X a b : ℕ} (ha : a ∈ Icc 1 X) :
    (∑ d ∈ Icc 1 X, if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if a.Coprime b then 1 else 0 := by
  have ha0 : 0 < a := (mem_Icc.mp ha).1
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha0
  rw [← sum_filter]
  have hset : (Icc 1 X).filter (fun d => d ∣ a ∧ d ∣ b) = (a.gcd b).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨Nat.dvd_gcd h.2.1 h.2.2, hg.ne'⟩, fun h => by
      have hda := h.1.trans (Nat.gcd_dvd_left a b)
      exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hda ha0,
        (Nat.le_of_dvd ha0 hda).trans (mem_Icc.mp ha).2⟩, hda, h.1.trans (Nat.gcd_dvd_right a b)⟩⟩
  rw [hset]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (a.gcd b))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply, Nat.Coprime] using h

/-- Opening the coprimality condition by the divisor sum of Möbius. -/
theorem coprimePairMean_eq_divisor_fold (X F : ℕ) :
    coprimePairMean X F = ∑ d ∈ Icc 1 X, (ArithmeticFunction.moebius d : ℝ) *
      (∑ a ∈ Icc 1 X, if d ∣ a then muOver F a else 0)^2 := by
  calc
    _ = ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ∑ d ∈ Icc 1 X,
          (if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (muOver F a * muOver F b) := by
      unfold coprimePairMean
      refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
      rw [← sum_mul, moebius_sum_on_gcd ha]
      by_cases h : a.Coprime b <;> simp [h]
    _ = ∑ d ∈ Icc 1 X, ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
          (if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (muOver F a * muOver F b) := by
      conv_lhs =>
        arg 2
        intro a
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun d _ => ?_
      rw [pow_two, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases ha : d ∣ a <;> by_cases hb : d ∣ b <;> simp [ha, hb]

theorem sum_mul_grid {X d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ a ∈ Icc 1 X, if d ∣ a then f a else 0) = ∑ k ∈ Icc 1 (X / d), f (d * k) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun k _ => d * k)
  · intro k hk
    obtain ⟨hk1, hkX⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hk1,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hkX⟩, dvd_mul_right d k⟩
  · exact fun k _ l _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro a ha
    obtain ⟨ha, k, rfl⟩ := mem_filter.mp ha
    obtain ⟨ha1, haX⟩ := mem_Icc.mp ha
    refine ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra! h
      have hk : k = 0 := by omega
      simp [hk] at ha1
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa only [mul_comm] using haX)
  · intro k _
    rfl

theorem muOver_mul {d F k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    muOver F (d * k) =
      if d.Coprime F then ((ArithmeticFunction.moebius d : ℝ) / d) * muOver (F * d) k else 0 := by
  by_cases hdF : d.Coprime F
  · by_cases hkd : k.Coprime d
    · by_cases hkF : k.Coprime F
      · simp only [muOver, ite_eq_left hdF, ite_eq_left (hdF.mul_left hkF),
          ite_eq_left (hkF.mul_right hkd), ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hkd.symm,
          Int.cast_mul, Nat.cast_mul]
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        field_simp [hdR, hkR]
      · have hleft : ¬(d * k).Coprime F := fun h => hkF (Nat.coprime_mul_iff_left.mp h).2
        have hright : ¬k.Coprime (F * d) := fun h => hkF (Nat.coprime_mul_iff_right.mp h).1
        simp [muOver, hleft, hright]
    · have hμ := ArithmeticFunction.moebius_eq_zero_of_not_squarefree (n := d * k)
        (fun h => hkd (Nat.coprime_of_squarefree_mul h).symm)
      have hright : ¬k.Coprime (F * d) := fun h => hkd (Nat.coprime_mul_iff_right.mp h).2
      simp [muOver, hright, hμ]
  · simp [muOver, Nat.coprime_mul_iff_left, hdF]

theorem moebius_cast_cube (d : ℕ) :
    (ArithmeticFunction.moebius d : ℝ)^3 = (ArithmeticFunction.moebius d : ℝ) := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> norm_num [h]

/-- Exact square expansion of the coprime Möbius pair. The modulus F may
include every prime factor of the common divisor already removed. -/
theorem coprimePairMean_eq_squares (X F : ℕ) :
    coprimePairMean X F = ∑ d ∈ Icc 1 X,
      if d.Coprime F then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2 *
        (coprimeMoebiusMean (X / d) (F * d))^2 else 0 := by
  rw [coprimePairMean_eq_divisor_fold]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [sum_mul_grid hd0]
  have heq : (∑ k ∈ Icc 1 (X / d), muOver F (d * k)) =
      if d.Coprime F then (ArithmeticFunction.moebius d : ℝ) / d *
        coprimeMoebiusMean (X / d) (F * d) else 0 := by
    simp_rw [coprimeMoebiusMean, mul_sum]
    by_cases h : d.Coprime F
    · rw [ite_eq_left h]
      exact sum_congr rfl fun k hk => by rw [muOver_mul hd0 ((mem_Icc.mp hk).1), ite_eq_left h]
    · rw [ite_eq_right h]
      exact sum_eq_zero fun k hk => by rw [muOver_mul hd0 ((mem_Icc.mp hk).1), ite_eq_right h]
  rw [heq]
  split_ifs with h
  · rw [mul_pow, div_pow, ← mul_assoc, ← mul_div_assoc, ← pow_succ', moebius_cast_cube]
  · simp

theorem gcd_block_eq_pair_mean (U : ℕ) {g : ℕ} (hg : 0 < g) :
    (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
      if a.gcd b = g then (g : ℝ) * muOver 1 a * muOver 1 b else 0) =
      ((ArithmeticFunction.moebius g : ℝ)^2 / g) * coprimePairMean (U / g) g := by
  classical
  let A := Icc 1 U
  let B := Icc 1 (U / g)
  let raw := (A ×ˢ A).filter fun x => x.1.gcd x.2 = g
  let reduced := (B ×ˢ B).filter fun x => x.1.Coprime x.2
  let mapPair := fun z : ℕ × ℕ => (g * z.1, g * z.2)
  let f := fun z : ℕ × ℕ => (g : ℝ) * muOver 1 z.1 * muOver 1 z.2
  let h := fun z : ℕ × ℕ => ((ArithmeticFunction.moebius g : ℝ)^2 / g) *
    (muOver g z.1 * muOver g z.2)
  calc
    _ = ∑ z ∈ raw, f z := by simp only [raw, A, f, sum_filter, sum_product]
    _ = ∑ z ∈ reduced, h z := by
      symm
      apply sum_bij (fun z _ => mapPair z)
      · intro z hz
        obtain ⟨hz, hc⟩ := mem_filter.mp hz
        obtain ⟨h₁, h₂⟩ := mem_product.mp hz
        have hx := mem_Icc.mp h₁
        have hy := mem_Icc.mp h₂
        have bound {a : ℕ} (ha : a ≤ U / g) : g * a ≤ U := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hg).mp ha
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
          ⟨Nat.mul_pos hg hx.1, bound hx.2⟩, mem_Icc.mpr ⟨Nat.mul_pos hg hy.1, bound hy.2⟩⟩, ?_⟩
        change (g * z.1).gcd (g * z.2) = g
        rw [Nat.gcd_mul_left, show z.1.gcd z.2 = 1 from hc, mul_one]
      · intro z _ w _ heq
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg (congrArg Prod.fst heq))
          (Nat.eq_of_mul_eq_mul_left hg (congrArg Prod.snd heq))
      · rintro ⟨a, b⟩ hz
        obtain ⟨hab, habg⟩ := mem_filter.mp hz
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        have ha' := mem_Icc.mp ha
        have hb' := mem_Icc.mp hb
        change a.gcd b = g at habg
        have hga : g ∣ a := habg ▸ Nat.gcd_dvd_left a b
        have hgb : g ∣ b := habg ▸ Nat.gcd_dvd_right a b
        have mm (a : ℕ) (ha : a ∈ A) (hga : g ∣ a) : a / g ∈ B := by
          refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right (mem_Icc.mp ha).2⟩
          exact (Nat.le_div_iff_mul_le hg).mpr (by simpa using Nat.le_of_dvd (mem_Icc.mp ha).1 hga)
        refine ⟨(a / g, b / g), mem_filter.mpr ⟨mem_product.mpr
          ⟨mm a ha hga, mm b hb hgb⟩, ?_⟩, ?_⟩
        · rw [← habg]
          exact Nat.coprime_div_gcd_div_gcd (habg ▸ hg)
        · exact Prod.ext (Nat.mul_div_cancel' hga) (Nat.mul_div_cancel' hgb)
      · intro z hz
        have h₁ := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).1
        have h₂ := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2).1
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
        dsimp only [h, f, mapPair]
        rw [muOver_mul hg h₁, muOver_mul hg h₂]
        simp only [ite_eq_left (Nat.coprime_one_right g), one_mul]
        field_simp [hgR]
    _ = _ := by simp only [coprimePairMean, reduced, B, h, sum_filter, sum_product,
      mul_sum, mul_ite, mul_zero]

/-- The zero-frequency arithmetic factor before common divisors are removed. -/
def zeroFrequencyFactor (U n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
    if a.gcd b ∣ n then (a.gcd b : ℝ) * muOver 1 a * muOver 1 b else 0

theorem zeroFrequencyFactor_eq_gcd_fold (U n : ℕ) :
    zeroFrequencyFactor U n = ∑ g ∈ (Icc 1 U).filter (fun g => g ∣ n),
      ((ArithmeticFunction.moebius g : ℝ)^2 / g) * coprimePairMean (U / g) g := by
  calc
    _ = ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
        ∑ g ∈ (Icc 1 U).filter (fun g => g ∣ n),
          if a.gcd b = g then (g : ℝ) * muOver 1 a * muOver 1 b else 0 := by
      unfold zeroFrequencyFactor
      refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
      have ha0 : 0 < a := (mem_Icc.mp ha).1
      have hg : a.gcd b ∈ Icc 1 U := mem_Icc.mpr
        ⟨Nat.gcd_pos_of_pos_left _ ha0, (Nat.gcd_le_left _ ha0).trans (mem_Icc.mp ha).2⟩
      by_cases hd : a.gcd b ∣ n
      · rw [ite_eq_left hd, sum_eq_single_of_mem (a.gcd b) (mem_filter.mpr ⟨hg, hd⟩)]
        · simp
        · intro g _ hne
          simp [Ne.symm hne]
      · rw [ite_eq_right hd]
        symm
        refine sum_eq_zero fun g hgm => ?_
        have hne : a.gcd b ≠ g := fun he => hd (he ▸ (mem_filter.mp hgm).2)
        simp [hne]
    _ = _ := by
      conv_lhs =>
        arg 2
        intro a
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun g hg => ?_
      exact gcd_block_eq_pair_mean U ((mem_Icc.mp (mem_filter.mp hg).1).1)

/-- The outer and inner divisor folds give the zero-frequency factor in one step. -/
theorem zeroFrequencyFactor_eq_squares (U n : ℕ) :
    zeroFrequencyFactor U n = ∑ g ∈ (Icc 1 U).filter (fun g => g ∣ n ∧ Squarefree g),
      (1 : ℝ) / g * ∑ d ∈ Icc 1 (U / g),
        if d.Coprime g then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2 *
          (coprimeMoebiusMean (U / g / d) (g * d))^2 else 0 := by
  classical
  rw [zeroFrequencyFactor_eq_gcd_fold]
  simp only [sum_filter]
  refine sum_congr rfl fun g _ => ?_
  by_cases hd : g ∣ n
  · by_cases hs : Squarefree g
    · have hμ : (ArithmeticFunction.moebius g : ℝ)^2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
      simp only [hd, hs, and_self, ite_true, hμ, coprimePairMean_eq_squares]
    · simp [hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  · simp [hd]

end
end Conjectures.Goldbach.B22MoebiusCentering_aux

open Conjectures.Goldbach.B22MoebiusCentering_aux in
/-- Finite arithmetic identity used by the continuous term of the B22 coefficient. -/
theorem Conjectures.Goldbach.B22MoebiusCentering (X F : ℕ) :
    coprimePairMean X F = ∑ d ∈ Icc 1 X,
      if d.Coprime F then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2 *
        (coprimeMoebiusMean (X / d) (F * d))^2 else 0 :=
  coprimePairMean_eq_squares X F
