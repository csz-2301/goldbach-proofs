import Conjectures.Erdos.P36.Defs
import Conjectures.Erdos.P36.Embedding
import Conjectures.Erdos.P36.Regime1
import Conjectures.Erdos.P36.Regime2
import Conjectures.Erdos.P36.Regime3
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
Adapted from github.com/hhmm-umr/erdos-36-lower-bound
(commit f6e6945ff01d8a3170f05c0c16c5d9737f861df8).
Copyright 2026 The Erdos36LowerBound Authors.
Licensed under the Apache License, Version 2.0; you may not use this file
except in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied.
-/

/-!
# World-Record Lower Bound for Erdős Problem #36 (Minimum Overlap Problem)

We prove that for every integer $N \ge 1$ and every balanced partition
$A \sqcup B = \{1, \dots, 2N\}$ with $|A| = |B| = N$,
$$\frac{\mathrm{MaxOverlap}(A, B)}{N} \ge \frac{38058}{100000} = 0.380580,$$
whence $\liminf_{N \to \infty} M(N) / N \ge 0.380580$, strictly improving upon
White (2022, $0.379005$), Kim–Pilanci (2026, $0.37912$), and Price (2026, $0.38055470$).

The proof reduces to $\mu_f \ge 0$ by discrete reflection symmetry and partitions
$\mu_f \in [0, 1/2]$ into three contiguous rational regimes:
- **Regime I** ($\mu_f \in [0, 81/25000]$): pure-rational $40 \times 40$ Chebyshev operator
  certificate with Fejér–Riesz sum-of-squares positivity, exact $L^2$-square $B$-completion,
  and strictly diagonally dominant Cholesky remainder (`Conjectures.Erdos.P36.Regime1`).
- **Regime II** ($\mu_f \in [81/25000, 11/50]$): three trigonometric dual-weight certificates
  verified via 36-bit fixed-point Taylor enclosures and a second-order linear envelope
  (`Conjectures.Erdos.P36.Regime2`).
- **Regime III** ($\mu_f \in [11/50, 1/2]$): Moser's variance inequality
  (`Conjectures.Erdos.P36.Regime3`).
-/


private lemma partition_lower_bound_nonneg {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) (hmu0 : 0 ≤ Erdos36.muF N A) :
    (38058 : ℝ) / 100000 ≤ (Erdos36.MaxOverlap A B : ℝ) / (N : ℝ) := by
  rcases le_total (Erdos36.muF N A) (81 / 25000) with h1 | h1
  · exact Erdos36.Regime1.regime1_lower_bound hN hdisj hunion hcard hmu0 h1
  · rcases le_total (Erdos36.muF N A) (11 / 50) with h2 | h2
    · exact Erdos36.Regime2.regime2_lower_bound hN hdisj hunion hcard h1 h2
    · exact Erdos36.regime3_lower_bound hN hdisj hunion hcard h2

private lemma partition_lower_bound {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    (38058 : ℝ) / 100000 ≤ (Erdos36.MaxOverlap A B : ℝ) / (N : ℝ) := by
  rcases le_total 0 (Erdos36.muF N A) with hpos | hneg
  · exact partition_lower_bound_nonneg hN hdisj hunion hcard hpos
  · obtain ⟨hdisj', hunion', hcard'⟩ := Erdos36.reflect_partition hdisj hunion hcard
    have hmu' : 0 ≤ Erdos36.muF N (Erdos36.reflectSet N A) := by
      rw [Erdos36.muF_reflect hN hunion]
      linarith
    have hlb := partition_lower_bound_nonneg hN hdisj' hunion' hcard' hmu'
    rwa [Erdos36.maxOverlap_reflect] at hlb

/-- **Finite-$N$ Minimum Overlap Lower Bound**: for every $N \ge 1$,
$M(N) / N \ge 38058 / 100000 = 0.380580$. -/
theorem minOverlap_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    (38058 : ℝ) / 100000 ≤ Erdos36.MinOverlapQuotient N := by
  unfold Erdos36.MinOverlapQuotient
  obtain ⟨A, B, hdisj, hunion, hcard, hEq⟩ := Erdos36.exists_partition_achieving_M N
  rw [← hEq]
  exact partition_lower_bound hN hdisj hunion hcard

namespace Erdos36

/-- **Asymptotic Minimum Overlap Lower Bound**:
$\liminf_{N \to \infty} M(N) / N \ge 38058 / 100000 = 0.380580$. -/
theorem erdos_36_lower_liminf :
    (38058 : ℝ) / 100000 ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient := by
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≥ ·) Erdos36.MinOverlapQuotient := by
    refine Filter.IsCoboundedUnder.of_frequently_le (a := 1) ?_
    refine Filter.Eventually.frequently ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    unfold Erdos36.MinOverlapQuotient
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hMle : (Erdos36.M N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Erdos36.M_le_self N
    exact (div_le_one hNpos).mpr hMle
  refine Filter.le_liminf_of_le hcobdd ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  exact minOverlap_lower_bound N hN

/-- Upstream `FormalConjectures/ErdosProblems/36.lean` lower-bound variant theorem:
witnesses $c = 38058 / 100000 > 0.379005$ with
$c \le \liminf_{N \to \infty} M(N) / N$. -/
theorem erdos_36.variants.lower :
    ∃ (c : ℝ), 0.379005 < c ∧ c ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient ∧
      c = Erdos36.erdos_36.variants.lower.answer :=
  ⟨(38058 : ℝ) / 100000, by norm_num, erdos_36_lower_liminf, rfl⟩

/-- Explicit witness of strict improvement over Liam Price's $0.38055470$ lower bound. -/
theorem erdos_36_lower_exists :
    ∃ (c : ℝ), 0.38055470 < c ∧ c ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient :=
  ⟨(38058 : ℝ) / 100000, by norm_num, erdos_36_lower_liminf⟩

end Erdos36

private lemma p36_main_std :
    let ov (A B : Finset ℤ) (x : ℤ) : ℕ := ((A ×ˢ B).filter (fun p => p.1 - p.2 = x)).card
    let M (N : ℕ) : ℕ :=
      sInf {m : ℕ | ∃ A B : Finset ℤ, Disjoint A B ∧
        A ∪ B = Finset.Icc (1 : ℤ) (2 * (N : ℤ)) ∧ A.card = N ∧ B.card = N ∧
        ∀ x : ℤ, ov A B x ≤ m}
    ∃ c : ℝ, 0.379005 < c ∧
      c ≤ Filter.liminf (fun N : ℕ => (M N : ℝ) / (N : ℝ)) Filter.atTop := by
  intro ov M
  let S (N : ℕ) : Set ℕ :=
    {m : ℕ | ∃ A B : Finset ℤ, Disjoint A B ∧
      A ∪ B = Finset.Icc (1 : ℤ) (2 * (N : ℤ)) ∧ A.card = N ∧ B.card = N ∧
      ∀ x : ℤ, ov A B x ≤ m}
  have hN_mem : ∀ N : ℕ, N ∈ S N := by
    intro N
    refine ⟨Finset.Icc (1 : ℤ) (N : ℤ), Finset.Icc ((N : ℤ) + 1) (2 * (N : ℤ)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_Icc] at hz1 hz2
      omega
    · ext z
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    · rw [Int.card_Icc]; omega
    · rw [Int.card_Icc]; omega
    · intro x
      have hsub : ((Finset.Icc (1 : ℤ) (N : ℤ) ×ˢ Finset.Icc ((N : ℤ) + 1) (2 * (N : ℤ))).filter
          (fun p => p.1 - p.2 = x)) ⊆
          (Finset.Icc (1 : ℤ) (N : ℤ)).image (fun a => (a, a - x)) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
        refine ⟨p.1, hp.1.1, Prod.ext rfl ?_⟩
        omega
      calc
        ov (Finset.Icc (1 : ℤ) (N : ℤ)) (Finset.Icc ((N : ℤ) + 1) (2 * (N : ℤ))) x
          ≤ ((Finset.Icc (1 : ℤ) (N : ℤ)).image (fun a => (a, a - x))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc (1 : ℤ) (N : ℤ)).card := Finset.card_image_le
        _ = N := by rw [Int.card_Icc]; omega
  have hM_le : ∀ N : ℕ, M N ≤ N := fun N => Nat.sInf_le (hN_mem N)
  have hM_lb : ∀ N : ℕ, 1 ≤ N → (38058 : ℝ) / 100000 ≤ (M N : ℝ) / (N : ℝ) := by
    intro N hN
    have hmem : M N ∈ S N := Nat.sInf_mem ⟨N, hN_mem N⟩
    obtain ⟨A, B, hdisj, hunion, hA, hB, hov⟩ := hmem
    have hmax_le : Erdos36.MaxOverlap A B ≤ M N := by
      unfold Erdos36.MaxOverlap
      apply ciSup_le
      intro x
      have heq : Erdos36.Overlap A B x = ov A B x := by
        unfold Erdos36.Overlap ov
        congr 1
      rw [heq]
      exact hov x
    have hplb := partition_lower_bound hN hdisj hunion (hA.trans hB.symm)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hcast : (Erdos36.MaxOverlap A B : ℝ) ≤ (M N : ℝ) := by exact_mod_cast hmax_le
    exact hplb.trans (div_le_div_of_nonneg_right hcast hNpos.le)
  refine ⟨(38058 : ℝ) / 100000, by norm_num, ?_⟩
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≥ ·) (fun N : ℕ => (M N : ℝ) / (N : ℝ)) := by
    refine Filter.IsCoboundedUnder.of_frequently_le (a := 1) ?_
    refine Filter.Eventually.frequently ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hle : (M N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM_le N
    exact (div_le_one hNpos).mpr hle
  refine Filter.le_liminf_of_le hcobdd ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  exact hM_lb N hN

theorem Conjectures.Erdos.P36 : ((
letI := Classical.propDecidable;
let ov (A B : Finset ℤ) (x : ℤ) : ℕ := ((A ×ˢ B).filter (fun p => p.1 - p.2 = x)).card;
let M (N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A B : Finset ℤ, Disjoint A B ∧
    A ∪ B = Finset.Icc (1 : ℤ) (2 * (N : ℤ)) ∧ A.card = N ∧ B.card = N ∧
    ∀ x : ℤ, ov A B x ≤ m};
∃ c : ℝ, 0.379005 < c ∧
  c ≤ Filter.liminf (fun N : ℕ => (M N : ℝ) / (N : ℝ)) Filter.atTop
)) := by
  have hmain := p36_main_std
  dsimp only at hmain ⊢
  obtain ⟨c, hc1, hc2⟩ := hmain
  refine ⟨c, hc1, ?_⟩
  convert hc2 using 2
  funext N
  congr 2
  apply congrArg sInf
  ext m
  constructor <;> rintro ⟨A, B, hdisj, hunion, hA, hB, hov⟩ <;>
    refine ⟨A, B, hdisj, ?_, hA, hB, fun x => ?_⟩
  · convert hunion using 1; ext z; simp
  · convert hov x using 1; congr 1; ext p; simp
  · convert hunion using 1; ext z; simp
  · convert hov x using 1; congr 1; ext p; simp
