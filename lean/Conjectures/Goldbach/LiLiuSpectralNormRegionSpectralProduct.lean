import Mathlib
import Conjectures.Goldbach.LiLiuSpectralZeroFreeFactor

open Filter
open scoped Topology

theorem Conjectures.Goldbach.LiLiuSpectralNormRegionSpectralProduct : (by
    classical
    exact ∀ (μ : ℕ → ℝ) (δ η : ℝ), 0 < δ → 0 < η → η < 1 / 2 →
      Summable (fun j : ℕ => (μ j) ^ 2) →
      ∃ X : Quaternion ℝ → Quaternion ℝ,
        (∀ K : Set (Quaternion ℝ), IsCompact K → (∀ q ∈ K, 1 - η < q.re) →
          TendstoUniformlyOn
            (fun (n : ℕ) (q : Quaternion ℝ) =>
              ((List.range n).map (fun j =>
                (1 : Quaternion ℝ) - ((4 * (μ j) ^ 2 / δ ^ 2 : ℝ) : Quaternion ℝ) *
                  (q * ((1 : Quaternion ℝ) - q)))).prod)
            X Filter.atTop K) ∧
        ((∀ q : Quaternion ℝ, 1 - η < q.re → X q ≠ 0) ↔
          (∀ j : ℕ, 4 * (μ j) ^ 2 * η * (1 - η) ≤ δ ^ 2))) := by
  classical
  intro μ δ η hδ hη hη2 hμsum
  -- Basic building blocks.
  let c : ℕ → ℝ := fun j => 4 * (μ j) ^ 2 / δ ^ 2
  let p : Quaternion ℝ → Quaternion ℝ := fun q => q * ((1 : Quaternion ℝ) - q)
  let hgg : ℕ → Quaternion ℝ → Quaternion ℝ := fun j q => ((c j : ℝ) : Quaternion ℝ) * p q
  let fac : ℕ → Quaternion ℝ → Quaternion ℝ := fun j q => (1 : Quaternion ℝ) - hgg j q
  let g : ℕ → Quaternion ℝ → Quaternion ℝ := fun j q => -hgg j q
  let P : ℕ → Quaternion ℝ → Quaternion ℝ :=
    fun n q => ((List.range n).map (fun j => fac j q)).prod
  have hc_nonneg : ∀ j, 0 ≤ c j := by
    intro j
    show 0 ≤ 4 * (μ j) ^ 2 / δ ^ 2
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  have hc_eq : c = fun j => (4 / δ ^ 2) * (μ j) ^ 2 := by
    funext j
    show 4 * (μ j) ^ 2 / δ ^ 2 = (4 / δ ^ 2) * (μ j) ^ 2
    ring
  have hc_summable : Summable c := by
    rw [hc_eq]
    exact hμsum.mul_left _
  have hfac_g : ∀ (j : ℕ) (q : Quaternion ℝ), fac j q = 1 + g j q := by
    intro j q
    show (1 : Quaternion ℝ) - hgg j q = 1 + -hgg j q
    rw [sub_eq_add_neg]
  have hg_bound : ∀ (j : ℕ) (q : Quaternion ℝ), ‖g j q‖ = c j * ‖p q‖ := by
    intro j q
    show ‖-(((c j : ℝ) : Quaternion ℝ) * p q)‖ = c j * ‖p q‖
    rw [norm_neg, norm_mul, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_nonneg (hc_nonneg j)]
  -- Product norm estimates for an arbitrary list of factors `1 + h i`.
  have hnorm_prod_one_add_le : ∀ (h : ℕ → Quaternion ℝ) (m : ℕ),
      ‖((List.range m).map (fun i => (1 : Quaternion ℝ) + h i)).prod‖
        ≤ Real.exp (∑ i ∈ Finset.range m, ‖h i‖) := by
    intro h m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.prod_range_succ]
        refine (norm_mul_le _ _).trans ?_
        have hfac_le : ‖(1 : Quaternion ℝ) + h m‖ ≤ 1 + ‖h m‖ := by
          simpa using norm_add_le (1 : Quaternion ℝ) (h m)
        have hmul : ‖((List.range m).map (fun i => (1 : Quaternion ℝ) + h i)).prod‖
            * ‖(1 : Quaternion ℝ) + h m‖
            ≤ Real.exp (∑ i ∈ Finset.range m, ‖h i‖) * (1 + ‖h m‖) :=
          mul_le_mul ih hfac_le (norm_nonneg _)
            (Real.exp_nonneg (∑ i ∈ Finset.range m, ‖h i‖))
        refine hmul.trans ?_
        have hexp : Real.exp (∑ i ∈ Finset.range m, ‖h i‖) * (1 + ‖h m‖)
            ≤ Real.exp (∑ i ∈ Finset.range m, ‖h i‖) * Real.exp (‖h m‖) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg (∑ i ∈ Finset.range m, ‖h i‖))
          linarith [Real.add_one_le_exp (‖h m‖)]
        refine hexp.trans ?_
        rw [← Real.exp_add, Finset.sum_range_succ]
  have hnorm_prod_sub_one_le : ∀ (h : ℕ → Quaternion ℝ) (m : ℕ),
      ‖((List.range m).map (fun i => (1 : Quaternion ℝ) + h i)).prod - 1‖
        ≤ Real.exp (∑ i ∈ Finset.range m, ‖h i‖) - 1 := by
    intro h m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.prod_range_succ]
        have hstep : ((List.range m).map (fun i => (1 : Quaternion ℝ) + h i)).prod
              * (1 + h m) - 1
            = (((List.range m).map (fun i => (1 : Quaternion ℝ) + h i)).prod - 1)
              + ((List.range m).map (fun i => (1 : Quaternion ℝ) + h i)).prod * h m := by
          noncomm_ring
        rw [hstep]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖((List.range m).map (fun i => (1 : Quaternion ℝ) + h i)).prod - 1‖
            ≤ Real.exp (∑ i ∈ Finset.range m, ‖h i‖) - 1 := ih
        have h2 : ‖((List.range m).map (fun i => (1 : Quaternion ℝ) + h i)).prod * h m‖
            ≤ Real.exp (∑ i ∈ Finset.range m, ‖h i‖) * ‖h m‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (hnorm_prod_one_add_le h m) (norm_nonneg _)
        refine (add_le_add h1 h2).trans ?_
        calc Real.exp (∑ i ∈ Finset.range m, ‖h i‖) - 1
              + Real.exp (∑ i ∈ Finset.range m, ‖h i‖) * ‖h m‖
            = Real.exp (∑ i ∈ Finset.range m, ‖h i‖) * (1 + ‖h m‖) - 1 := by ring
          _ ≤ Real.exp (∑ i ∈ Finset.range m, ‖h i‖) * Real.exp (‖h m‖) - 1 := by
              have hx1 : (1 : ℝ) + ‖h m‖ ≤ Real.exp (‖h m‖) := by
                linarith [Real.add_one_le_exp (‖h m‖)]
              have hle := mul_le_mul_of_nonneg_left hx1
                (Real.exp_nonneg (∑ i ∈ Finset.range m, ‖h i‖))
              linarith
          _ = Real.exp (∑ i ∈ Finset.range (m + 1), ‖h i‖) - 1 := by
              rw [← Real.exp_add, Finset.sum_range_succ]
  -- Splitting an initial product off the tail.
  have hP_add : ∀ (N k : ℕ) (q : Quaternion ℝ),
      P (N + k) q = P N q * ((List.range k).map (fun i => fac (N + i) q)).prod := by
    intro N k q
    show ((List.range (N + k)).map (fun j => fac j q)).prod
        = ((List.range N).map (fun j => fac j q)).prod
          * ((List.range k).map (fun i => fac (N + i) q)).prod
    have hlist : List.range (N + k)
        = List.range N ++ List.map (fun i => N + i) (List.range k) := by
      have h1 : List.range (N + k) = List.range' 0 (N + k) := List.range_eq_range'
      have h2 : List.range N = List.range' 0 N := List.range_eq_range'
      have h3 : List.range' N k = List.map (fun i => N + i) (List.range k) :=
        List.range'_eq_map_range
      rw [h1, h2, ← h3]
      simpa using (List.range'_append (s := 0) (m := N) (n := k) (step := 1)).symm
    rw [hlist, List.map_append, List.prod_append, List.map_map]
    rfl
  have hP_succ : ∀ (n : ℕ) (q : Quaternion ℝ), P (n + 1) q = P n q * fac n q := by
    intro n q
    show ((List.range (n + 1)).map (fun j => fac j q)).prod
        = ((List.range n).map (fun j => fac j q)).prod * fac n q
    rw [List.prod_range_succ]
  have hP_sub : ∀ (k : ℕ) (q : Quaternion ℝ), P (k + 1) q - P k q = P k q * g k q := by
    intro k q
    rw [hP_succ k q, hfac_g]
    noncomm_ring
  -- Uniform Cauchy estimate on any compact set with a bound on `‖p‖`.
  have huniformCauchy : ∀ (K : Set (Quaternion ℝ)) (M : ℝ), 0 ≤ M →
      (∀ q ∈ K, ‖p q‖ ≤ M) → UniformCauchySeqOn (fun n q => P n q) atTop K := by
    intro K M hM hMK
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set C : ℝ := ∑' j, c j with hC_def
    have hC_nonneg : 0 ≤ C := by
      rw [hC_def]
      exact tsum_nonneg hc_nonneg
    set B : ℝ := M * C with hB_def
    set T : ℕ → ℝ := fun n => ∑' i, c (n + i) with hT_def
    have hT_summable : ∀ n, Summable (fun i => c (n + i)) := fun n => by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).2 hc_summable
    have hT_nonneg : ∀ n, 0 ≤ T n := by
      intro n
      rw [hT_def]
      exact tsum_nonneg (fun i => hc_nonneg _)
    have hT_tendsto : Tendsto T atTop (𝓝 0) := by
      have hpart : Tendsto (fun n => ∑ j ∈ Finset.range n, c j) atTop (𝓝 C) := by
        rw [hC_def]
        exact hc_summable.hasSum.tendsto_sum_nat
      have hEq : T = fun n => C - ∑ j ∈ Finset.range n, c j := by
        funext n
        rw [hT_def]
        beta_reduce
        have h := hc_summable.sum_add_tsum_nat_add n
        have hcomm : (∑' i, c (n + i)) = ∑' i, c (i + n) :=
          tsum_congr (fun i => by rw [Nat.add_comm])
        rw [hcomm]
        linarith
      rw [hEq]
      simpa using hpart.const_sub C
    have hT_mono : ∀ n N, N ≤ n → T n ≤ T N := by
      intro n N hN
      have hEq : ∀ k, T k = C - ∑ j ∈ Finset.range k, c j := by
        intro k
        rw [hT_def]
        beta_reduce
        have h := hc_summable.sum_add_tsum_nat_add k
        have hcomm : (∑' i, c (k + i)) = ∑' i, c (i + k) :=
          tsum_congr (fun i => by rw [Nat.add_comm])
        rw [hcomm]
        linarith
      have hmono : ∑ j ∈ Finset.range N, c j ≤ ∑ j ∈ Finset.range n, c j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_subset_range.mpr hN
        · intro i hi hni
          exact hc_nonneg i
      rw [hEq n, hEq N]
      linarith
    have hC_ge : ∀ k, ∑ j ∈ Finset.range k, c j ≤ C := by
      intro k
      rw [hC_def]
      exact hc_summable.sum_le_tsum (Finset.range k) (fun i _ => hc_nonneg i)
    have hPref : ∀ (k : ℕ) (q : Quaternion ℝ), q ∈ K → ‖P k q‖ ≤ Real.exp B := by
      intro k q hq
      have hP_eq : P k q = ((List.range k).map (fun i => (1 : Quaternion ℝ) + g i q)).prod := by
        show ((List.range k).map (fun j => fac j q)).prod
            = ((List.range k).map (fun i => 1 + g i q)).prod
        rw [List.map_congr_left]
        intro i _
        exact hfac_g i q
      rw [hP_eq, hB_def]
      refine (hnorm_prod_one_add_le (fun i => g i q) k).trans (Real.exp_le_exp.mpr ?_)
      calc ∑ i ∈ Finset.range k, ‖g i q‖
          ≤ ∑ i ∈ Finset.range k, M * c i := by
            apply Finset.sum_le_sum
            intro i _
            calc ‖g i q‖ = c i * ‖p q‖ := hg_bound i q
              _ ≤ c i * M := mul_le_mul_of_nonneg_left (hMK q hq) (hc_nonneg i)
              _ = M * c i := by ring
        _ = M * ∑ i ∈ Finset.range k, c i := by rw [Finset.mul_sum]
        _ ≤ M * C := mul_le_mul_of_nonneg_left (hC_ge k) hM
    have hdist_bound : ∀ (m n : ℕ), n ≤ m → ∀ q ∈ K,
        ‖P m q - P n q‖ ≤ Real.exp B * (M * T n) := by
      intro m n hnm q hq
      have htele : P m q - P n q
          = ∑ i ∈ Finset.range (m - n), (P (n + (i + 1)) q - P (n + i) q) := by
        have h := Finset.sum_range_sub (fun k => P (n + k) q) (m - n)
        rw [h, Nat.add_sub_cancel' hnm]
        simp
      rw [htele]
      refine (norm_sum_le _ _).trans ?_
      have hstepsum : ∑ i ∈ Finset.range (m - n), ‖P (n + (i + 1)) q - P (n + i) q‖
          = ∑ i ∈ Finset.range (m - n), ‖P (n + i) q * g (n + i) q‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show n + (i + 1) = (n + i) + 1 by omega, hP_sub]
      rw [hstepsum]
      calc ∑ i ∈ Finset.range (m - n), ‖P (n + i) q * g (n + i) q‖
          ≤ ∑ i ∈ Finset.range (m - n), Real.exp B * ‖g (n + i) q‖ := by
            apply Finset.sum_le_sum
            intro i _
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (hPref (n + i) q hq) (norm_nonneg _)
        _ = Real.exp B * ∑ i ∈ Finset.range (m - n), ‖g (n + i) q‖ := by
            rw [Finset.mul_sum]
        _ ≤ Real.exp B * (M * T n) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg B)
            calc ∑ i ∈ Finset.range (m - n), ‖g (n + i) q‖
                ≤ ∑ i ∈ Finset.range (m - n), M * c (n + i) := by
                  apply Finset.sum_le_sum
                  intro i _
                  calc ‖g (n + i) q‖ = c (n + i) * ‖p q‖ := hg_bound (n + i) q
                    _ ≤ c (n + i) * M :=
                        mul_le_mul_of_nonneg_left (hMK q hq) (hc_nonneg _)
                    _ = M * c (n + i) := by ring
              _ = M * ∑ i ∈ Finset.range (m - n), c (n + i) := by rw [Finset.mul_sum]
              _ ≤ M * T n := by
                  apply mul_le_mul_of_nonneg_left _ hM
                  rw [hT_def]
                  exact (hT_summable n).sum_le_tsum (Finset.range (m - n))
                    (fun i _ => hc_nonneg _)
    have hTend : Tendsto (fun n => Real.exp B * (M * T n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (Real.exp B * M) * T n) atTop (𝓝 ((Real.exp B * M) * 0)) :=
        Filter.Tendsto.const_mul (Real.exp B * M) hT_tendsto
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    have hlt : ∀ᶠ n in atTop, Real.exp B * (M * T n) < ε :=
      hTend.eventually (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlt
    refine ⟨N, ?_⟩
    intro m hm n hn q hq
    rcases le_total n m with hnm | hmn
    · rw [dist_eq_norm]
      exact (hdist_bound m n hnm q hq).trans_lt (hN n hn)
    · rw [dist_comm, dist_eq_norm]
      exact (hdist_bound n m hmn q hq).trans_lt (hN m hm)
  -- Pointwise convergence and the limiting function `X`.
  have hconv : ∀ q, ∃ l, Tendsto (fun n => P n q) atTop (𝓝 l) := by
    intro q
    have hUC := huniformCauchy {q} ‖p q‖ (norm_nonneg _) (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact le_rfl)
    have hcau : CauchySeq (fun n => P n q) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rw [Metric.uniformCauchySeqOn_iff] at hUC
      obtain ⟨N, hN⟩ := hUC ε hε
      exact ⟨N, fun m hm n hn => hN m hm n hn q (by simp)⟩
    exact cauchySeq_tendsto_of_complete hcau
  let X : Quaternion ℝ → Quaternion ℝ := fun q => Classical.choose (hconv q)
  have hX : ∀ q, Tendsto (fun n => P n q) atTop (𝓝 (X q)) := fun q => Classical.choose_spec (hconv q)
  -- Tails of a summable nonnegative sequence tend to zero.
  have htail_zero : ∀ (f : ℕ → ℝ), Summable f →
      Tendsto (fun n => ∑' i, f (n + i)) atTop (𝓝 0) := by
    intro f hf
    have hpart : Tendsto (fun n => ∑ j ∈ Finset.range n, f j) atTop (𝓝 (∑' j, f j)) :=
      hf.hasSum.tendsto_sum_nat
    have hEq : (fun n => ∑' i, f (n + i))
        = fun n => (∑' j, f j) - ∑ j ∈ Finset.range n, f j := by
      funext n
      have h := hf.sum_add_tsum_nat_add n
      have hcomm : (∑' i, f (n + i)) = ∑' i, f (i + n) :=
        tsum_congr (fun i => by rw [Nat.add_comm])
      rw [hcomm]
      linarith
    rw [hEq]
    simpa using hpart.const_sub (∑' j, f j)
  -- Product of nonzero elements is nonzero.
  have hprod_ne : ∀ (l : List (Quaternion ℝ)), (∀ x ∈ l, x ≠ 0) → l.prod ≠ 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
        intro h
        rw [List.prod_cons]
        exact mul_ne_zero (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))
  -- Single-factor zero-free criterion for every `j`.
  have hZF : ∀ j : ℕ,
      ((∀ q : Quaternion ℝ, 1 - η < q.re → fac j q ≠ 0) ↔
        4 * (μ j) ^ 2 * η * (1 - η) ≤ δ ^ 2) := by
    intro j
    by_cases hμ0 : μ j = 0
    · rw [hμ0]
      constructor
      · intro _
        nlinarith [sq_nonneg δ]
      · intro _ q _
        show (1 : Quaternion ℝ) - hgg j q ≠ 0
        simp [hgg, c, hμ0]
    · have h := Conjectures.Goldbach.LiLiuSpectralZeroFreeFactor δ (μ j) η hδ hμ0 hη hη2
      simpa [fac, hgg, c, p] using h
  refine ⟨X, ?_, ?_⟩
  · -- Uniform convergence on every compact set inside the region.
    intro K hK _
    have hp_cont : Continuous p := by
      show Continuous (fun q : Quaternion ℝ => q * ((1 : Quaternion ℝ) - q))
      exact continuous_id.mul (continuous_const.sub continuous_id)
    obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (f := p) hp_cont.continuousOn
    have hUC := huniformCauchy K (max C0 0) (le_max_right _ _)
      (fun q hq => (hC0 q hq).trans (le_max_left _ _))
    have ht := hUC.tendstoUniformlyOn_of_tendsto (fun q hq => hX q)
    simpa [P, fac, hgg, c, p] using ht
  · constructor
    · -- Forward direction: nonvanishing forces all the size bounds.
      intro hXzero j
      by_contra hcon
      have hnot : ¬ (∀ q : Quaternion ℝ, 1 - η < q.re → fac j q ≠ 0) := by
        intro hzf
        exact hcon ((hZF j).mp hzf)
      push Not at hnot
      obtain ⟨q0, hq0re, hq0z⟩ := hnot
      have hPzero : ∀ n, j < n → P n q0 = 0 := by
        intro n hn
        show ((List.range n).map (fun k => fac k q0)).prod = 0
        apply List.prod_eq_zero
        rw [List.mem_map]
        exact ⟨j, List.mem_range.mpr hn, hq0z⟩
      have heq : (fun _ : ℕ => (0 : Quaternion ℝ)) =ᶠ[atTop] (fun n => P n q0) := by
        apply Filter.eventually_atTop.mpr
        exact ⟨j + 1, fun n hn => by
          change (0 : Quaternion ℝ) = P n q0
          rw [hPzero n (Nat.lt_of_succ_le hn)]⟩
      have hzero : Tendsto (fun n => P n q0) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (0 : Quaternion ℝ))).congr' heq
      have hXq0 : X q0 = 0 := tendsto_nhds_unique (hX q0) hzero
      exact hXzero q0 hq0re hXq0
    · -- Converse: the bounds make every factor, and hence the product, nonzero.
      intro hbound q hq
      have hfac : ∀ j, fac j q ≠ 0 := fun j => (hZF j).mpr (hbound j) q hq
      have hsum_g : Summable (fun j => ‖g j q‖) :=
        Summable.of_nonneg_of_le (fun j => norm_nonneg _)
          (fun j => by
            rw [hg_bound j q]
            exact le_of_eq (mul_comm _ _))
          (hc_summable.mul_left ‖p q‖)
      have htail_tend : Tendsto (fun N => ∑' i, ‖g (N + i) q‖) atTop (𝓝 0) :=
        htail_zero (fun j => ‖g j q‖) hsum_g
      have hexp_tend : Tendsto (fun N => Real.exp (∑' i, ‖g (N + i) q‖)) atTop (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto 0).comp htail_tend
        have h' : Tendsto (fun N => Real.exp (∑' i, ‖g (N + i) q‖)) atTop (𝓝 (Real.exp 0)) :=
          Filter.Tendsto.congr (f₁ := Real.exp ∘ (fun N => ∑' i, ‖g (N + i) q‖))
            (fun N => rfl) h
        simpa using h'
      have hev : ∀ᶠ N in atTop, Real.exp (∑' i, ‖g (N + i) q‖) - 1 < 1 / 2 := by
        have hsub : Tendsto (fun N => Real.exp (∑' i, ‖g (N + i) q‖) - 1) atTop (𝓝 0) := by
          have h := Filter.Tendsto.sub hexp_tend (tendsto_const_nhds (x := (1 : ℝ)))
          simpa using h
        exact hsub.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      have hPN_ne : P N q ≠ 0 := by
        show ((List.range N).map (fun k => fac k q)).prod ≠ 0
        apply hprod_ne
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨k, _, rfl⟩ := hx
        exact hfac k
      have hPN_pos : 0 < ‖P N q‖ := norm_pos_iff.mpr hPN_ne
      have hsum_shift : Summable (fun i => ‖g (N + i) q‖) := by
        simpa [Nat.add_comm] using (summable_nat_add_iff N).2 hsum_g
      have hlower : ∀ᶠ n in atTop, ‖P N q‖ / 2 ≤ ‖P n q‖ := by
        apply Filter.eventually_atTop.mpr
        refine ⟨N, fun n hn => ?_⟩
        have hdec : P n q
            = P N q * ((List.range (n - N)).map (fun i => fac (N + i) q)).prod := by
          have h := hP_add N (n - N) q
          rwa [Nat.add_sub_cancel' hn] at h
        have hQ_eq : ((List.range (n - N)).map (fun i => fac (N + i) q)).prod
            = ((List.range (n - N)).map (fun i => (1 : Quaternion ℝ) + g (N + i) q)).prod := by
          rw [List.map_congr_left]
          intro i _
          exact hfac_g (N + i) q
        have hQsub :
            ‖((List.range (n - N)).map (fun i => (1 : Quaternion ℝ) + g (N + i) q)).prod - 1‖
              ≤ Real.exp (∑' i, ‖g (N + i) q‖) - 1 := by
          refine (hnorm_prod_sub_one_le (fun i => g (N + i) q) (n - N)).trans ?_
          apply sub_le_sub_right
          apply Real.exp_le_exp.mpr
          exact hsum_shift.sum_le_tsum (Finset.range (n - N)) (fun i _ => norm_nonneg _)
        have hQlt :
            ‖((List.range (n - N)).map (fun i => (1 : Quaternion ℝ) + g (N + i) q)).prod - 1‖
              < 1 / 2 := hQsub.trans_lt (hN N le_rfl)
        have hQnorm : (1 : ℝ) / 2 ≤
            ‖((List.range (n - N)).map (fun i => (1 : Quaternion ℝ) + g (N + i) q)).prod‖ := by
          have h := abs_norm_sub_norm_le
            ((List.range (n - N)).map (fun i => (1 : Quaternion ℝ) + g (N + i) q)).prod
            (1 : Quaternion ℝ)
          rw [norm_one] at h
          have h2 : |‖((List.range (n - N)).map (fun i => (1 : Quaternion ℝ) + g (N + i) q)).prod‖
              - 1| < 1 / 2 := lt_of_le_of_lt h hQlt
          have := (abs_lt.mp h2).1
          linarith
        rw [hdec, hQ_eq, norm_mul]
        have hmul := mul_le_mul_of_nonneg_left hQnorm (norm_nonneg (P N q))
        nlinarith
      have hlim : ‖P N q‖ / 2 ≤ ‖X q‖ := by
        have hnorm_tend : Tendsto (fun n => ‖P n q‖) atTop (𝓝 ‖X q‖) :=
          (continuous_norm.tendsto (X q)).comp (hX q)
        exact le_of_tendsto_of_tendsto (tendsto_const_nhds (x := ‖P N q‖ / 2))
          hnorm_tend hlower
      have hXpos : 0 < ‖X q‖ := lt_of_lt_of_le (by linarith) hlim
      exact norm_pos_iff.mp hXpos
