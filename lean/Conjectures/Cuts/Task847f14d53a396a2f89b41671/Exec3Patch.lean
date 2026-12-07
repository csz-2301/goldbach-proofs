import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Head

noncomputable section
namespace M847f.Exec3
open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec2
open M847f.TileBound M847f.MobProfile M847f.RoughMobius M847f.StreamProfile Finset

-- ---------- Single-point Patch at j = 360819808 (rUp = 20151750, rLo = 20151751) ----------

def cpUp_22a : GridCheckpointUp :=
  ⟨20151750, 10536211089095, 2701427817796356758116, 18337886010836, 3890893481769132295809,
   10298218158653, 1718649155200165611416, 2474005316786, 301544805462433143490,
   176935525272, 13720258115600860512, 692524449, 23917568213016884, 0, 0,
   ⟨1878, 27159356073278183, 27159356073278456, (-272), (-590548655370436477007), (-590548655370436464947), 274, 128643255562490535477⟩⟩

def cpUp_22b : GridCheckpointUp :=
  ⟨20151751, 10536212787833, 2701428274318138050438, 18337889482793, 3890894254983287078013,
   10298220249713, 1718649524614443991252, 2474005862636, 301544876763875145990,
   176935612212, 13720265469468055872, 692524449, 23917568213016884, 0, 0,
   ⟨1878, 27159356073278183, 27159356073278456, (-272), (-590548655370436477007), (-590548655370436464947), 274, 128643255562490535477⟩⟩

def cpLo_22a : GridCheckpointLo :=
  ⟨20151751, 10536212787833, 2701428274318138050438, 18337880801354, 3890892321603503433450,
   10298222367569, 1718649898762605592112, 2474003888596, 301544618905679910960,
   176936107602, 13720307372306478912, 692521929, 23917471075806644, 0, 0,
   ⟨1878, 27159356073278183, 27159356073278456, (-272), (-590548655370436477007), (-590548655370436464947), 274, 128643255562490535477⟩⟩

def cpLo_22b : GridCheckpointLo :=
  ⟨20151752, 10536214486179, 2701428730734575983638, 18337884270761, 3890893094249755954359,
   10298224455837, 1718650267683647425496, 2474004440706, 301544691024829197120,
   176936202762, 13720315421469129792, 692521929, 23917471075806644, 0, 0,
   ⟨1878, 27159356073278183, 27159356073278456, (-272), (-590548655370436477007), (-590548655370436464947), 274, 128643255562490535477⟩⟩

-- Exact 1-2 bin slice checks from cachedPowerData (evaluated sequentially as def boxes)
set_option maxHeartbeats 0 in
def ok_sl_u2 : PLift ((cachedPowerData.st2.slice (pos2Up 20151750) 2).2 = 14248420636218) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_u3 : PLift ((cachedPowerData.st3.slice (pos3Up 20151750) 2).2 = 29087416092132) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_u4 : PLift ((cachedPowerData.st4.slice (pos4Up 20151750) 2).2 = 17586818378100) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_u5 : PLift ((cachedPowerData.st5.slice (pos5Up 20151750) 2).2 = 4555853279100) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_u6 : PLift ((cachedPowerData.st6.slice (pos6Up 20151750) 1).2 = 86940) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_u7 : PLift ((cachedPowerData.st7.slice (pos7Up 20151750) 1).2 = 0) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok_sl_l2 : PLift ((cachedPowerData.st2.slice (pos2Lo 20151751) 2).2 = 14254896640816) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_l3 : PLift ((cachedPowerData.st3.slice (pos3Lo 20151751) 2).2 = 29066880778422) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_l4 : PLift ((cachedPowerData.st4.slice (pos4Lo 20151751) 2).2 = 17448104361688) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_l5 : PLift ((cachedPowerData.st5.slice (pos5Lo 20151751) 2).2 = 4629505259210) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_l6 : PLift ((cachedPowerData.st6.slice (pos6Lo 20151751) 1).2 = 95160) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_sl_l7 : PLift ((cachedPowerData.st7.slice (pos7Lo 20151751) 1).2 = 0) := ⟨by decide +kernel⟩

private theorem stream24_two_vals {f : ℕ → ℕ} {st : Stream24} {p raw : ℕ}
    (hv : st.Valid f) (hge : st.baseIdx ≤ p) (hlen : 2 ≤ st.blockBins)
    (hbd : p + 2 ≤ st.baseIdx + st.blocks.length * st.blockBins)
    (hsl : (st.slice p 2).2 = raw) :
    f p = raw % 2 ^ 24 ∧ f (p + 1) = raw / 2 ^ 24 := by
  have hsp := (Stream24.slice_spec hv hge hlen hbd).2.2.2.2
  rw [hsl] at hsp
  have hlt0 : f p < 2 ^ 24 := hv.2.1 p hge (by omega)
  have hlt1 : f (p + 1) < 2 ^ 24 := hv.2.1 (p + 1) (by omega) (by omega)
  have hw : word (2 ^ 24) 2 (fun i => f (p + i)) = f p + 2 ^ 24 * f (p + 1) := by
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, Nat.mul_one, pow_one]
    ring
  rw [hw] at hsp
  rw [hsp]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt0]
  · rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 24), Nat.div_eq_of_lt hlt0, Nat.zero_add]

private theorem stream24_one_val {f : ℕ → ℕ} {st : Stream24} {p raw : ℕ}
    (hv : st.Valid f) (hge : st.baseIdx ≤ p) (hlen : 1 ≤ st.blockBins)
    (hbd : p + 1 ≤ st.baseIdx + st.blocks.length * st.blockBins)
    (hsl : (st.slice p 1).2 = raw) :
    f p = raw := by
  have hsp := (Stream24.slice_spec hv hge hlen hbd).2.2.2.2
  rw [hsl] at hsp
  have hw : word (2 ^ 24) 1 (fun i => f (p + i)) = f p := by
    simp [word]
  rw [hw] at hsp
  exact hsp.symm

private theorem pq_step2 {f : ℕ → ℕ} {p P Q P' Q' a b : ℕ}
    (hP : P = ∑ i ∈ range p, f i) (hQ : Q = ∑ i ∈ range p, i * f i)
    (ha : f p = a) (hb : f (p + 1) = b)
    (hP' : P' = P + a + b) (hQ' : Q' = Q + p * a + (p + 1) * b) :
    P' = ∑ i ∈ range (p + 2), f i ∧ Q' = ∑ i ∈ range (p + 2), i * f i := by
  constructor
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hP, ha, hb, hP']
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hQ, ha, hb, hQ']

private theorem pq_step1_coarse {g : ℕ → ℕ} {p P Q P' Q' a : ℕ}
    (hP : P = ∑ i ∈ range p, g i) (hQ : Q = ∑ i ∈ range p, (4 * i) * g i)
    (ha : g p = a)
    (hP' : P' = P + a) (hQ' : Q' = Q + (4 * p) * a) :
    P' = ∑ i ∈ range (p + 1), g i ∧ Q' = ∑ i ∈ range (p + 1), (4 * i) * g i := by
  constructor
  · rw [Finset.sum_range_succ, ← hP, ha, hP']
  · rw [Finset.sum_range_succ, ← hQ, ha, hQ']

-- Tight upper bound on exp((360819808 + 1/2) / M) < 1879 * B
private theorem rowAnchor_11011_val :
    M847f.MicroAnchor.rowAnchor 11011 = 2555058710385513697239534100970025115795977 := by
  decide +kernel

private theorem node_360819808_div_B :
    M847f.MonotonicityBridge.node 360819808 / B = 1878 := by
  have hbr := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
    (fun r hr => M847f.MicroAnchor.rowAnchor_bounds hr) (j := 360819808) (by decide)
  have hlo_n : 1878 * B ≤ (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor 360819808).1 := by
    decide +kernel
  have hge_1878 : 1878 * B ≤ M847f.MonotonicityBridge.node 360819808 :=
    le_trans hlo_n (Nat.le_floor hbr.1)
  have hra := M847f.MicroAnchor.rowAnchor_bounds (r := 11011) (by decide)
  rw [rowAnchor_11011_val] at hra
  have her : Real.exp ((11011 : ℝ) / 354) ≤ (32249374834681 : ℝ) := by
    have hq_pos : (0 : ℝ) < (Q : ℝ) * (1 - ((2 * 11011 : ℕ) : ℝ) / (Q : ℝ)) := by
      norm_num [Q]
    have hmul : Real.exp ((11011 : ℝ) / 354) *
        ((Q : ℝ) * (1 - ((2 * 11011 : ℕ) : ℝ) / (Q : ℝ))) ≤
        ((2555058710385513697239534100970025115795977 : ℕ) : ℝ) := by
      linarith [hra.1]
    have hnum : ((2555058710385513697239534100970025115795977 : ℕ) : ℝ) ≤
        (32249374834681 : ℝ) * ((Q : ℝ) * (1 - ((2 * 11011 : ℕ) : ℝ) / (Q : ℝ))) := by
      norm_num [Q]
    nlinarith
  let u : ℝ := (22721 : ℝ) / (23199744 : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; norm_num [u]
  have hsum4 : ∑ k ∈ range 4, u ^ k / (k.factorial : ℝ) = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hbd := Real.exp_bound (x := u) (n := 4) hu1 (by decide : 0 < 4)
  have heu : Real.exp u ≤ (1000979844 : ℝ) / (1000000000 : ℝ) := by
    rw [hsum4, abs_of_nonneg hu0] at hbd
    have h596 : ((Nat.succ 4 : ℕ) : ℝ) / ((4).factorial * (4 : ℕ) : ℝ) = 5 / 96 := by norm_num [Nat.factorial]
    rw [h596] at hbd
    have h1 := (abs_sub_le_iff.mp hbd).1
    have h2 : (1 + u + u ^ 2 / 2 + u ^ 3 / 6) + u ^ 4 * (5 / 96 : ℝ) ≤ (1000979844 : ℝ) / (1000000000 : ℝ) := by
      norm_num [u]
    linarith
  have hexp_split : Real.exp (((360819808 : ℝ) + 1 / 2) / (M : ℝ)) = Real.exp ((11011 : ℝ) / 354) * Real.exp u := by
    rw [← Real.exp_add]; congr 1; norm_num [M, u]
  have hexp_lt : Real.exp (((360819808 : ℝ) + 1 / 2) / (M : ℝ)) < ((1879 * B : ℕ) : ℝ) := by
    rw [hexp_split]
    have hprod : Real.exp ((11011 : ℝ) / 354) * Real.exp u ≤
        (32249374834681 : ℝ) * ((1000979844 : ℝ) / (1000000000 : ℝ)) :=
      mul_le_mul her heu (Real.exp_pos _).le (by norm_num)
    have hcmp : (32249374834681 : ℝ) * ((1000979844 : ℝ) / (1000000000 : ℝ)) < ((1879 * B : ℕ) : ℝ) := by
      norm_num [B]
    linarith
  have hlt_1879 : M847f.MonotonicityBridge.node 360819808 < 1879 * B := by
    unfold M847f.MonotonicityBridge.node
    exact (Nat.floor_lt (Real.exp_pos _).le).mpr hexp_lt
  have hdiv_ge : 1878 ≤ M847f.MonotonicityBridge.node 360819808 / B := by
    exact (Nat.le_div_iff_mul_le (by decide : 0 < B)).mpr hge_1878
  have hdiv_lt : M847f.MonotonicityBridge.node 360819808 / B < 1879 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr hlt_1879
  omega

-- Local copies of Part2 private helpers needed for single-point soundness
private theorem logB_bounds56_p :
    ((34 * M847f.RoundedLog.log2Lo56 : ℕ) : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) ∧
    (Q56 : ℝ) * Real.log (B : ℝ) ≤ ((34 * M847f.RoundedLog.log2Hi56 : ℕ) : ℝ) := by
  have hB : (B : ℝ) = (2 : ℝ) ^ (34 : ℕ) := by norm_num [B]
  rw [hB, Real.log_pow]
  have h2 := M847f.RoundedLog.log2_bounds56
  push_cast
  constructor <;> linarith [h2.1, h2.2]

private theorem lg_D_large_eq_p (w B0 n : ℕ) :
    M847f.LargeGrouped.D (M847f.LargeGrouped.rough w (ArithmeticFunction.moebius : M847f.LargeGrouped.AF) *
      M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough w (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B0) n =
    M847f.LogSplit.D (M847f.LogSplit.rough w (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
      M847f.LogSplit.largeFactors (M847f.LogSplit.rough w (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B0) n := by
  simp only [M847f.LargeGrouped.D, M847f.LogSplit.D, ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply,
    ArithmeticFunction.coe_mk, ArithmeticFunction.mul_apply]
  congr 1; apply Finset.sum_congr rfl; intro p _
  have hlf : M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough w (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B0 p.2 =
      M847f.LogSplit.largeFactors (M847f.LogSplit.rough w (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B0 p.2 := by
    change (if B0 < p.2 then (if p.2.Coprime w then (ArithmeticFunction.zeta : M847f.LargeGrouped.AF) p.2 else 0) else 0) =
      (if p.2.Coprime w then (ArithmeticFunction.zeta : M847f.LogSplit.AF) p.2 else 0) -
        (if p.2 ≤ B0 then (if p.2.Coprime w then (ArithmeticFunction.zeta : M847f.LogSplit.AF) p.2 else 0) else 0)
    by_cases h : B0 < p.2
    · have hle : ¬ p.2 ≤ B0 := by omega
      simp [h, hle]
    · have hle : p.2 ≤ B0 := by omega
      simp [h, hle]
  rw [hlf]; rfl

private theorem short_840M_upper_p
    {j : ℕ} (hj_lo : jMin + 2 ≤ j) (_hj_hi : j ≤ jMax)
    (hnode_pos : 0 < M847f.MonotonicityBridge.node j)
    (P1 Q1 P2 Q2 P3 Q3 P4 Q4 P5 Q5 P6 Q6 P7 Q7 P8 Q8 : ℕ)
    (hP1 : P1 = ∑ i ∈ range lenB, fk 1 i) (hQ1 : Q1 = ∑ i ∈ range lenB, i * fk 1 i)
    (hP2 : P2 = ∑ i ∈ range (j - 2 * off - 1), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (j - 2 * off - 1), i * fk 2 i)
    (hP3 : P3 = ∑ i ∈ range (j - 3 * off + 1), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (j - 3 * off + 1), i * fk 3 i)
    (hP4 : P4 = ∑ i ∈ range (j - 4 * off - 3), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (j - 4 * off - 3), i * fk 4 i)
    (hP5 : P5 = ∑ i ∈ range (j - 5 * off + 1), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (j - 5 * off + 1), i * fk 5 i)
    (hP6 : P6 = ∑ i ∈ range ((j - 6 * off - 24) / 4 + 1), gk 6 i)
    (hQ6 : Q6 = ∑ i ∈ range ((j - 6 * off - 24) / 4 + 1), (4 * i) * gk 6 i)
    (hP7 : P7 = ∑ i ∈ range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0), gk 7 i)
    (hQ7 : Q7 = ∑ i ∈ range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0), (4 * i) * gk 7 i)
    (hP8 : P8 = ∑ i ∈ range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0), gk 8 i)
    (hQ8 : Q8 = ∑ i ∈ range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0), (4 * i) * gk 8 i) :
    let x := M847f.MonotonicityBridge.node j
    let oddS := 840 * ((off + 1) * P1 + Q1) + 280 * ((3 * off + 3) * P3 + Q3) +
      168 * ((5 * off + 5) * P5 + Q5) + 120 * ((7 * off + 28) * P7 + Q7)
    let evenS := (840 * off - 3) * P2 + 420 * Q2 + (840 * off - 3) * P4 + 210 * Q4 +
      (840 * off - 3) * P6 + 140 * Q6 + (840 * off - 3) * P8 + 105 * Q8
    (840 * M : ℝ) * (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) ≤
      (oddS : ℝ) - (evenS : ℝ) := by
  intro x oddS evenS
  have hlog := M847f.MonotonicityBridge.node_log_bounds (j := j) (by dsimp [jMin] at *; omega)
  have hwF (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    M847f.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 1) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_fine hlog.1 hlog.2
  have hwC (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    M847f.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 4) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_coarse hlog.1 hlog.2
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hsum8 : (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
      ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) =
      (1 / (1 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 1) n) -
      (1 / (2 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 2) n) +
      (1 / (3 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 3) n) -
      (1 / (4 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 4) n) +
      (1 / (5 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 5) n) -
      (1 / (6 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 6) n) +
      (1 / (7 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 7) n) -
      (1 / (8 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 8) n) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  rw [hsum8]
  have ht1 : (840 * M : ℝ) * ((1 / (1 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 1) n) ≤
      ((840 * ((off + 1) * P1 + Q1) : ℕ) : ℝ) := by
    have hle := (hwF 1 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (1 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hpad : ∑ i ∈ range (j - 1 * off + 1), M847f.BinTransfer.highWeight M off 1 1 i * (fk 1 i : ℝ) =
        ∑ i ∈ range lenB, M847f.BinTransfer.highWeight M off 1 1 i * (fk 1 i : ℝ) := by
      have hsub : j - 1 * off + 1 = lenB + (j - 1 * off + 1 - lenB) := by dsimp [jMin, off, r0, R, lenB, nRows] at *; omega
      rw [hsub, Finset.sum_range_add]
      have hz : ∑ i ∈ range (j - 1 * off + 1 - lenB),
          M847f.BinTransfer.highWeight M off 1 1 (lenB + i) * (fk 1 (lenB + i) : ℝ) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [fk_one_zero_ge (by omega)]; simp)
      rw [hz, add_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 1)) hMpos.le
    rw [hsf, hpad] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 1) (s := 1) (c := 840) (N := lenB) (by decide) (by decide) (fk 1)
    simp only [Nat.cast_one] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP1, hQ1]; exact hmul
  have ht2 : (((840 * off - 3) * P2 + 420 * Q2 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (2 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 2) n) := by
    have hle := (hwF 2 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 2 * off + 1 * i + 2 * 1 ≤ j) = range (j - 2 * off - 1) := by
      have h1 : (range (j + 1)).filter (fun i => 2 * off + 1 * i + 2 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (2 * off + 2) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (2 * off + 2) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 2)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 2) (s := 1) (c := 420) (N := j - 2 * off - 1) (by decide) (by decide) (fk 2)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP2, hQ2]; exact hmul
  have ht3 : (840 * M : ℝ) * ((1 / (3 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 3) n) ≤
      ((280 * ((3 * off + 3) * P3 + Q3) : ℕ) : ℝ) := by
    have hle := (hwF 3 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (3 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 3)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 3) (s := 1) (c := 280) (N := j - 3 * off + 1) (by decide) (by decide) (fk 3)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP3, hQ3]; exact hmul
  have ht4 : (((840 * off - 3) * P4 + 210 * Q4 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (4 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 4) n) := by
    have hle := (hwF 4 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 4 * off + 1 * i + 4 * 1 ≤ j) = range (j - 4 * off - 3) := by
      have h1 : (range (j + 1)).filter (fun i => 4 * off + 1 * i + 4 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (4 * off + 4) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (4 * off + 4) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 4)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 4) (s := 1) (c := 210) (N := j - 4 * off - 3) (by decide) (by decide) (fk 4)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP4, hQ4]; exact hmul
  have ht5 : (840 * M : ℝ) * ((1 / (5 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 5) n) ≤
      ((168 * ((5 * off + 5) * P5 + Q5) : ℕ) : ℝ) := by
    have hle := (hwF 5 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (5 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 5)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 5) (s := 1) (c := 168) (N := j - 5 * off + 1) (by decide) (by decide) (fk 5)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP5, hQ5]; exact hmul
  have ht6 : (((840 * off - 3) * P6 + 140 * Q6 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (6 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 6) n) := by
    have hle := (hwC 6 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 6 * off + 4 * i + 6 * 4 ≤ j) = range ((j - 6 * off - 24) / 4 + 1) := by
      have h1 : (range (j + 1)).filter (fun i => 6 * off + 4 * i + 6 * 4 ≤ j) =
          (range (j + 1)).filter (fun i => (6 * off + 24) + 4 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_coarse_lo j (6 * off + 24) (by decide),
        ite_eq_left (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 6)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 6) (s := 4) (c := 140) (N := (j - 6 * off - 24) / 4 + 1) (by decide) (by decide) (gk 6)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul
    rw [hP6, hQ6]; exact hmul
  have ht7 : (840 * M : ℝ) * ((1 / (7 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 7) n) ≤
      ((120 * ((7 * off + 28) * P7 + Q7) : ℕ) : ℝ) := by
    have hle := (hwC 7 (by omega) (by omega)).2
    have hsf : (range (j + 1)).filter (fun i => 7 * off + 4 * i ≤ j) =
        range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0) := by
      rw [M847f.Stage3.filter_coarse_lo j (7 * off) (by decide)]
      by_cases hge : 7 * off ≤ j
      · simp only [hge, ↓reduceIte]
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 7)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 7) (s := 4) (c := 120)
      (N := if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0) (by decide) (by decide) (gk 7)
    simp only [Nat.cast_ofNat] at heq; rw [heq, show 7 * 4 = 28 by decide] at hmul
    rw [hP7, hQ7]; exact hmul
  have ht8 : (((840 * off - 3) * P8 + 105 * Q8 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (8 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 8) n) := by
    have hle := (hwC 8 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 8 * off + 4 * i + 8 * 4 ≤ j) =
        range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0) := by
      have h1 : (range (j + 1)).filter (fun i => 8 * off + 4 * i + 8 * 4 ≤ j) =
          (range (j + 1)).filter (fun i => (8 * off + 32) + 4 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_coarse_lo j (8 * off + 32) (by decide)]
      by_cases hge : 8 * off + 32 ≤ j
      · simp only [hge, ↓reduceIte]; apply congrArg Finset.range; omega
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 8)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 8) (s := 4) (c := 105)
      (N := if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0) (by decide) (by decide) (gk 8)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul
    rw [hP8, hQ8]; exact hmul
  have hodd_cast : (oddS : ℝ) =
      ((840 * ((off + 1) * P1 + Q1) : ℕ) : ℝ) + ((280 * ((3 * off + 3) * P3 + Q3) : ℕ) : ℝ) +
      ((168 * ((5 * off + 5) * P5 + Q5) : ℕ) : ℝ) + ((120 * ((7 * off + 28) * P7 + Q7) : ℕ) : ℝ) := by
    dsimp only [oddS]; push_cast; ring
  have heven_cast : (evenS : ℝ) =
      (((840 * off - 3) * P2 + 420 * Q2 : ℕ) : ℝ) + (((840 * off - 3) * P4 + 210 * Q4 : ℕ) : ℝ) +
      (((840 * off - 3) * P6 + 140 * Q6 : ℕ) : ℝ) + (((840 * off - 3) * P8 + 105 * Q8 : ℕ) : ℝ) := by
    dsimp only [evenS]; push_cast; ring
  rw [hodd_cast, heven_cast]
  linarith [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

private theorem short_840M_lower_p
    {j : ℕ} (hj_lo : jMin ≤ j) (_hj_hi : j ≤ jMax)
    (hnode_pos : 0 < M847f.MonotonicityBridge.node j)
    (P1 Q1 P2 Q2 P3 Q3 P4 Q4 P5 Q5 P6 Q6 P7 Q7 P8 Q8 : ℕ)
    (hP1 : P1 = ∑ i ∈ range lenB, fk 1 i) (hQ1 : Q1 = ∑ i ∈ range lenB, i * fk 1 i)
    (hP2 : P2 = ∑ i ∈ range (j - 2 * off + 1), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (j - 2 * off + 1), i * fk 2 i)
    (hP3 : P3 = ∑ i ∈ range (j - 3 * off - 2), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (j - 3 * off - 2), i * fk 3 i)
    (hP4 : P4 = ∑ i ∈ range (j - 4 * off + 1), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (j - 4 * off + 1), i * fk 4 i)
    (hP5 : P5 = ∑ i ∈ range (j - 5 * off - 4), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (j - 5 * off - 4), i * fk 5 i)
    (hP6 : P6 = ∑ i ∈ range ((j - 6 * off) / 4 + 1), gk 6 i)
    (hQ6 : Q6 = ∑ i ∈ range ((j - 6 * off) / 4 + 1), (4 * i) * gk 6 i)
    (hP7 : P7 = ∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), gk 7 i)
    (hQ7 : Q7 = ∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), (4 * i) * gk 7 i)
    (hP8 : P8 = ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), gk 8 i)
    (hQ8 : Q8 = ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), (4 * i) * gk 8 i) :
    let x := M847f.MonotonicityBridge.node j
    let oddS := (840 * off - 3) * P1 + 840 * Q1 + (840 * off - 3) * P3 + 280 * Q3 +
      (840 * off - 3) * P5 + 168 * Q5 + (840 * off - 3) * P7 + 120 * Q7
    let evenS := 420 * ((2 * off + 2) * P2 + Q2) + 210 * ((4 * off + 4) * P4 + Q4) +
      140 * ((6 * off + 24) * P6 + Q6) + 105 * ((8 * off + 32) * P8 + Q8)
    (oddS : ℝ) - (evenS : ℝ) ≤
      (840 * M : ℝ) * (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) := by
  intro x oddS evenS
  have hlog := M847f.MonotonicityBridge.node_log_bounds (j := j) (by dsimp [jMin] at *; omega)
  have hwF (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    M847f.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 1) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_fine hlog.1 hlog.2
  have hwC (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    M847f.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 4) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_coarse hlog.1 hlog.2
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hsum8 : (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
      ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) =
      (1 / (1 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 1) n) -
      (1 / (2 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 2) n) +
      (1 / (3 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 3) n) -
      (1 / (4 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 4) n) +
      (1 / (5 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 5) n) -
      (1 / (6 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 6) n) +
      (1 / (7 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 7) n) -
      (1 / (8 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 8) n) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  rw [hsum8]
  have ht1 : (((840 * off - 3) * P1 + 840 * Q1 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (1 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 1) n) := by
    have hle := (hwF 1 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 1 * off + 1 * i + 1 * 1 ≤ j) = range (j - off) := by
      have h1 : (range (j + 1)).filter (fun i => 1 * off + 1 * i + 1 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (off + 1) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (off + 1) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hpad : ∑ i ∈ range (j - off), M847f.BinTransfer.lowWeight M off 1 1 (1 / 280) i * (fk 1 i : ℝ) =
        ∑ i ∈ range lenB, M847f.BinTransfer.lowWeight M off 1 1 (1 / 280) i * (fk 1 i : ℝ) := by
      have hsub : j - off = lenB + (j - off - lenB) := by dsimp [jMin, off, r0, R, lenB, nRows] at *; omega
      rw [hsub, Finset.sum_range_add]
      have hz : ∑ i ∈ range (j - off - lenB),
          M847f.BinTransfer.lowWeight M off 1 1 (1 / 280) (lenB + i) * (fk 1 (lenB + i) : ℝ) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [fk_one_zero_ge (by omega)]; simp)
      rw [hz, add_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 1)) hMpos.le
    rw [hsf, hpad] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 1) (s := 1) (c := 840) (N := lenB) (by decide) (by decide) (fk 1)
    simp only [Nat.cast_one] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP1, hQ1]; exact hmul
  have ht2 : (840 * M : ℝ) * ((1 / (2 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 2) n) ≤
      ((420 * ((2 * off + 2) * P2 + Q2) : ℕ) : ℝ) := by
    have hle := (hwF 2 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (2 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 2)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 2) (s := 1) (c := 420) (N := j - 2 * off + 1) (by decide) (by decide) (fk 2)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP2, hQ2]; exact hmul
  have ht3 : (((840 * off - 3) * P3 + 280 * Q3 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (3 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 3) n) := by
    have hle := (hwF 3 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 3 * off + 1 * i + 3 * 1 ≤ j) = range (j - 3 * off - 2) := by
      have h1 : (range (j + 1)).filter (fun i => 3 * off + 1 * i + 3 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (3 * off + 3) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (3 * off + 3) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 3)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 3) (s := 1) (c := 280) (N := j - 3 * off - 2) (by decide) (by decide) (fk 3)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP3, hQ3]; exact hmul
  have ht4 : (840 * M : ℝ) * ((1 / (4 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 4) n) ≤
      ((210 * ((4 * off + 4) * P4 + Q4) : ℕ) : ℝ) := by
    have hle := (hwF 4 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (4 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 4)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 4) (s := 1) (c := 210) (N := j - 4 * off + 1) (by decide) (by decide) (fk 4)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP4, hQ4]; exact hmul
  have ht5 : (((840 * off - 3) * P5 + 168 * Q5 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (5 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 5) n) := by
    have hle := (hwF 5 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 5 * off + 1 * i + 5 * 1 ≤ j) = range (j - 5 * off - 4) := by
      have h1 : (range (j + 1)).filter (fun i => 5 * off + 1 * i + 5 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (5 * off + 5) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (5 * off + 5) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 5)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 5) (s := 1) (c := 168) (N := j - 5 * off - 4) (by decide) (by decide) (fk 5)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP5, hQ5]; exact hmul
  have ht6 : (840 * M : ℝ) * ((1 / (6 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 6) n) ≤
      ((140 * ((6 * off + 24) * P6 + Q6) : ℕ) : ℝ) := by
    have hle := (hwC 6 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_coarse_hi j (6 * off) (by decide) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 6)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 6) (s := 4) (c := 140) (N := (j - 6 * off) / 4 + 1) (by decide) (by decide) (gk 6)
    simp only [Nat.cast_ofNat] at heq; rw [heq, show 6 * 4 = 24 by decide] at hmul
    rw [hP6, hQ6]; exact hmul
  have ht7 : (((840 * off - 3) * P7 + 120 * Q7 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (7 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 7) n) := by
    have hle := (hwC 7 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 7 * off + 4 * i + 7 * 4 ≤ j) =
        range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0) := by
      have h1 : (range (j + 1)).filter (fun i => 7 * off + 4 * i + 7 * 4 ≤ j) =
          (range (j + 1)).filter (fun i => (7 * off + 28) + 4 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_coarse_lo j (7 * off + 28) (by decide)]
      by_cases hge : 7 * off + 28 ≤ j
      · simp only [hge, ↓reduceIte]; apply congrArg Finset.range; omega
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 7)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 7) (s := 4) (c := 120)
      (N := if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0) (by decide) (by decide) (gk 7)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul
    rw [hP7, hQ7]; exact hmul
  have ht8 : (840 * M : ℝ) * ((1 / (8 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 8) n) ≤
      ((105 * ((8 * off + 32) * P8 + Q8) : ℕ) : ℝ) := by
    have hle := (hwC 8 (by omega) (by omega)).2
    have hsf : (range (j + 1)).filter (fun i => 8 * off + 4 * i ≤ j) =
        range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0) := by
      rw [M847f.Stage3.filter_coarse_lo j (8 * off) (by decide)]
      by_cases hge : 8 * off ≤ j
      · simp only [hge, ↓reduceIte]
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 8)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 8) (s := 4) (c := 105)
      (N := if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0) (by decide) (by decide) (gk 8)
    simp only [Nat.cast_ofNat] at heq; rw [heq, show 8 * 4 = 32 by decide] at hmul
    rw [hP8, hQ8]; exact hmul
  have hodd_cast : (oddS : ℝ) =
      (((840 * off - 3) * P1 + 840 * Q1 : ℕ) : ℝ) + (((840 * off - 3) * P3 + 280 * Q3 : ℕ) : ℝ) +
      (((840 * off - 3) * P5 + 168 * Q5 : ℕ) : ℝ) + (((840 * off - 3) * P7 + 120 * Q7 : ℕ) : ℝ) := by
    dsimp only [oddS]; push_cast; ring
  have heven_cast : (evenS : ℝ) =
      ((420 * ((2 * off + 2) * P2 + Q2) : ℕ) : ℝ) + ((210 * ((4 * off + 4) * P4 + Q4) : ℕ) : ℝ) +
      ((140 * ((6 * off + 24) * P6 + Q6) : ℕ) : ℝ) + ((105 * ((8 * off + 32) * P8 + Q8) : ℕ) : ℝ) := by
    dsimp only [evenS]; push_cast; ring
  rw [hodd_cast, heven_cast]
  linarith [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

private theorem ok_up_pt_ineq :
    let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor 360819808
    let mob := cpUp_22b.mob
    let oddS := 840 * ((off + 1) * M847f.Exec1.baseData.P1 + M847f.Exec1.baseData.Q1) +
      280 * ((3 * off + 3) * cpUp_22b.P3 + cpUp_22b.Q3) +
      168 * ((5 * off + 5) * cpUp_22b.P5 + cpUp_22b.Q5) +
      120 * ((7 * off + 28) * cpUp_22b.P7 + cpUp_22b.Q7)
    let evenS := (840 * off - 3) * cpUp_22b.P2 + 420 * cpUp_22b.Q2 +
      (840 * off - 3) * cpUp_22b.P4 + 210 * cpUp_22b.Q4 +
      (840 * off - 3) * cpUp_22b.P6 + 140 * cpUp_22b.Q6 +
      (840 * off - 3) * cpUp_22b.P8 + 105 * cpUp_22b.Q8
    let aUp := (tileAffineBoundsUp 360819808 1 x0.1 x0.2 mob.H_hi mob.M_int mob.L_lo mob.A_int mob.AL_lo
      M847f.Exec1.baseData.wcB (34 * M847f.RoundedLog.log2Lo56)).1
    (oddS : ℤ) - (evenS : ℤ) ≤ aUp := by
  decide +kernel

private theorem ok_lo_pt_ineq :
    let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor 360819808
    let mob := cpLo_22b.mob
    let oddS := (840 * off - 3) * M847f.Exec1.baseData.P1 + 840 * M847f.Exec1.baseData.Q1 +
      (840 * off - 3) * cpLo_22b.P3 + 280 * cpLo_22b.Q3 +
      (840 * off - 3) * cpLo_22b.P5 + 168 * cpLo_22b.Q5 +
      (840 * off - 3) * cpLo_22b.P7 + 120 * cpLo_22b.Q7
    let evenS := 420 * ((2 * off + 2) * cpLo_22b.P2 + cpLo_22b.Q2) +
      210 * ((4 * off + 4) * cpLo_22b.P4 + cpLo_22b.Q4) +
      140 * ((6 * off + 24) * cpLo_22b.P6 + cpLo_22b.Q6) +
      105 * ((8 * off + 32) * cpLo_22b.P8 + cpLo_22b.Q8)
    let aLo := (tileAffineBoundsLo 360819808 1 x0.1 x0.2 mob.H_lo mob.M_int mob.L_hi mob.A_int mob.AL_lo
      M847f.Exec1.baseData.wcB (34 * M847f.RoundedLog.log2Lo56)).1
    aLo ≤ (oddS : ℤ) - (evenS : ℤ) := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem cpUp_22a_to_22b (hcpA : cpUp_22a.Valid) :
    cpUp_22b.Valid ∧ psiGridIneqUp 20151750 := by
  have hpd := cachedPowerData_valid
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hst2, hb2, hbb2, hl2, hst3, hb3, hbb3, hl3, hst4, hb4, hbb4, hl4,
    hst5, hb5, hbb5, hl5, hst6, hb6, hbb6, hl6, hst7, hb7, hbb7, hl7, _⟩ := hpd
  obtain ⟨-, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8, hmob⟩ := hcpA
  have hv2 := stream24_two_vals hst2 (by rw [hb2]; decide) (by rw [hbb2]; decide) (by rw [hb2, hbb2, hl2]; decide) ok_sl_u2.down
  have hv3 := stream24_two_vals hst3 (by rw [hb3]; decide) (by rw [hbb3]; decide) (by rw [hb3, hbb3, hl3]; decide) ok_sl_u3.down
  have hv4 := stream24_two_vals hst4 (by rw [hb4]; decide) (by rw [hbb4]; decide) (by rw [hb4, hbb4, hl4]; decide) ok_sl_u4.down
  have hv5 := stream24_two_vals hst5 (by rw [hb5]; decide) (by rw [hbb5]; decide) (by rw [hb5, hbb5, hl5]; decide) ok_sl_u5.down
  have hv6 := stream24_one_val hst6 (by rw [hb6]; decide) (by rw [hbb6]; decide) (by rw [hb6, hbb6, hl6]; decide) ok_sl_u6.down
  have hv7 := stream24_one_val hst7 (by rw [hb7]; decide) (by rw [hbb7]; decide) (by rw [hb7, hbb7, hl7]; decide) ok_sl_u7.down
  have h2' := pq_step2 hP2 hQ2 hv2.1 hv2.2 (P' := cpUp_22b.P2) (Q' := cpUp_22b.Q2) (by decide) (by decide)
  have h3' := pq_step2 hP3 hQ3 hv3.1 hv3.2 (P' := cpUp_22b.P3) (Q' := cpUp_22b.Q3) (by decide) (by decide)
  have h4' := pq_step2 hP4 hQ4 hv4.1 hv4.2 (P' := cpUp_22b.P4) (Q' := cpUp_22b.Q4) (by decide) (by decide)
  have h5' := pq_step2 hP5 hQ5 hv5.1 hv5.2 (P' := cpUp_22b.P5) (Q' := cpUp_22b.Q5) (by decide) (by decide)
  have h6' := pq_step1_coarse hP6 hQ6 hv6 (P' := cpUp_22b.P6) (Q' := cpUp_22b.Q6) (by decide) (by decide)
  have h7' := pq_step1_coarse hP7 hQ7 hv7 (P' := cpUp_22b.P7) (Q' := cpUp_22b.Q7) (by decide) (by decide)
  have hvalidB : cpUp_22b.Valid := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmob⟩
    · simpa only [show pos2Up cpUp_22b.r = pos2Up cpUp_22a.r + 2 by decide] using h2'.1
    · simpa only [show pos2Up cpUp_22b.r = pos2Up cpUp_22a.r + 2 by decide] using h2'.2
    · simpa only [show pos3Up cpUp_22b.r = pos3Up cpUp_22a.r + 2 by decide] using h3'.1
    · simpa only [show pos3Up cpUp_22b.r = pos3Up cpUp_22a.r + 2 by decide] using h3'.2
    · simpa only [show pos4Up cpUp_22b.r = pos4Up cpUp_22a.r + 2 by decide] using h4'.1
    · simpa only [show pos4Up cpUp_22b.r = pos4Up cpUp_22a.r + 2 by decide] using h4'.2
    · simpa only [show pos5Up cpUp_22b.r = pos5Up cpUp_22a.r + 2 by decide] using h5'.1
    · simpa only [show pos5Up cpUp_22b.r = pos5Up cpUp_22a.r + 2 by decide] using h5'.2
    · simpa only [show pos6Up cpUp_22b.r = pos6Up cpUp_22a.r + 1 by decide] using h6'.1
    · simpa only [show pos6Up cpUp_22b.r = pos6Up cpUp_22a.r + 1 by decide] using h6'.2
    · simpa only [show pos7Up cpUp_22b.r = pos7Up cpUp_22a.r + 1 by decide] using h7'.1
    · simpa only [show pos7Up cpUp_22b.r = pos7Up cpUp_22a.r + 1 by decide] using h7'.2
    · rw [show pos8Up cpUp_22b.r = 0 by decide]; simp [cpUp_22b]
    · rw [show pos8Up cpUp_22b.r = 0 by decide]; simp [cpUp_22b]
  refine ⟨hvalidB, ?_⟩
  unfold psiGridIneqUp
  have hj_eq : jMin + 2 * 20151750 + 2 = 360819808 := by decide
  have hj_prev : jMin + 2 * 20151750 = 360819808 - 2 := by decide
  rw [hj_eq, hj_prev]
  let j0 : ℕ := 360819808
  let x := M847f.MonotonicityBridge.node j0
  let xPrev := M847f.MonotonicityBridge.node (j0 - 2)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  have hx0_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
    (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') (j := j0) (by decide)
  have hprev_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
    (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') (j := j0 - 2) (by decide)
  have hprev_ge_B : B ≤ xPrev := by
    have h1 : B ≤ (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 - 2)).1 := by decide +kernel
    exact le_trans h1 (Nat.le_floor hprev_br.1)
  have hprev_le_x : xPrev ≤ x := M847f.MonotonicityBridge.node_mono (by decide)
  have hnode_ge_B : B ≤ x := le_trans hprev_ge_B hprev_le_x
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide) hnode_ge_B
  have hprev_gt1 : 1 < xPrev := lt_of_lt_of_le (by decide) hprev_ge_B
  have hx_div : x / B ≤ Dmax := by rw [node_360819808_div_B]; decide
  have hx_lt_max : x < (Dmax + 1) * B := by
    have h1 : x / B < Dmax + 1 := by rw [node_360819808_div_B]; decide
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mp h1
  have hx_lt_53 : x < 53 ^ 9 := lt_trans hx_lt_max (by decide)
  have hx_lt_B2 : x < (B + 1) * (B + 1) := lt_trans hx_lt_max (by decide)
  have hbd_c := M847f.Exec1.baseData_valid
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbdP1, hbdQ1, hbdWcB⟩ := hbd_c
  obtain ⟨-, hB_P2, hB_Q2, hB_P3, hB_Q3, hB_P4, hB_Q4, hB_P5, hB_Q5, hB_P6, hB_Q6, hB_P7, hB_Q7, hB_P8, hB_Q8, hB_mob⟩ := hvalidB
  have hshort := short_840M_upper_p (j := j0) (by decide) (by decide) hx_pos
    M847f.Exec1.baseData.P1 M847f.Exec1.baseData.Q1 cpUp_22b.P2 cpUp_22b.Q2 cpUp_22b.P3 cpUp_22b.Q3
    cpUp_22b.P4 cpUp_22b.Q4 cpUp_22b.P5 cpUp_22b.Q5 cpUp_22b.P6 cpUp_22b.Q6
    cpUp_22b.P7 cpUp_22b.Q7 cpUp_22b.P8 cpUp_22b.Q8
    hbdP1 hbdQ1
    (by simpa only [show j0 - 2 * off - 1 = pos2Up cpUp_22b.r by decide] using hB_P2)
    (by simpa only [show j0 - 2 * off - 1 = pos2Up cpUp_22b.r by decide] using hB_Q2)
    (by simpa only [show j0 - 3 * off + 1 = pos3Up cpUp_22b.r by decide] using hB_P3)
    (by simpa only [show j0 - 3 * off + 1 = pos3Up cpUp_22b.r by decide] using hB_Q3)
    (by simpa only [show j0 - 4 * off - 3 = pos4Up cpUp_22b.r by decide] using hB_P4)
    (by simpa only [show j0 - 4 * off - 3 = pos4Up cpUp_22b.r by decide] using hB_Q4)
    (by simpa only [show j0 - 5 * off + 1 = pos5Up cpUp_22b.r by decide] using hB_P5)
    (by simpa only [show j0 - 5 * off + 1 = pos5Up cpUp_22b.r by decide] using hB_Q5)
    (by simpa only [show (j0 - 6 * off - 24) / 4 + 1 = pos6Up cpUp_22b.r by decide] using hB_P6)
    (by simpa only [show (j0 - 6 * off - 24) / 4 + 1 = pos6Up cpUp_22b.r by decide] using hB_Q6)
    (by simpa only [show (if 7 * off ≤ j0 then (j0 - 7 * off) / 4 + 1 else 0) = pos7Up cpUp_22b.r by decide] using hB_P7)
    (by simpa only [show (if 7 * off ≤ j0 then (j0 - 7 * off) / 4 + 1 else 0) = pos7Up cpUp_22b.r by decide] using hB_Q7)
    (by simpa only [show (if 8 * off + 32 ≤ j0 then (j0 - 8 * off - 32) / 4 + 1 else 0) = pos8Up cpUp_22b.r by decide] using hB_P8)
    (by simpa only [show (if 8 * off + 32 ≤ j0 then (j0 - 8 * off - 32) / 4 + 1 else 0) = pos8Up cpUp_22b.r by decide] using hB_Q8)
  dsimp only at hshort
  have hpsi_split := M847f.LogSplit.psi_nat_eq_rough_add_smooth x
  have hsmooth := M847f.LogSplit.smooth_vonMangoldt_le x (by omega)
  obtain ⟨V, hV, hsplit⟩ := M847f.LogSplit.rough_vonMangoldt_split wheel B (by decide)
  have hrough_eq : (∑ n ∈ range (x + 1), M847f.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
      (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
      (∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
        M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n) := by
    have h1 : (∑ n ∈ range (x + 1), M847f.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ range (x + 1), ((M847f.LogSplit.D (M847f.LogSplit.shortFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n +
          M847f.LogSplit.D (M847f.LogSplit.rough wheel ArithmeticFunction.moebius *
            M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) n) :=
      Finset.sum_congr rfl (fun n hn => hsplit n (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_B2))
    rw [h1, Finset.sum_add_distrib]; congr 1
    have h2 : (∑ n ∈ range (x + 1), (M847f.LogSplit.D (M847f.LogSplit.shortFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n) =
        ∑ n ∈ range (x + 1), ∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n :=
      Finset.sum_congr rfl (fun n hn => M847f.LogSplit.short_expansion B (by decide) V hV n
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_53))
    rw [h2, Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  have hlarge := M847f.LargeGrouped.large_bound roughMu
    (fun d hd => roughMu_eq hd)
    M847f.WheelLift.wheel47_error
    (fun c b u0 ρ E L0 hb hu0 hl h => M847f.LogAbel.weighted c hb hu0 hl h)
    hnode_ge_B hx_div
  have hD_eq : x / B = cpUp_22b.mob.D := node_360819808_div_B
  rw [hD_eq] at hlarge
  have hprev_ge : Real.exp (((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ)) - 1 ≤ (xPrev : ℝ) := by
    have h1 : Real.exp ((((j0 - 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) - 1 < (xPrev : ℝ) := Nat.sub_one_lt_floor _
    have heq : (((j0 - 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
        ((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ) := by
      rw [Nat.cast_sub (by decide : 2 ≤ j0)]; push_cast; ring
    rw [heq] at h1; exact h1.le
  have hprev_le : (xPrev : ℝ) ≤ Real.exp (((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (xPrev : ℝ) ≤ (x : ℝ) := by exact_mod_cast hprev_le_x
    have h2 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * 0 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rw [add_div] at h2; exact h1.trans h2
  have hcur_le : (x : ℝ) ≤ Real.exp (((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * 0 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rwa [add_div] at h1
  have hlogB_div : ((34 * M847f.RoundedLog.log2Lo56 : ℕ) : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := by
    rw [div_le_iff₀ (by norm_num [Q56])]; linarith [logB_bounds56_p.1]
  obtain ⟨-, hHlo, hHhi, hM_v, hLlo, _, hA_v, hAL_v⟩ := hB_mob
  have hH_nn : 0 ≤ H_real roughMu cpUp_22b.mob.D := le_trans (by positivity) hHlo
  have haff := tileAffineBoundsUp_spec
    (j0 := j0) (K := 1) (X0_lo := x0.1) (X0_hi := x0.2)
    (H_hi := cpUp_22b.mob.H_hi) (M_int := cpUp_22b.mob.M_int) (L_lo := cpUp_22b.mob.L_lo)
    (A_int := cpUp_22b.mob.A_int) (AL_lo := cpUp_22b.mob.AL_lo)
    (wcB := M847f.Wheel17.wheelCount wheel (B : ℝ)) (logBLo56 := 34 * M847f.RoundedLog.log2Lo56)
    (H_r := H_real roughMu cpUp_22b.mob.D) (M_r := M_real roughMu cpUp_22b.mob.D)
    (L_r := L_real roughMu cpUp_22b.mob.D) (A_r := A_real roughMu cpUp_22b.mob.D)
    (AL_r := AL_real roughMu cpUp_22b.mob.D)
    (by decide) (by decide) (by decide) hx0_br.1 hx0_br.2 hH_nn hHhi hM_v hLlo hA_v hAL_v hlogB_div
    0 (by decide) hcur_le hx_pos hprev_gt1 hprev_ge hprev_le
  simp only [Nat.cast_zero, mul_zero, add_zero] at haff
  have hswar : ((840 * ((off + 1) * M847f.Exec1.baseData.P1 + M847f.Exec1.baseData.Q1) +
      280 * ((3 * off + 3) * cpUp_22b.P3 + cpUp_22b.Q3) +
      168 * ((5 * off + 5) * cpUp_22b.P5 + cpUp_22b.Q5) +
      120 * ((7 * off + 28) * cpUp_22b.P7 + cpUp_22b.Q7) : ℕ) : ℝ) -
      (((840 * off - 3) * cpUp_22b.P2 + 420 * cpUp_22b.Q2 +
      (840 * off - 3) * cpUp_22b.P4 + 210 * cpUp_22b.Q4 +
      (840 * off - 3) * cpUp_22b.P6 + 140 * cpUp_22b.Q6 +
      (840 * off - 3) * cpUp_22b.P8 + 105 * cpUp_22b.Q8 : ℕ) : ℝ) ≤
      ((tileAffineBoundsUp j0 1 x0.1 x0.2 cpUp_22b.mob.H_hi cpUp_22b.mob.M_int cpUp_22b.mob.L_lo
        cpUp_22b.mob.A_int cpUp_22b.mob.AL_lo (M847f.Wheel17.wheelCount wheel (B : ℝ))
        (34 * M847f.RoundedLog.log2Lo56)).1 : ℝ) := by
    rw [← hbdWcB]
    have h := ok_up_pt_ineq
    exact_mod_cast h
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hcomb : (840 * M : ℝ) * Chebyshev.psi (x : ℝ) ≤
      (840 * M : ℝ) * ((xPrev : ℝ) + (xPrev : ℝ) / ((10080 : ℝ) * Real.log (xPrev : ℝ))) := by
    have hlarge' : ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n ≤
        alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu cpUp_22b.mob.D
        + alpha47 * (B : ℝ) * M_real roughMu cpUp_22b.mob.D
        - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu cpUp_22b.mob.D
        + err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu cpUp_22b.mob.D - AL_real roughMu cpUp_22b.mob.D) := by
      have hwc : M847f.LargeGrouped.wheelCount wheel (B : ℝ) = M847f.Wheel17.wheelCount wheel (B : ℝ) := rfl
      rw [hwc] at hlarge
      have hsum_d : (∑ n ∈ range (x + 1), M847f.LargeGrouped.D (M847f.LargeGrouped.rough wheel (ArithmeticFunction.moebius : M847f.LargeGrouped.AF) *
          M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough wheel (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B) n) =
        ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n :=
        Finset.sum_congr rfl (fun n _ => lg_D_large_eq_p wheel B n)
      rwa [hsum_d] at hlarge
    have hpsi_le : Chebyshev.psi (x : ℝ) ≤
        (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
        (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu cpUp_22b.mob.D
          + alpha47 * (B : ℝ) * M_real roughMu cpUp_22b.mob.D
          - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu cpUp_22b.mob.D
          + err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu cpUp_22b.mob.D - AL_real roughMu cpUp_22b.mob.D)) +
        15 * Real.log (x : ℝ) := by
      linarith [hpsi_split, hsmooth, hrough_eq, hlarge']
    have hmul := mul_le_mul_of_nonneg_left hpsi_le hMpos.le
    linarith [hmul, hshort, hswar, haff]
  exact le_of_mul_le_mul_left hcomb hMpos

set_option maxHeartbeats 800000 in
theorem cpLo_22a_to_22b (hcpA : cpLo_22a.Valid) :
    cpLo_22b.Valid ∧ psiGridIneqLo 20151751 := by
  have hpd := cachedPowerData_valid
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hst2, hb2, hbb2, hl2, hst3, hb3, hbb3, hl3, hst4, hb4, hbb4, hl4,
    hst5, hb5, hbb5, hl5, hst6, hb6, hbb6, hl6, hst7, hb7, hbb7, hl7, _⟩ := hpd
  obtain ⟨-, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8, hmob⟩ := hcpA
  have hv2 := stream24_two_vals hst2 (by rw [hb2]; decide) (by rw [hbb2]; decide) (by rw [hb2, hbb2, hl2]; decide) ok_sl_l2.down
  have hv3 := stream24_two_vals hst3 (by rw [hb3]; decide) (by rw [hbb3]; decide) (by rw [hb3, hbb3, hl3]; decide) ok_sl_l3.down
  have hv4 := stream24_two_vals hst4 (by rw [hb4]; decide) (by rw [hbb4]; decide) (by rw [hb4, hbb4, hl4]; decide) ok_sl_l4.down
  have hv5 := stream24_two_vals hst5 (by rw [hb5]; decide) (by rw [hbb5]; decide) (by rw [hb5, hbb5, hl5]; decide) ok_sl_l5.down
  have hv6 := stream24_one_val hst6 (by rw [hb6]; decide) (by rw [hbb6]; decide) (by rw [hb6, hbb6, hl6]; decide) ok_sl_l6.down
  have hv7 := stream24_one_val hst7 (by rw [hb7]; decide) (by rw [hbb7]; decide) (by rw [hb7, hbb7, hl7]; decide) ok_sl_l7.down
  have h2' := pq_step2 hP2 hQ2 hv2.1 hv2.2 (P' := cpLo_22b.P2) (Q' := cpLo_22b.Q2) (by decide) (by decide)
  have h3' := pq_step2 hP3 hQ3 hv3.1 hv3.2 (P' := cpLo_22b.P3) (Q' := cpLo_22b.Q3) (by decide) (by decide)
  have h4' := pq_step2 hP4 hQ4 hv4.1 hv4.2 (P' := cpLo_22b.P4) (Q' := cpLo_22b.Q4) (by decide) (by decide)
  have h5' := pq_step2 hP5 hQ5 hv5.1 hv5.2 (P' := cpLo_22b.P5) (Q' := cpLo_22b.Q5) (by decide) (by decide)
  have h6' := pq_step1_coarse hP6 hQ6 hv6 (P' := cpLo_22b.P6) (Q' := cpLo_22b.Q6) (by decide) (by decide)
  have h7' := pq_step1_coarse hP7 hQ7 hv7 (P' := cpLo_22b.P7) (Q' := cpLo_22b.Q7) (by decide) (by decide)
  have hvalidB : cpLo_22b.Valid := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmob⟩
    · simpa only [show pos2Lo cpLo_22b.r = pos2Lo cpLo_22a.r + 2 by decide] using h2'.1
    · simpa only [show pos2Lo cpLo_22b.r = pos2Lo cpLo_22a.r + 2 by decide] using h2'.2
    · simpa only [show pos3Lo cpLo_22b.r = pos3Lo cpLo_22a.r + 2 by decide] using h3'.1
    · simpa only [show pos3Lo cpLo_22b.r = pos3Lo cpLo_22a.r + 2 by decide] using h3'.2
    · simpa only [show pos4Lo cpLo_22b.r = pos4Lo cpLo_22a.r + 2 by decide] using h4'.1
    · simpa only [show pos4Lo cpLo_22b.r = pos4Lo cpLo_22a.r + 2 by decide] using h4'.2
    · simpa only [show pos5Lo cpLo_22b.r = pos5Lo cpLo_22a.r + 2 by decide] using h5'.1
    · simpa only [show pos5Lo cpLo_22b.r = pos5Lo cpLo_22a.r + 2 by decide] using h5'.2
    · simpa only [show pos6Lo cpLo_22b.r = pos6Lo cpLo_22a.r + 1 by decide] using h6'.1
    · simpa only [show pos6Lo cpLo_22b.r = pos6Lo cpLo_22a.r + 1 by decide] using h6'.2
    · simpa only [show pos7Lo cpLo_22b.r = pos7Lo cpLo_22a.r + 1 by decide] using h7'.1
    · simpa only [show pos7Lo cpLo_22b.r = pos7Lo cpLo_22a.r + 1 by decide] using h7'.2
    · rw [show pos8Lo cpLo_22b.r = 0 by decide]; simp [cpLo_22b]
    · rw [show pos8Lo cpLo_22b.r = 0 by decide]; simp [cpLo_22b]
  refine ⟨hvalidB, ?_⟩
  unfold psiGridIneqLo
  have hj_eq : jMin + 2 * 20151751 = 360819808 := by decide
  rw [hj_eq]
  let j0 : ℕ := 360819808
  let x := M847f.MonotonicityBridge.node j0
  let xNext := M847f.MonotonicityBridge.node (j0 + 2)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  have hx0_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
    (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') (j := j0) (by decide)
  have hnode_ge_B : B ≤ x := by
    have h1 : B ≤ x0.1 := by decide +kernel
    exact le_trans h1 (Nat.le_floor hx0_br.1)
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide) hnode_ge_B
  have hnext_ge : x ≤ xNext := M847f.MonotonicityBridge.node_mono (by decide)
  have hnext_gt1 : 1 < xNext := lt_of_lt_of_le (by decide) (le_trans hnode_ge_B hnext_ge)
  have hx_div : x / B ≤ Dmax := by rw [node_360819808_div_B]; decide
  have hx_lt_max : x < (Dmax + 1) * B := by
    have h1 : x / B < Dmax + 1 := by rw [node_360819808_div_B]; decide
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mp h1
  have hx_lt_53 : x < 53 ^ 9 := lt_trans hx_lt_max (by decide)
  have hx_lt_B2 : x < (B + 1) * (B + 1) := lt_trans hx_lt_max (by decide)
  have hbd_c := M847f.Exec1.baseData_valid
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbdP1, hbdQ1, hbdWcB⟩ := hbd_c
  obtain ⟨-, hB_P2, hB_Q2, hB_P3, hB_Q3, hB_P4, hB_Q4, hB_P5, hB_Q5, hB_P6, hB_Q6, hB_P7, hB_Q7, hB_P8, hB_Q8, hB_mob⟩ := hvalidB
  have hshort := short_840M_lower_p (j := j0) (by decide) (by decide) hx_pos
    M847f.Exec1.baseData.P1 M847f.Exec1.baseData.Q1 cpLo_22b.P2 cpLo_22b.Q2 cpLo_22b.P3 cpLo_22b.Q3
    cpLo_22b.P4 cpLo_22b.Q4 cpLo_22b.P5 cpLo_22b.Q5 cpLo_22b.P6 cpLo_22b.Q6
    cpLo_22b.P7 cpLo_22b.Q7 cpLo_22b.P8 cpLo_22b.Q8
    hbdP1 hbdQ1
    (by simpa only [show j0 - 2 * off + 1 = pos2Lo cpLo_22b.r by decide] using hB_P2)
    (by simpa only [show j0 - 2 * off + 1 = pos2Lo cpLo_22b.r by decide] using hB_Q2)
    (by simpa only [show j0 - 3 * off - 2 = pos3Lo cpLo_22b.r by decide] using hB_P3)
    (by simpa only [show j0 - 3 * off - 2 = pos3Lo cpLo_22b.r by decide] using hB_Q3)
    (by simpa only [show j0 - 4 * off + 1 = pos4Lo cpLo_22b.r by decide] using hB_P4)
    (by simpa only [show j0 - 4 * off + 1 = pos4Lo cpLo_22b.r by decide] using hB_Q4)
    (by simpa only [show j0 - 5 * off - 4 = pos5Lo cpLo_22b.r by decide] using hB_P5)
    (by simpa only [show j0 - 5 * off - 4 = pos5Lo cpLo_22b.r by decide] using hB_Q5)
    (by simpa only [show (j0 - 6 * off) / 4 + 1 = pos6Lo cpLo_22b.r by decide] using hB_P6)
    (by simpa only [show (j0 - 6 * off) / 4 + 1 = pos6Lo cpLo_22b.r by decide] using hB_Q6)
    (by simpa only [show (if 7 * off + 28 ≤ j0 then (j0 - 7 * off - 28) / 4 + 1 else 0) = pos7Lo cpLo_22b.r by decide] using hB_P7)
    (by simpa only [show (if 7 * off + 28 ≤ j0 then (j0 - 7 * off - 28) / 4 + 1 else 0) = pos7Lo cpLo_22b.r by decide] using hB_Q7)
    (by simpa only [show (if 8 * off ≤ j0 then (j0 - 8 * off) / 4 + 1 else 0) = pos8Lo cpLo_22b.r by decide] using hB_P8)
    (by simpa only [show (if 8 * off ≤ j0 then (j0 - 8 * off) / 4 + 1 else 0) = pos8Lo cpLo_22b.r by decide] using hB_Q8)
  dsimp only at hshort
  have hpsi_split := M847f.LogSplit.psi_nat_eq_rough_add_smooth x
  have hsmooth_nn : 0 ≤ ∑ n ∈ (range (x + 1)).filter (fun n => ¬ n.Coprime wheel), (ArithmeticFunction.vonMangoldt n : ℝ) :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  obtain ⟨V, hV, hsplit⟩ := M847f.LogSplit.rough_vonMangoldt_split wheel B (by decide)
  have hrough_eq : (∑ n ∈ range (x + 1), M847f.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
      (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
      (∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
        M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n) := by
    have h1 : (∑ n ∈ range (x + 1), M847f.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ range (x + 1), ((M847f.LogSplit.D (M847f.LogSplit.shortFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n +
          M847f.LogSplit.D (M847f.LogSplit.rough wheel ArithmeticFunction.moebius *
            M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) n) :=
      Finset.sum_congr rfl (fun n hn => hsplit n (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_B2))
    rw [h1, Finset.sum_add_distrib]; congr 1
    have h2 : (∑ n ∈ range (x + 1), (M847f.LogSplit.D (M847f.LogSplit.shortFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n) =
        ∑ n ∈ range (x + 1), ∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n :=
      Finset.sum_congr rfl (fun n hn => M847f.LogSplit.short_expansion B (by decide) V hV n
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_53))
    rw [h2, Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  have hlarge := M847f.LargeGrouped.large_bound_lower roughMu
    (fun d hd => roughMu_eq hd)
    M847f.WheelLift.wheel47_error
    (fun c b u0 ρ E L0 hb hu0 hl h => M847f.LogAbel.weighted c hb hu0 hl h)
    hnode_ge_B hx_div
  have hD_eq : x / B = cpLo_22b.mob.D := node_360819808_div_B
  rw [hD_eq] at hlarge
  have hcur_ge : Real.exp (((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) - 1 ≤ (x : ℝ) := by
    have h1 : Real.exp ((((j0 + 2 * 0 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) - 1 < (x : ℝ) := Nat.sub_one_lt_floor _
    rw [add_div] at h1; exact h1.le
  have hcur_le : (x : ℝ) ≤ Real.exp (((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * 0 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rwa [add_div] at h1
  have hnext_le : (xNext : ℝ) ≤ Real.exp (((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ)) := by
    have h1 : (xNext : ℝ) ≤ Real.exp ((((j0 + 2 * 0 + 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    have heq : (((j0 + 2 * 0 + 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
        ((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ) := by push_cast; ring
    rwa [heq] at h1
  have hlog_cur_ge := (M847f.MonotonicityBridge.node_log_bounds (j := j0 + 2 * 0) (by decide)).1
  have hlogB_div : ((34 * M847f.RoundedLog.log2Lo56 : ℕ) : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := by
    rw [div_le_iff₀ (by norm_num [Q56])]; linarith [logB_bounds56_p.1]
  have hH_ubR : (cpLo_22b.mob.H_lo : ℝ) / (Q56 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by norm_num [Q56])]; norm_num [cpLo_22b, Q56]
  obtain ⟨-, hHlo, _, hM_v, _, hLhi, hA_v, hAL_v⟩ := hB_mob
  have haff := tileAffineBoundsLo_spec
    (j0 := j0) (K := 1) (X0_lo := x0.1) (X0_hi := x0.2)
    (H_lo := cpLo_22b.mob.H_lo) (M_int := cpLo_22b.mob.M_int) (L_hi := cpLo_22b.mob.L_hi)
    (A_int := cpLo_22b.mob.A_int) (AL_lo := cpLo_22b.mob.AL_lo)
    (wcB := M847f.Wheel17.wheelCount wheel (B : ℝ)) (logBLo56 := 34 * M847f.RoundedLog.log2Lo56)
    (H_r := H_real roughMu cpLo_22b.mob.D) (M_r := M_real roughMu cpLo_22b.mob.D)
    (L_r := L_real roughMu cpLo_22b.mob.D) (A_r := A_real roughMu cpLo_22b.mob.D)
    (AL_r := AL_real roughMu cpLo_22b.mob.D)
    (by decide) (by decide) (by decide) (by decide) hx0_br.1 hx0_br.2
    hHlo hH_ubR hM_v hLhi hA_v hAL_v hlogB_div
    0 (by decide) hcur_ge hcur_le hx_pos hlog_cur_ge hnext_gt1 hnext_le
  simp only [Nat.cast_zero, mul_zero, add_zero] at haff
  have hswar : ((tileAffineBoundsLo j0 1 x0.1 x0.2 cpLo_22b.mob.H_lo cpLo_22b.mob.M_int cpLo_22b.mob.L_hi
        cpLo_22b.mob.A_int cpLo_22b.mob.AL_lo (M847f.Wheel17.wheelCount wheel (B : ℝ))
        (34 * M847f.RoundedLog.log2Lo56)).1 : ℝ) ≤
      (((840 * off - 3) * M847f.Exec1.baseData.P1 + 840 * M847f.Exec1.baseData.Q1 +
      (840 * off - 3) * cpLo_22b.P3 + 280 * cpLo_22b.Q3 +
      (840 * off - 3) * cpLo_22b.P5 + 168 * cpLo_22b.Q5 +
      (840 * off - 3) * cpLo_22b.P7 + 120 * cpLo_22b.Q7 : ℕ) : ℝ) -
      ((420 * ((2 * off + 2) * cpLo_22b.P2 + cpLo_22b.Q2) +
      210 * ((4 * off + 4) * cpLo_22b.P4 + cpLo_22b.Q4) +
      140 * ((6 * off + 24) * cpLo_22b.P6 + cpLo_22b.Q6) +
      105 * ((8 * off + 32) * cpLo_22b.P8 + cpLo_22b.Q8) : ℕ) : ℝ) := by
    rw [← hbdWcB]
    have h := ok_lo_pt_ineq
    exact_mod_cast h
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hcomb : (840 * M : ℝ) * ((xNext : ℝ) - (xNext : ℝ) / ((10080 : ℝ) * Real.log (xNext : ℝ))) ≤
      (840 * M : ℝ) * Chebyshev.psi (x : ℝ) := by
    have hlarge' : alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu cpLo_22b.mob.D
        + alpha47 * (B : ℝ) * M_real roughMu cpLo_22b.mob.D
        - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu cpLo_22b.mob.D
        - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu cpLo_22b.mob.D - AL_real roughMu cpLo_22b.mob.D) ≤
        ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n := by
      have hwc : M847f.LargeGrouped.wheelCount wheel (B : ℝ) = M847f.Wheel17.wheelCount wheel (B : ℝ) := rfl
      rw [hwc] at hlarge
      have hsum_d : (∑ n ∈ range (x + 1), M847f.LargeGrouped.D (M847f.LargeGrouped.rough wheel (ArithmeticFunction.moebius : M847f.LargeGrouped.AF) *
          M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough wheel (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B) n) =
        ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n :=
        Finset.sum_congr rfl (fun n _ => lg_D_large_eq_p wheel B n)
      rwa [hsum_d] at hlarge
    have hpsi_ge :
        (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
        (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu cpLo_22b.mob.D
          + alpha47 * (B : ℝ) * M_real roughMu cpLo_22b.mob.D
          - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu cpLo_22b.mob.D
          - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu cpLo_22b.mob.D - AL_real roughMu cpLo_22b.mob.D)) ≤
        Chebyshev.psi (x : ℝ) := by
      linarith [hpsi_split, hsmooth_nn, hrough_eq, hlarge']
    have hmul := mul_le_mul_of_nonneg_left hpsi_ge hMpos.le
    linarith [hmul, hshort, hswar, haff]
  exact le_of_mul_le_mul_left hcomb hMpos

end M847f.Exec3
end
