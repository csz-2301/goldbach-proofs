import Conjectures.Cuts.Task847f14d53a396a2f89b41671.CutBase

-- ==================== m847f_pipeline_stage1.lean ====================

noncomputable section

namespace M847f.Pipeline
open M847f.Const

open Finset

-- Shared locked constants (definitionally equal to every submodule's constants)


abbrev bin (n : ℕ) : ℕ := M847f.MicroBins.bin n
abbrev cbin (n : ℕ) : ℕ := M847f.MicroBins.bin n / 4
abbrev fk (k i : ℕ) : ℕ := M847f.BinTransfer.count B bin k i
abbrev gk (k i : ℕ) : ℕ := M847f.BinTransfer.count B cbin k i

-- ============================================================================
-- PART 1: Shared Bridges
-- ============================================================================

theorem binGood_fine : M847f.BinTransfer.binGood B bin M off 1 (1 / 280 : ℝ) := by
  intro a
  have h53 : 53 ≤ M847f.BinTransfer.value a :=
    M847f.Stage1.coprime_wheel_ge53 a.2.1 a.2.2
  have hle : M847f.BinTransfer.value a ≤ B := Nat.lt_succ_iff.mp a.1.2
  have hb := M847f.MicroBins.log_bounds_bin h53 hle
  simpa only [Nat.one_mul, bin] using hb

theorem binGood_coarse : M847f.BinTransfer.binGood B cbin M off 4 (1 / 280 : ℝ) := by
  intro a
  have hf := binGood_fine a
  simp only [Nat.one_mul] at hf
  exact M847f.Stage1.coarse_log_bounds hf

private theorem count_one_eq_Icc (B0 : ℕ) (bFn : ℕ → ℕ) (i : ℕ) :
    M847f.BinTransfer.count B0 bFn 1 i =
      ((Icc 53 B0).filter (fun n => n.Coprime wheel ∧ bFn n = i)).card := by
  rw [M847f.BinTransfer.count_tuples, ← Finset.card_filter]
  refine Finset.card_bij (fun t _ => M847f.BinTransfer.value (t 0)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M847f.BinTransfer.index,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at ht
    have h53 : 53 ≤ M847f.BinTransfer.value (t 0) :=
      M847f.Stage1.coprime_wheel_ge53 (t 0).2.1 (t 0).2.2
    have hle : M847f.BinTransfer.value (t 0) ≤ B0 := Nat.lt_succ_iff.mp (t 0).1.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h53, hle⟩, (t 0).2.2, ht⟩
  · intro t1 _ t2 _ h
    funext idx
    have hidx : idx = 0 := Subsingleton.elim idx 0
    subst hidx
    exact Subtype.ext (Fin.ext h)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h53, hleB⟩, hcop, hbin⟩ := hn
    let a : M847f.BinTransfer.Atom B0 := ⟨⟨n, Nat.lt_succ_of_le hleB⟩, by dsimp; omega, hcop⟩
    refine ⟨fun _ => a, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M847f.BinTransfer.index,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact hbin

theorem fk_one_eq_Ico {i : ℕ} (hi : i < lenB) :
    fk 1 i =
      ((Ico (M847f.MicroBins.prevEdge i + 1)
          (M847f.MicroBins.prevEdge i + 1 + (M847f.MicroBins.edgeClamped i - M847f.MicroBins.prevEdge i))).filter
        (fun n => n.Coprime wheel)).card := by
  rw [fk, count_one_eq_Icc B, ← M847f.SievePipeline.card_Ioc_eq_Ico_succ]
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h53, hnB⟩, hc, hbin⟩
    have hiff := (M847f.MicroBins.bin_eq_iff h53 hnB hi).mp hbin
    exact ⟨⟨hiff.1, hiff.2⟩, hc⟩
  · rintro ⟨⟨hlo, hhi⟩, hc⟩
    have h52 : 52 ≤ M847f.MicroBins.prevEdge i := by
      unfold M847f.MicroBins.prevEdge
      by_cases hi0 : i = 0
      · rw [ite_eq_left hi0]
      · rw [ite_eq_right hi0]
        have h0 := M847f.MicroBins.prevEdge_le_edgeClamped (i := 0) (by decide)
        have hm := M847f.MicroBins.edgeClamped_mono (i := 0) (j := i - 1) (by omega) (by omega)
        unfold M847f.MicroBins.prevEdge at h0
        rw [ite_eq_left rfl] at h0
        omega
    have hleB : M847f.MicroBins.edgeClamped i ≤ B := Nat.min_le_right _ _
    have h53 : 53 ≤ n := by omega
    have hnB : n ≤ B := by omega
    exact ⟨⟨h53, hnB⟩, hc, (M847f.MicroBins.bin_eq_iff h53 hnB hi).mpr ⟨hlo, hhi⟩⟩

theorem fk_one_zero_ge {i : ℕ} (hi : lenB ≤ i) : fk 1 i = 0 := by
  rw [fk, count_one_eq_Icc B, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  simp only [Finset.mem_Icc] at hn
  intro h
  have hlt := (M847f.MicroBins.bin_spec hn.1 hn.2).1
  dsimp only [bin] at h
  omega

theorem gk_one_eq_sum4 (q : ℕ) :
    gk 1 q = fk 1 (4 * q) + fk 1 (4 * q + 1) + fk 1 (4 * q + 2) + fk 1 (4 * q + 3) := by
  rw [gk, fk, fk, fk, fk,
    count_one_eq_Icc B, count_one_eq_Icc B, count_one_eq_Icc B, count_one_eq_Icc B, count_one_eq_Icc B]
  let S := (Icc 53 B).filter (fun n => n.Coprime wheel)
  have hfilt (P : ℕ → Prop) [DecidablePred P] :
      (Icc 53 B).filter (fun n => n.Coprime wheel ∧ P n) = S.filter P := by
    ext n; simp only [S, Finset.mem_filter]; tauto
  rw [hfilt, hfilt, hfilt, hfilt, hfilt]
  have hpart : S.filter (fun n => cbin n = q) =
      (S.filter (fun n => bin n = 4 * q) ∪ S.filter (fun n => bin n = 4 * q + 1)) ∪
      (S.filter (fun n => bin n = 4 * q + 2) ∪ S.filter (fun n => bin n = 4 * q + 3)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, cbin, bin]
    constructor
    · rintro ⟨hS, hq⟩
      have hm : M847f.MicroBins.bin n % 4 = 0 ∨ M847f.MicroBins.bin n % 4 = 1 ∨
          M847f.MicroBins.bin n % 4 = 2 ∨ M847f.MicroBins.bin n % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · exact Or.inl (Or.inl ⟨hS, by omega⟩)
      · exact Or.inl (Or.inr ⟨hS, by omega⟩)
      · exact Or.inr (Or.inl ⟨hS, by omega⟩)
      · exact Or.inr (Or.inr ⟨hS, by omega⟩)
    · rintro ((⟨hS, h⟩ | ⟨hS, h⟩) | (⟨hS, h⟩ | ⟨hS, h⟩)) <;> exact ⟨hS, by omega⟩
  have hdisj (a b : ℕ) (hab : a ≠ b) :
      Disjoint (S.filter (fun n => bin n = a)) (S.filter (fun n => bin n = b)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (hdisj _ _ (by omega)),
    Finset.card_union_of_disjoint (hdisj _ _ (by omega))]
  · omega
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hdisj _ _ (by omega), hdisj _ _ (by omega)⟩, ⟨hdisj _ _ (by omega), hdisj _ _ (by omega)⟩⟩

theorem fk_add (a b i : ℕ) : fk (a + b) i = conv (fk a) (fk b) i :=
  M847f.Stage2.poly_pow_coeff_add (M847f.BinTransfer.binPoly B bin) a b i

theorem gk_add (a b i : ℕ) : gk (a + b) i = conv (gk a) (gk b) i :=
  M847f.Stage2.poly_pow_coeff_add (M847f.BinTransfer.binPoly B cbin) a b i

theorem wheelCount_B_val :
    M847f.Wheel17.wheelCount wheel (B : ℝ) = 1 + ∑ i ∈ range lenB, fk 1 i := by
  unfold M847f.Wheel17.wheelCount
  rw [Nat.floor_natCast]
  have heq := M847f.Stage1.wheelCount_B_eq B lenB (by decide) bin
    (fun n h53 hB => (M847f.MicroBins.bin_spec h53 hB).1)
  rw [heq]
  apply congrArg (1 + ·)
  apply Finset.sum_congr rfl
  intro i _
  exact (count_one_eq_Icc B bin i).symm

theorem exactPQ_any {b n : ℕ} (hb : 2 ≤ b) (f : ℕ → ℕ)
    (hP : (∑ i ∈ range n, f i) < b - 1) (hQ : (∑ i ∈ range n, i * f i) < b - 1) :
    let B0 := b - 1
    let r := word b n f % (B0 * B0)
    r % B0 = ∑ i ∈ range n, f i ∧ r / B0 = ∑ i ∈ range n, i * f i := by
  intro B0 r
  have hB : 0 < B0 := by dsimp [B0]; omega
  have hlt : (∑ i ∈ range n, f i) + B0 * (∑ i ∈ range n, i * f i) < B0 * B0 := by
    have hQ1 : ∑ i ∈ range n, i * f i + 1 ≤ B0 := by omega
    nlinarith
  have hmod := M847f.Profile24.word_mod_sq b n (by omega) f
  rw [Nat.ModEq, sq] at hmod
  change r = ((∑ i ∈ range n, f i) + B0 * (∑ i ∈ range n, i * f i)) % (B0 * B0) at hmod
  rw [Nat.mod_eq_of_lt hlt] at hmod
  rw [hmod]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP]
  · rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hP, Nat.zero_add]

theorem exactPQ48_leaf {m : ℕ} (hm : m ≤ 4096) (g : ℕ → ℕ) (hg : ∀ i < m, g i < 2 ^ 24) :
    let B48 := 2 ^ 48 - 1
    let r := word (2 ^ 48) m g % (B48 * B48)
    r % B48 = ∑ i ∈ range m, g i ∧ r / B48 = ∑ i ∈ range m, i * g i :=
  M847f.Profile24.exactPQ48 hm g hg

theorem sum48_mod_b48 (g : ℕ → ℕ) (hg : ∀ j < 65536, g j < 2 ^ 24) :
    word (2 ^ 48) 65536 g % (2 ^ 48 - 1) = ∑ j ∈ range 65536, g j :=
  M847f.PQProfile.sum_from_mod48 le_rfl g hg

def spreadMasks (Win Wout D : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => M847f.Spread96.spreadMask Win Wout D k :: spreadMasks Win Wout D k

theorem spreadLoop_spec {Win Wout D : ℕ} (hWin : 0 < Win) (hW : Win ≤ Wout)
    (f : ℕ → ℕ) (hf : ∀ i < 2 ^ D, f i < 2 ^ Win) :
    M847f.Spread96.spreadLoop Win Wout (D - 1) (spreadMasks Win Wout D D) (word (2 ^ Win) (2 ^ D) f) =
      word (2 ^ Wout) (2 ^ D) f := by
  have hgen : ∀ rem, rem ≤ D →
      M847f.Spread96.spreadLoop Win Wout (rem - 1) (spreadMasks Win Wout D rem)
        (word (2 ^ (Wout * 2 ^ rem)) (2 ^ (D - rem))
          (fun j => word (2 ^ Win) (2 ^ rem) (fun u => f (2 ^ rem * j + u)))) =
      word (2 ^ Wout) (2 ^ D) f := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [spreadMasks, M847f.Spread96.spreadLoop, pow_zero, Nat.mul_one, Nat.sub_zero, Nat.one_mul]
      apply M847f.Stage1.word_congr; intro j _; simp [word, M847f.Const.word]
    | succ k ih =>
      intro hk
      simp only [spreadMasks, M847f.Spread96.spreadLoop, Nat.add_sub_cancel]
      have hstep := M847f.Spread96.spreadStep_spec hWin hW (show k < D by omega) f hf
      dsimp only at hstep
      change M847f.Spread96.spreadLoop Win Wout (k - 1) (spreadMasks Win Wout D k) _ = _
      rw [hstep]
      exact ih (by omega)
  have h0 := hgen D le_rfl
  simp only [Nat.sub_self, pow_zero] at h0
  convert h0 using 2
  simp [word, M847f.Const.word]

-- ============================================================================
-- PART 2: Stage 1 — Row-Wise 96-bit SWAR Base Sieve
-- ============================================================================



def mkSieveCtx : M847f.SievePipeline.SieveCtx :=
  let cap96 := (1 : ℕ) <<< (96 * R)
  let ones96 := (cap96 - 1) / (((1 : ℕ) <<< 96) - 1)
  let guard96 := ones96 * ((1 : ℕ) <<< 95)
  let full96 := cap96 - 1
  let mask35 := ones96 * (((1 : ℕ) <<< 35) - 1)
  let mask56 := ones96 * (((1 : ℕ) <<< 56) - 1)
  let add63 := ones96 * 63
  let val48 := ones96 * 48
  let valB := ones96 * B
  let rowPoly96 := M847f.BaseSieve.buildWord 96 15 0 (fun t => M847f.MicroAnchor.poly3 (t + 1))
  let mMod4 := ((((1 : ℕ) <<< (384 * 8192)) - 1) / (((1 : ℕ) <<< 384) - 1)) * (((1 : ℕ) <<< 24) - 1)
  { rowPoly96 := rowPoly96
    cap96 := cap96
    ones96 := ones96
    guard96 := guard96
    full96 := full96
    mask35 := mask35
    mask56 := mask56
    add63 := add63
    val48 := val48
    valB := valB
    p2 := ones96 * M847f.BaseSieve.patMul 2
    p3 := ones96 * M847f.BaseSieve.patMul 3
    p5 := ones96 * M847f.BaseSieve.patMul 5
    p7 := ones96 * M847f.BaseSieve.patMul 7
    p11 := ones96 * M847f.BaseSieve.patMul 11
    p13 := ones96 * M847f.BaseSieve.patMul 13
    p17 := ones96 * M847f.BaseSieve.patMul 17
    p19 := ones96 * M847f.BaseSieve.patMul 19
    p23 := ones96 * M847f.BaseSieve.patMul 23
    p29 := ones96 * M847f.BaseSieve.patMul 29
    p31 := ones96 * M847f.BaseSieve.patMul 31
    p37 := ones96 * M847f.BaseSieve.patMul 37
    p41 := ones96 * M847f.BaseSieve.patMul 41
    p43 := ones96 * M847f.BaseSieve.patMul 43
    p47 := ones96 * M847f.BaseSieve.patMul 47
    m1 := ones96 * 0x55555555555555
    m2 := ones96 * 0x33333333333333
    m4 := ones96 * 0x0f0f0f0f0f0f0f
    m8 := ones96 * 0x7f
    cm96 := M847f.Stage1.compactMasks M847f.BaseSieve.compactMask 24 96 15 15
    cm384 := M847f.Stage1.compactMasks M847f.BaseSieve.compactMask 1 384 13 13
    mMod4 := mMod4 }

theorem ones_eq_word (w n : ℕ) (hw : 0 < w) :
    (((1 : ℕ) <<< (w * n)) - 1) / (((1 : ℕ) <<< w) - 1) = word (2 ^ w) n (fun _ => 1) := by
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul]
  exact M847f.PackedRank.ones n (2 ^ w) (Nat.one_lt_two_pow (by omega))

theorem ones_mul_eq_word (w n c : ℕ) (hw : 0 < w) :
    ((((1 : ℕ) <<< (w * n)) - 1) / (((1 : ℕ) <<< w) - 1)) * c = word (2 ^ w) n (fun _ => c) := by
  rw [ones_eq_word w n hw]
  rw [M847f.BaseSieve.word_mul_right]
  apply M847f.BaseSieve.word_congr; intro _ _; simp

def SieveCtxValid (ctx : M847f.SievePipeline.SieveCtx) : Prop :=
  ctx.rowPoly96 = word (2 ^ 96) R (fun t => M847f.MicroAnchor.poly3 (t + 1)) ∧
  ctx.cap96 = (1 : ℕ) <<< (96 * R) ∧
  ctx.ones96 = word (2 ^ 96) R (fun _ => 1) ∧
  ctx.guard96 = word (2 ^ 96) R (fun _ => 2 ^ 95) ∧
  ctx.mask35 = word (2 ^ 96) R (fun _ => 2 ^ 35 - 1) ∧
  ctx.mask56 = word (2 ^ 96) R (fun _ => 0xffffffffffffff) ∧
  ctx.add63 = word (2 ^ 96) R (fun _ => 63) ∧
  ctx.val48 = word (2 ^ 96) R (fun _ => 48) ∧
  ctx.valB = word (2 ^ 96) R (fun _ => B) ∧
  ctx.p2 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 2) ∧
  ctx.p3 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 3) ∧
  ctx.p5 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 5) ∧
  ctx.p7 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 7) ∧
  ctx.p11 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 11) ∧
  ctx.p13 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 13) ∧
  ctx.p17 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 17) ∧
  ctx.p19 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 19) ∧
  ctx.p23 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 23) ∧
  ctx.p29 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 29) ∧
  ctx.p31 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 31) ∧
  ctx.p37 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 37) ∧
  ctx.p41 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 41) ∧
  ctx.p43 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 43) ∧
  ctx.p47 = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul 47) ∧
  ctx.m1 = word (2 ^ 96) R (fun _ => 0x55555555555555) ∧
  ctx.m2 = word (2 ^ 96) R (fun _ => 0x33333333333333) ∧
  ctx.m4 = word (2 ^ 96) R (fun _ => 0x0f0f0f0f0f0f0f) ∧
  ctx.m8 = word (2 ^ 96) R (fun _ => 0x7f) ∧
  ctx.cm96 = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask 24 96 15 15 ∧
  ctx.cm384 = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask 1 384 13 13 ∧
  ctx.mMod4 = word (2 ^ 384) 8192 (fun _ => 2 ^ 24 - 1)

theorem mkSieveCtx_valid : SieveCtxValid mkSieveCtx := by
  refine ⟨?_, rfl, ones_eq_word 96 R (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide), ones_mul_eq_word 96 R _ (by decide),
    ones_mul_eq_word 96 R _ (by decide),
    rfl, rfl, ones_mul_eq_word 384 8192 _ (by decide)⟩
  have h := M847f.BaseSieve.buildWord_eq 96 15 0 (fun t => M847f.MicroAnchor.poly3 (t + 1))
  rw [show (2 : ℕ) ^ 15 = R by decide] at h
  exact h.trans (M847f.BaseSieve.word_congr (fun i _ => by rw [Nat.zero_add]))

def live1Row96 (ctx : M847f.SievePipeline.SieveCtx) (lo w : ℕ) : ℕ :=
  let c := M847f.BaseSieve.cop96 ctx.ones96 ctx.mask35 ctx.add63 lo
  w &&& c 2 549755813888 &&& c 3 366503875926 &&& c 5 219902325556 &&& c 7 157073089683
    &&& c 11 99955602526 &&& c 13 84577817522 &&& c 17 64677154576 &&& c 19 57869033041
    &&& c 23 47804853382 &&& c 29 37914194062 &&& c 31 35468117026 &&& c 37 29716530481
    &&& c 41 26817356776 &&& c 43 25570037856 &&& c 47 23393864421

theorem live1Row96_spec (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    (lo w : ℕ → ℕ)
    (hlo : ∀ t < R, lo t < 18000000000) (hw : ∀ t < R, w t ≤ 1) :
    live1Row96 ctx (word (2 ^ 96) R lo) (word (2 ^ 96) R w) =
      word (2 ^ 96) R (fun t => ((Ico (lo t) (lo t + w t)).filter (fun n => n.Coprime wheel)).card) := by
  unfold live1Row96
  dsimp only
  have hones := hctx.2.2.1
  have hm35 := hctx.2.2.2.2.1
  have hadd63 := hctx.2.2.2.2.2.2.1
  have hc (p m : ℕ) (hp : 0 < p) (hp47 : p ≤ 47) (h1 : 2 ^ 40 ≤ p * m) (h2 : p * m < 2 ^ 40 + p) :
      M847f.BaseSieve.cop96 ctx.ones96 ctx.mask35 ctx.add63 (word (2 ^ 96) R lo) p m =
      word (2 ^ 96) R (fun t => if lo t % p ≠ 0 then 1 else 0) := by
    rw [hones, hm35, hadd63]
    exact M847f.BaseSieve.cop96_spec hp hp47 h1 h2 lo hlo
  rw [hc 2 549755813888 (by decide) (by decide) (by decide) (by decide),
      hc 3 366503875926 (by decide) (by decide) (by decide) (by decide),
      hc 5 219902325556 (by decide) (by decide) (by decide) (by decide),
      hc 7 157073089683 (by decide) (by decide) (by decide) (by decide),
      hc 11 99955602526 (by decide) (by decide) (by decide) (by decide),
      hc 13 84577817522 (by decide) (by decide) (by decide) (by decide),
      hc 17 64677154576 (by decide) (by decide) (by decide) (by decide),
      hc 19 57869033041 (by decide) (by decide) (by decide) (by decide),
      hc 23 47804853382 (by decide) (by decide) (by decide) (by decide),
      hc 29 37914194062 (by decide) (by decide) (by decide) (by decide),
      hc 31 35468117026 (by decide) (by decide) (by decide) (by decide),
      hc 37 29716530481 (by decide) (by decide) (by decide) (by decide),
      hc 41 26817356776 (by decide) (by decide) (by decide) (by decide),
      hc 43 25570037856 (by decide) (by decide) (by decide) (by decide),
      hc 47 23393864421 (by decide) (by decide) (by decide) (by decide)]
  have hstep (f : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (hf : ∀ t < R, f t < 2 ^ 96) :
      word (2 ^ 96) R f &&& word (2 ^ 96) R (fun t => if P t then 1 else 0) =
      word (2 ^ 96) R (fun t => f t &&& (if P t then 1 else 0)) :=
    M847f.BaseSieve.word_and (w := 96) (by decide) f _ hf (fun _ _ => by split_ifs <;> decide)
  have hw96 : ∀ t < R, w t < 2 ^ 96 := fun t ht => by have := hw t ht; omega
  have hand_lt : ∀ {f : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P],
      (∀ t < R, f t < 2 ^ 96) → ∀ t < R, (f t &&& (if P t then 1 else 0)) < 2 ^ 96 :=
    fun hf t ht => lt_of_le_of_lt Nat.and_le_left (hf t ht)
  rw [hstep _ _ hw96,
      hstep _ _ (hand_lt hw96),
      hstep _ _ (hand_lt (hand_lt hw96)),
      hstep _ _ (hand_lt (hand_lt (hand_lt hw96))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt hw96)))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96))))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96)))))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96))))))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96)))))))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96))))))))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96)))))))))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96))))))))))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96)))))))))))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96))))))))))))),
      hstep _ _ (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt (hand_lt hw96))))))))))))))]
  apply M847f.BaseSieve.word_congr
  intro t ht
  have hwt := hw t ht
  have hcop := M847f.SievePipeline.exclude_wheel (lo t)
  have hbit_and : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then (1 : ℕ) else 0) &&& (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
    intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  have h1bit : ∀ (P : Prop) [Decidable P], (1 : ℕ) &&& (if P then 1 else 0) = if P then 1 else 0 := by
    intro P _; by_cases hP : P <;> simp [hP]
  by_cases h0 : w t = 0
  · simp [h0]
  · have h1w : w t = 1 := by omega
    rw [h1w]
    have hIco : Finset.Ico (lo t) (lo t + 1) = {lo t} := by ext x; simp
    rw [hIco, h1bit]
    simp only [hbit_and, and_assoc]
    by_cases hc : (lo t).Coprime wheel
    · have h15 := hcop.mp hc
      rw [ite_eq_left h15, Finset.filter_singleton, ite_eq_left hc, Finset.card_singleton]
    · have h15 : ¬ (lo t % 2 ≠ 0 ∧ lo t % 3 ≠ 0 ∧ lo t % 5 ≠ 0 ∧ lo t % 7 ≠ 0 ∧
          lo t % 11 ≠ 0 ∧ lo t % 13 ≠ 0 ∧ lo t % 17 ≠ 0 ∧ lo t % 19 ≠ 0 ∧
          lo t % 23 ≠ 0 ∧ lo t % 29 ≠ 0 ∧ lo t % 31 ≠ 0 ∧ lo t % 37 ≠ 0 ∧
          lo t % 41 ≠ 0 ∧ lo t % 43 ≠ 0 ∧ lo t % 47 ≠ 0) := fun h => hc (hcop.mpr h)
      rw [ite_eq_right h15, Finset.filter_singleton, ite_eq_right hc, Finset.card_empty]

def live48Slice96 (ctx : M847f.SievePipeline.SieveCtx) (lo w : ℕ) : ℕ :=
  let r := M847f.BaseSieve.rem96 ctx.mask35 lo
  let sh := M847f.BaseSieve.shiftByRem ctx.ones96
  let bad :=
    sh 1 (r 2 549755813888) ctx.p2 |||
    sh 2 (r 3 366503875926) ctx.p3 |||
    sh 3 (r 5 219902325556) ctx.p5 |||
    sh 3 (r 7 157073089683) ctx.p7 |||
    sh 4 (r 11 99955602526) ctx.p11 |||
    sh 4 (r 13 84577817522) ctx.p13 |||
    sh 5 (r 17 64677154576) ctx.p17 |||
    sh 5 (r 19 57869033041) ctx.p19 |||
    sh 5 (r 23 47804853382) ctx.p23 |||
    sh 5 (r 29 37914194062) ctx.p29 |||
    sh 5 (r 31 35468117026) ctx.p31 |||
    sh 6 (r 37 29716530481) ctx.p37 |||
    sh 6 (r 41 26817356776) ctx.p41 |||
    sh 6 (r 43 25570037856) ctx.p43 |||
    sh 6 (r 47 23393864421) ctx.p47
  let wm := M847f.BaseSieve.widthMask56 ctx.ones96 w
  let live := wm ^^^ (bad &&& wm)
  M847f.BaseSieve.pop56 ctx.m1 ctx.m2 ctx.m4 ctx.m8 ctx.mask56 live

set_option maxHeartbeats 800000 in
theorem live48Slice96_spec (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    (lo w : ℕ → ℕ)
    (hlo : ∀ t < R, lo t < 18000000000) (hw : ∀ t < R, w t ≤ 48) :
    live48Slice96 ctx (word (2 ^ 96) R lo) (word (2 ^ 96) R w) =
      word (2 ^ 96) R (fun t => ((Ico (lo t) (lo t + w t)).filter (fun n => n.Coprime wheel)).card) := by
  obtain ⟨_, _, hones, _, hm35, hmask56, _, _, _, hp2, hp3, hp5, hp7, hp11, hp13, hp17, hp19, hp23, hp29, hp31, hp37, hp41, hp43, hp47, hm1, hm2, hm4, hm8, _, _, _⟩ := hctx
  unfold live48Slice96
  dsimp only
  have hbit (p bits m pat : ℕ) (hpat : pat = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul p))
      (hp : 0 < p) (hp47 : p ≤ 47) (hb6 : bits ≤ 6) (hpb : p ≤ 2 ^ bits)
      (h1 : 2 ^ 40 ≤ p * m) (h2 : p * m < 2 ^ 40 + p) :
      ∀ i < R, ∀ j < 48,
        (M847f.BaseSieve.shiftByRem ctx.ones96 bits
          (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) p m) pat).testBit (96 * i + j) =
        decide ((lo i + j) % p = 0) := by
    rw [hones, hm35, hpat, M847f.BaseSieve.rem96_spec hp hp47 h1 h2 lo hlo]
    exact M847f.BaseSieve.shiftByRem_pat hp hp47 hb6 hpb lo
  set bad :=
    M847f.BaseSieve.shiftByRem ctx.ones96 1 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 2 549755813888) ctx.p2 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 2 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 3 366503875926) ctx.p3 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 3 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 5 219902325556) ctx.p5 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 3 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 7 157073089683) ctx.p7 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 4 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 11 99955602526) ctx.p11 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 4 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 13 84577817522) ctx.p13 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 17 64677154576) ctx.p17 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 19 57869033041) ctx.p19 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 23 47804853382) ctx.p23 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 29 37914194062) ctx.p29 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 31 35468117026) ctx.p31 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 6 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 37 29716530481) ctx.p37 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 6 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 41 26817356776) ctx.p41 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 6 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 43 25570037856) ctx.p43 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 6 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 47 23393864421) ctx.p47
  have hbad_bit : ∀ i < R, ∀ j < 48, bad.testBit (96 * i + j) = !decide ((lo i + j).Coprime wheel) := by
    intro i hi j hj
    dsimp only [bad]
    simp only [Nat.testBit_or,
      hbit 2 1 549755813888 ctx.p2 hp2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 3 2 366503875926 ctx.p3 hp3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 5 3 219902325556 ctx.p5 hp5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 7 3 157073089683 ctx.p7 hp7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 11 4 99955602526 ctx.p11 hp11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 13 4 84577817522 ctx.p13 hp13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 17 5 64677154576 ctx.p17 hp17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 19 5 57869033041 ctx.p19 hp19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 23 5 47804853382 ctx.p23 hp23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 29 5 37914194062 ctx.p29 hp29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 31 5 35468117026 ctx.p31 hp31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 37 6 29716530481 ctx.p37 hp37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 41 6 26817356776 ctx.p41 hp41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 43 6 25570037856 ctx.p43 hp43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 47 6 23393864421 ctx.p47 hp47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj]
    have hdeM : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (!decide (P ∧ Q)) = ((!decide P) || (!decide Q)) := by
      intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    have hnot : ∀ (P : Prop) [Decidable P], (!decide (¬ P)) = decide P := by
      intro P _; by_cases hP : P <;> simp [hP]
    have hdec : decide ((lo i + j).Coprime wheel) =
        decide ((lo i + j) % 2 ≠ 0 ∧ (lo i + j) % 3 ≠ 0 ∧ (lo i + j) % 5 ≠ 0 ∧ (lo i + j) % 7 ≠ 0 ∧
          (lo i + j) % 11 ≠ 0 ∧ (lo i + j) % 13 ≠ 0 ∧ (lo i + j) % 17 ≠ 0 ∧ (lo i + j) % 19 ≠ 0 ∧
          (lo i + j) % 23 ≠ 0 ∧ (lo i + j) % 29 ≠ 0 ∧ (lo i + j) % 31 ≠ 0 ∧ (lo i + j) % 37 ≠ 0 ∧
          (lo i + j) % 41 ≠ 0 ∧ (lo i + j) % 43 ≠ 0 ∧ (lo i + j) % 47 ≠ 0) :=
      decide_eq_decide.mpr (M847f.SievePipeline.exclude_wheel _)
    rw [hdec]
    simp only [hdeM, hnot, Bool.or_assoc]
  have hw56 : ∀ t < R, w t ≤ 56 := fun t ht => le_trans (hw t ht) (by decide)
  have hwm : M847f.BaseSieve.widthMask56 ctx.ones96 (word (2 ^ 96) R w) =
      word (2 ^ 96) R (fun t => 2 ^ w t - 1) := by
    rw [hones]; exact M847f.BaseSieve.widthMask56_spec w hw56
  have hwm_lt : ∀ t < R, 2 ^ w t - 1 < 2 ^ 96 := fun t ht => by
    have h1 : 2 ^ w t ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide : 0 < 2) (hw t ht)
    have h2 : 2 ^ 48 < 2 ^ 96 := by decide
    omega
  let liveFn : ℕ → ℕ := fun t =>
    word (2 ^ 1) 48 (fun j => if j < w t ∧ (lo t + j).Coprime wheel then 1 else 0)
  have hlive_lt48 : ∀ t < R, liveFn t < 2 ^ 48 := fun t _ => by
    have h := M847f.BaseSieve.word_bound (2 ^ 1) 48
      (fun j => if j < w t ∧ (lo t + j).Coprime wheel then 1 else 0)
      (fun j _ => by split_ifs <;> decide)
    rw [← pow_mul, Nat.one_mul] at h
    exact h
  have hlive_lt56 : ∀ t < R, liveFn t < 2 ^ 56 := fun t ht => lt_trans (hlive_lt48 t ht) (by decide)
  have hlive_bit : ∀ t < R, ∀ j, (liveFn t).testBit j =
      (decide (j < 48) && decide (j < w t) && decide ((lo t + j).Coprime wheel)) := by
    intro t _ j
    by_cases hj48 : j < 48
    · have htb := M847f.BaseSieve.word_testBit (w := 1) (n := 48) (i := j) (j := 0)
        (fun k => if k < w t ∧ (lo t + k).Coprime wheel then 1 else 0)
        (fun k _ => by split_ifs <;> decide) hj48 (by decide)
      simp only [Nat.one_mul, Nat.add_zero] at htb
      rw [htb]
      by_cases h2 : j < w t <;> by_cases h3 : (lo t + j).Coprime wheel
      · rw [ite_eq_left ⟨h2, h3⟩, decide_eq_true hj48, decide_eq_true h2, decide_eq_true h3]; decide
      · rw [ite_eq_right (fun h => h3 h.2), decide_eq_true hj48, decide_eq_true h2, decide_eq_false h3]; decide
      · rw [ite_eq_right (fun h => h2 h.1), decide_eq_true hj48, decide_eq_false h2]; simp
      · rw [ite_eq_right (fun h => h2 h.1), decide_eq_true hj48, decide_eq_false h2]; simp
    · have hhb := M847f.BaseSieve.high_bit (w := 1) (n := 48) (t := j)
        (fun k => if k < w t ∧ (lo t + k).Coprime wheel then 1 else 0)
        (fun k _ => by split_ifs <;> decide) (by omega)
      rw [hhb]; simp [hj48]
  have hlive_eq : M847f.BaseSieve.widthMask56 ctx.ones96 (word (2 ^ 96) R w) ^^^
      (bad &&& M847f.BaseSieve.widthMask56 ctx.ones96 (word (2 ^ 96) R w)) =
      word (2 ^ 96) R liveFn := by
    rw [hwm]
    apply M847f.BaseSieve.word_eq_of_testBit (by decide) liveFn (fun t ht => lt_trans (hlive_lt56 t ht) (by decide))
    · intro i hi j hj
      rw [Nat.testBit_xor, Nat.testBit_and, M847f.BaseSieve.word_testBit _ hwm_lt hi hj,
        Nat.testBit_two_pow_sub_one, hlive_bit i hi j]
      by_cases hj48 : j < 48
      · rw [hbad_bit i hi j hj48]
        cases decide (j < w i) <;> cases decide ((lo i + j).Coprime wheel) <;> simp [hj48]
      · have hnot : ¬ j < w i := by have := hw i hi; omega
        simp [hj48, hnot]
    · intro u hu
      rw [Nat.testBit_xor, Nat.testBit_and, M847f.BaseSieve.high_bit _ hwm_lt hu]
      simp
  rw [hlive_eq, hm1, hm2, hm4, hm8, hmask56]
  rw [M847f.BaseSieve.pop56_spec liveFn hlive_lt56]
  apply M847f.BaseSieve.word_congr
  intro t ht
  rw [M847f.SievePipeline.card_Ico_eq_range_filter (lo t) (w t) (hw56 t ht)]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have hwt := hw t ht
  constructor
  · rintro ⟨hj, htb⟩; rw [hlive_bit t ht j] at htb
    have hj48 : j < 48 := by
      by_contra h; simp [h] at htb
    simp only [hj48, decide_true, Bool.true_and] at htb
    exact ⟨hj, htb⟩
  · rintro ⟨hj, htb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
    have hj48 : j < 48 := lt_of_lt_of_le htb.1 hwt
    refine ⟨hj, ?_⟩
    rw [hlive_bit t ht j]
    simp [hj48, htb.1]
    exact htb.2

def sieveRowCntLoop (ctx : M847f.SievePipeline.SieveCtx) (lo w : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, _ => (false, 0)
  | fuel + 1, m =>
      if ((ctx.guard96 + ctx.ones96 * (48 * m) - w) &&& ctx.guard96 == ctx.guard96) then
        (true, M847f.Stage1.sieveSlicesLoop (M847f.BaseSieve.min96 ctx.guard96 ctx.ones96)
          (live48Slice96 ctx) ctx.val48 ctx.val48 m lo w 0)
      else sieveRowCntLoop ctx lo w fuel (m + 1)

def sieveRowCnt (ctx : M847f.SievePipeline.SieveCtx) (lo w : ℕ) : Bool × ℕ :=
  if ((ctx.guard96 + ctx.ones96 * 1 - w) &&& ctx.guard96 == ctx.guard96) then (true, live1Row96 ctx lo w)
  else if ((ctx.guard96 + ctx.ones96 * 48 - w) &&& ctx.guard96 == ctx.guard96) then (true, live48Slice96 ctx lo w)
  else sieveRowCntLoop ctx lo w 31 2

def unpackRowsFuel (Win Wout D rowLen : ℕ) (sp : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 0
  | _, 1, w => M847f.Spread96.spreadLoop Win Wout (D - 1) sp w
  | 0, _, _ => 0
  | fuel + 1, n + 2, w =>
      let half := (n + 2) / 2
      let shiftIn := Win * rowLen * half
      let hi := w >>> shiftIn
      let lo := w - (hi <<< shiftIn)
      unpackRowsFuel Win Wout D rowLen sp fuel half lo +
        (unpackRowsFuel Win Wout D rowLen sp fuel (n + 2 - half) hi <<< (Wout * rowLen * half))

theorem unpackRowsFuel_spec {Win Wout D rowLen : ℕ} {sp : List ℕ}
    (hWin : 0 < Win) (hW : Win ≤ Wout) (hrow : rowLen = 2 ^ D)
    (hsp : sp = spreadMasks Win Wout D D) (f : ℕ → ℕ) :
    ∀ (fuel n base : ℕ), n ≤ 2 ^ fuel →
      (∀ i < n * rowLen, f (base + i) < 2 ^ Win) →
      unpackRowsFuel Win Wout D rowLen sp fuel n (word (2 ^ Win) (n * rowLen) (fun i => f (base + i))) =
        word (2 ^ Wout) (n * rowLen) (fun i => f (base + i)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n base hle hf
    match n with
    | 0 => simp [unpackRowsFuel, word]
    | 1 =>
      simp only [unpackRowsFuel, Nat.one_mul]
      subst hrow; subst hsp
      exact spreadLoop_spec hWin hW (fun i => f (base + i)) (by simpa using hf)
    | m + 2 => omega
  | succ fuel ih =>
    intro n base hle hf
    match n with
    | 0 => simp [unpackRowsFuel, word]
    | 1 =>
      simp only [unpackRowsFuel, Nat.one_mul]
      subst hrow; subst hsp
      exact spreadLoop_spec hWin hW (fun i => f (base + i)) (by simpa using hf)
    | m + 2 =>
      let half := (m + 2) / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      have hh1 : half ≤ 2 ^ fuel := by dsimp [half]; omega
      have hh2 : m + 2 - half ≤ 2 ^ fuel := by dsimp [half]; omega
      have hlen : (m + 2) * rowLen = half * rowLen + (m + 2 - half) * rowLen := by
        rw [← Nat.add_mul]; congr 1; dsimp [half]; omega
      have hshIn : Win * rowLen * half = Win * (half * rowLen) := by ring
      have hshOut : Wout * rowLen * half = Wout * (half * rowLen) := by ring
      have hsplit := M847f.StreamProfile.word_mod_split (w := Win) (l := half * rowLen) (h := (m + 2 - half) * rowLen)
        (fun i => f (base + i)) (by intro i hi; apply hf; omega)
      have hlo := M847f.StreamProfile.word_sub_shr (w := Win) (l := half * rowLen) (h := (m + 2 - half) * rowLen)
        (fun i => f (base + i)) (by intro i hi; apply hf; omega)
      simp only [unpackRowsFuel]
      rw [hlen, hshIn, hlo, hsplit.2]
      have hhi_eq : word (2 ^ Win) ((m + 2 - half) * rowLen) (fun j => f (base + (half * rowLen + j))) =
          word (2 ^ Win) ((m + 2 - half) * rowLen) (fun j => f (base + half * rowLen + j)) :=
        M847f.BaseSieve.word_congr (fun j _ => by rw [Nat.add_assoc])
      rw [hhi_eq]
      rw [ih half base hh1 (fun i hi => hf i (by omega)),
          ih (m + 2 - half) (base + half * rowLen) hh2 (fun i hi => by
            have := hf (half * rowLen + i) (by omega); rwa [← Nat.add_assoc] at this)]
      rw [hshOut, M847f.Stage1.word_split, Nat.shiftLeft_eq, pow_mul, mul_comm _ ((2 ^ Wout) ^ (half * rowLen))]
      congr 2; apply M847f.BaseSieve.word_congr; intro j _; rw [Nat.add_assoc]


structure Coarse1Ctx where
  guardC : ℕ
  onesC : ℕ
  spC1 : List ℕ

def mkCoarse1Ctx : Coarse1Ctx :=
  let onesC := (((1 : ℕ) <<< (384 * 8192)) - 1) / (((1 : ℕ) <<< 384) - 1)
  { guardC := onesC <<< 383
    onesC := onesC
    spC1 := spreadMasks 1 24 13 13 }

def Coarse1Ctx.Valid (t : Coarse1Ctx) : Prop :=
  t.guardC = word (2 ^ 384) 8192 (fun _ => 2 ^ 383) ∧
  t.onesC = word (2 ^ 384) 8192 (fun _ => 1) ∧
  t.spC1 = spreadMasks 1 24 13 13

private theorem ones_word_tight (s n : ℕ) (hs : 0 < s) :
    (((1 : ℕ) <<< (s * n)) - 1) / (((1 : ℕ) <<< s) - 1) = word (2 ^ s) n (fun _ => 1) := by
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul]
  have hb : 1 < 2 ^ s := Nat.one_lt_two_pow (by omega)
  have eq : word (2 ^ s) n (fun _ => 1) * (2 ^ s - 1) + 1 = (2 ^ s) ^ n := by
    have rad : 2 ^ s - 1 + 1 = 2 ^ s := by omega
    induction n with
    | zero => simp [word]
    | succ m ih =>
      simp only [word, Finset.sum_range_succ, Nat.one_mul, pow_succ] at ih ⊢
      rw [add_mul]
      have h1 : (2 ^ s) ^ m * (2 ^ s - 1) + (2 ^ s) ^ m = (2 ^ s) ^ m * 2 ^ s := by
        calc (2 ^ s) ^ m * (2 ^ s - 1) + (2 ^ s) ^ m
            = (2 ^ s) ^ m * (2 ^ s - 1 + 1) := by ring
          _ = (2 ^ s) ^ m * 2 ^ s := by rw [rad]
      omega
  have hsub : (2 ^ s) ^ n - 1 = word (2 ^ s) n (fun _ => 1) * (2 ^ s - 1) := by omega
  rw [hsub, Nat.mul_div_cancel _ (by omega)]

theorem mkCoarse1Ctx_valid : mkCoarse1Ctx.Valid := by
  have hones : (((1 : ℕ) <<< (384 * 8192)) - 1) / (((1 : ℕ) <<< 384) - 1) =
      word (2 ^ 384) 8192 (fun _ => 1) :=
    ones_word_tight 384 8192 (by decide)
  have hguard : ((((1 : ℕ) <<< (384 * 8192)) - 1) / (((1 : ℕ) <<< 384) - 1)) <<< 383 =
      word (2 ^ 384) 8192 (fun _ => 2 ^ 383) := by
    rw [hones, Nat.shiftLeft_eq, M847f.BaseSieve.word_mul_right]
    apply M847f.BaseSieve.word_congr; intro _ _; simp
  exact ⟨hguard, hones, rfl⟩

def sieveRow96Tight (ctx : M847f.SievePipeline.SieveCtx) (wf wc : ℕ)
    (cm cmC : List ℕ) (guardC onesC : ℕ)
    (k : ℕ) (wantCoarse : Bool) : Bool × ℕ × ℕ × ℕ × ℕ :=
  let a := M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69
  let rawEdges := ((a * ctx.rowPoly96) >>> 61) &&& ctx.mask35
  let curEdges := M847f.BaseSieve.min96 ctx.guard96 ctx.ones96 rawEdges ctx.valB
  let prev0 := if k = 0 then 52 else min (M847f.MicroAnchor.edge (r0 + k - 1) (R - 1)) B
  let prevEdges := prev0 + ((curEdges <<< 96) % ctx.cap96)
  let lo := prevEdges + ctx.ones96
  let w := curEdges - prevEdges
  let (ok, cnt) := sieveRowCnt ctx lo w
  if ok then
    let maxF := ((1 : ℕ) <<< wf) - 1
    if ((ctx.guard96 + ctx.ones96 * maxF - cnt) &&& ctx.guard96 == ctx.guard96) then
      let b96 := ((1 : ℕ) <<< 96) - 1
      let pq := cnt % (b96 * b96)
      let pRow := pq % b96
      let qRow := pq / b96
      let fineRow := M847f.BaseSieve.compactLoop wf 96 15 0 cm cnt
      if wantCoarse then
        let s4 := (cnt &&& ctx.mMod4) + ((cnt >>> 96) &&& ctx.mMod4) +
          ((cnt >>> 192) &&& ctx.mMod4) + ((cnt >>> 288) &&& ctx.mMod4)
        let maxC := ((1 : ℕ) <<< wc) - 1
        if ((guardC + onesC * maxC - s4) &&& guardC == guardC) then
          let coarseRow := M847f.BaseSieve.compactLoop wc 384 13 0 cmC s4
          (true, fineRow, coarseRow, pRow, qRow)
        else (false, 0, 0, 0, 0)
      else (true, fineRow, 0, pRow, qRow)
    else (false, 0, 0, 0, 0)
  else (false, 0, 0, 0, 0)

set_option maxHeartbeats 800000 in
theorem sieveRow96Tight_spec (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {wf wc : ℕ} {cm cmC : List ℕ} {guardC onesC : ℕ}
    (hwf0 : 0 < wf) (hwf24 : wf ≤ 24)
    (hwc0 : 0 < wc) (hwc24 : wc ≤ 24)
    (hcm : cm = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask wf 96 15 15)
    (hcmC : cmC = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask wc 384 13 13)
    (hguardC : guardC = word (2 ^ 384) 8192 (fun _ => 2 ^ 383))
    (honesC : onesC = word (2 ^ 384) 8192 (fun _ => 1))
    (k : ℕ) (hk : k < nRows) (wantCoarse : Bool)
    (fRow cRow pRow qRow : ℕ)
    (hok : sieveRow96Tight ctx wf wc cm cmC guardC onesC k wantCoarse = (true, fRow, cRow, pRow, qRow)) :
    fRow = word (2 ^ wf) R (fun t => fk 1 (k * R + t)) ∧
    (wantCoarse = true → cRow = word (2 ^ wc) 8192 (fun q => gk 1 (k * 8192 + q))) ∧
    pRow = ∑ t ∈ range R, fk 1 (k * R + t) ∧
    qRow = ∑ t ∈ range R, t * fk 1 (k * R + t) ∧
    (∀ t < R, fk 1 (k * R + t) < 2 ^ wf) ∧
    (wantCoarse = true → ∀ q < 8192, gk 1 (k * 8192 + q) < 2 ^ wc) ∧
    (∀ t < R, fk 1 (k * R + t) ≤ 1536) := by
  have hpoly_eq := hctx.1
  have hcap_eq := hctx.2.1
  have hones := hctx.2.2.1
  have hguard := hctx.2.2.2.1
  have hm35 := hctx.2.2.2.2.1
  have hv48 := hctx.2.2.2.2.2.2.2.1
  have hvB := hctx.2.2.2.2.2.2.2.2.1
  have hmMod4 := hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold sieveRow96Tight at hok
  dsimp only at hok
  have hrk : r0 + k ≤ 8342 := by dsimp [r0, nRows] at *; omega
  have hA_lt : M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69 < 2 ^ 61 :=
    M847f.MicroAnchor.rowAnchor_shr69_lt hrk
  have hprod_lt : ∀ t < R, (M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69) * M847f.MicroAnchor.poly3 (t + 1) < 2 ^ 96 := by
    intro t ht
    have hp := M847f.MicroAnchor.poly3_lt (t + 1) (by omega)
    have h96 : 2 ^ 61 * 2 ^ 35 = 2 ^ 96 := by decide
    nlinarith
  set rawEdges := (((M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69) * ctx.rowPoly96) >>> 61) &&& ctx.mask35
  set curEdges := M847f.BaseSieve.min96 ctx.guard96 ctx.ones96 rawEdges ctx.valB
  set prev0 := if k = 0 then 52 else min (M847f.MicroAnchor.edge (r0 + k - 1) (R - 1)) B
  set prevEdges := prev0 + ((curEdges <<< 96) % ctx.cap96)
  set lo := prevEdges + ctx.ones96
  set w := curEdges - prevEdges
  have hraw_eq : rawEdges = word (2 ^ 96) R (fun t => M847f.MicroBins.rawEdge (k * R + t)) := by
    dsimp only [rawEdges]
    rw [hpoly_eq, hm35, M847f.Stage1.word_mul_left,
      M847f.BaseSieve.word_shr_and (w := 96) (s := 61) (k := 35) (by decide) (by decide) _ hprod_lt]
    apply M847f.BaseSieve.word_congr; intro t ht
    have hshr_lt : ((M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69) * M847f.MicroAnchor.poly3 (t + 1)) >>> 61 < 2 ^ 35 := by
      rw [Nat.shiftRight_eq_div_pow]
      have := hprod_lt t ht
      have : 2 ^ 35 * 2 ^ 61 = 2 ^ 96 := by decide
      omega
    rw [Nat.mod_eq_of_lt hshr_lt]
    unfold M847f.MicroBins.rawEdge M847f.MicroAnchor.edge
    have hd : (k * R + t) / R = k := by rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt ht, Nat.add_zero]
    have hm : (k * R + t) % R = t := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    rw [hd, hm]
  have hraw_lt : ∀ t < R, M847f.MicroBins.rawEdge (k * R + t) < 2 ^ 95 := by
    intro t ht
    unfold M847f.MicroBins.rawEdge M847f.MicroAnchor.edge
    have hd : (k * R + t) / R = k := by rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt ht, Nat.add_zero]
    have hm : (k * R + t) % R = t := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    rw [hd, hm, Nat.shiftRight_eq_div_pow]
    exact lt_trans ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 61)).mpr (by rw [show 2 ^ 35 * 2 ^ 61 = 2 ^ 96 by decide]; exact hprod_lt t ht)) (by decide)
  have hcur_eq : curEdges = word (2 ^ 96) R (fun t => M847f.MicroBins.edgeClamped (k * R + t)) := by
    dsimp only [curEdges]
    rw [hguard, hones, hraw_eq, hvB]
    exact M847f.BaseSieve.min96_spec _ _ hraw_lt (fun _ _ => by decide)
  have hprev0_eq : prev0 = M847f.MicroBins.prevEdge (k * R) := by
    dsimp only [prev0]
    unfold M847f.MicroBins.prevEdge
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, show k * R = 0 by rw [hk0, Nat.zero_mul], ite_eq_left rfl]
    · have hkR : k * R ≠ 0 := Nat.mul_ne_zero hk0 (by decide)
      rw [ite_eq_right hk0, ite_eq_right hkR]
      unfold M847f.MicroBins.edgeClamped M847f.MicroBins.rawEdge
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hR1 : 1 ≤ R := by decide
      have hsub : k * R - 1 = (k - 1) * R + (R - 1) := by
        have h1 : k * R = (k - 1) * R + R := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.add_mul, Nat.one_mul]
        rw [h1, Nat.add_sub_assoc hR1]
      have hd : (k * R - 1) / R = k - 1 := by
        rw [hsub, Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide : R - 1 < R), Nat.add_zero]
      have hm : (k * R - 1) % R = R - 1 := by
        rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide : R - 1 < R)]
      rw [hd, hm]
      exact congrArg (fun x => min (M847f.MicroAnchor.edge x (R - 1)) B) (by omega)
  have hcur_lt96 : ∀ t < R, M847f.MicroBins.edgeClamped (k * R + t) < 2 ^ 96 := fun t _ =>
    lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
  have hprev_eq : prevEdges = word (2 ^ 96) R (fun t => M847f.MicroBins.prevEdge (k * R + t)) := by
    dsimp only [prevEdges]
    rw [hcur_eq, hcap_eq, M847f.Stage1.word_shift_insert (w := 96) (n := R) (by decide) prev0 _ hcur_lt96]
    apply M847f.BaseSieve.word_congr; intro t _
    cases t with
    | zero => rw [ite_eq_left rfl, Nat.add_zero]; exact hprev0_eq
    | succ t' =>
      have hnz : k * R + (t' + 1) ≠ 0 := by omega
      have hnz' : t' + 1 ≠ 0 := Nat.succ_ne_zero t'
      unfold M847f.MicroBins.prevEdge
      rw [ite_eq_right hnz', ite_eq_right hnz]
      exact congrArg M847f.MicroBins.edgeClamped (by omega)
  let loFn := fun t => M847f.MicroBins.prevEdge (k * R + t) + 1
  let wFn := fun t => M847f.MicroBins.edgeClamped (k * R + t) - M847f.MicroBins.prevEdge (k * R + t)
  have hple : ∀ t < R, M847f.MicroBins.prevEdge (k * R + t) ≤ M847f.MicroBins.edgeClamped (k * R + t) :=
    fun t ht => M847f.MicroBins.prevEdge_le_edgeClamped (by dsimp [lenB, nRows, R] at *; nlinarith)
  have hlo_eq : lo = word (2 ^ 96) R loFn := by
    dsimp only [lo]; rw [hprev_eq, hones]; exact M847f.Stage1.word_add _ _ _ _
  have hw_eq : w = word (2 ^ 96) R wFn := by
    dsimp only [w]; rw [hcur_eq, hprev_eq]; exact M847f.Stage1.word_sub _ _ _ _ hple
  have hlo_bd : ∀ t < R, loFn t + 1536 < 18000000000 := fun t ht => by
    have h1 := hple t ht
    have h2 : M847f.MicroBins.edgeClamped (k * R + t) ≤ B := Nat.min_le_right _ _
    dsimp only [loFn, B] at *; omega
  have hw_lt95 : ∀ t < R, wFn t < 2 ^ 95 := fun t _ => by
    have h2 : M847f.MicroBins.edgeClamped (k * R + t) ≤ B := Nat.min_le_right _ _
    dsimp only [wFn, B] at *; omega
  have hle_sound : ∀ c, c < 2 ^ 95 →
      ((ctx.guard96 + ctx.ones96 * c - w) &&& ctx.guard96 == ctx.guard96) = true →
      ∀ t < R, wFn t ≤ c := by
    intro c hc hchk
    rw [beq_iff_eq, hguard, hones, hw_eq] at hchk
    have hmulc : word (2 ^ 96) R (fun _ => 1) * c = word (2 ^ 96) R (fun _ => c) := by
      rw [M847f.BaseSieve.word_mul_right]; apply M847f.BaseSieve.word_congr; intro _ _; simp
    rw [hmulc] at hchk
    exact M847f.PackedRank.all_le 95 R (2 ^ 96) rfl wFn (fun _ => c) hw_lt95 (fun _ _ => hc) hchk
  have hfk_eq : ∀ t < R, ((Ico (loFn t) (loFn t + wFn t)).filter (fun n => n.Coprime wheel)).card =
      fk 1 (k * R + t) := fun t ht =>
    (fk_one_eq_Ico (by dsimp [lenB, nRows, R] at *; nlinarith)).symm
  have hmin_spec : ∀ f g : ℕ → ℕ, (∀ i < R, f i < 2 ^ 95) → (∀ i < R, g i < 2 ^ 95) →
      M847f.BaseSieve.min96 ctx.guard96 ctx.ones96
        (word (2 ^ 96) R f) (word (2 ^ 96) R g) = word (2 ^ 96) R (fun i => min (f i) (g i)) := by
    intro f g hf hg; rw [hguard, hones]; exact M847f.BaseSieve.min96_spec f g hf hg
  have hzero_word : (0 : ℕ) = word (2 ^ 96) R (fun _ => 0) := by simp [word]
  have hslices_eq (m : ℕ) (hm : m ≤ 32) (hwm : ∀ t < R, wFn t ≤ 48 * m) :
      M847f.Stage1.sieveSlicesLoop
        (M847f.BaseSieve.min96 ctx.guard96 ctx.ones96)
        (live48Slice96 ctx) ctx.val48 ctx.val48 m lo w 0 =
      word (2 ^ 96) R (fun t => fk 1 (k * R + t)) := by
    rw [hv48, hlo_eq, hw_eq, hzero_word, M847f.Stage1.sieveSlicesLoop_spec hmin_spec (live48Slice96_spec ctx hctx)
      M847f.SievePipeline.card_Ico_rough_add m loFn wFn (fun _ => 0)
      (fun t ht => by have := hlo_bd t ht; omega) hwm]
    apply M847f.BaseSieve.word_congr; intro t ht; rw [Nat.zero_add, hfk_eq t ht]
  have hfk_le_w : ∀ t < R, fk 1 (k * R + t) ≤ wFn t := fun t ht => by
    rw [← hfk_eq t ht]
    calc ((Ico (loFn t) (loFn t + wFn t)).filter _).card
        ≤ (Ico (loFn t) (loFn t + wFn t)).card := Finset.card_filter_le _ _
      _ = wFn t := by simp
  have hcnt_branch : ∃ cnt, cnt = word (2 ^ 96) R (fun t => fk 1 (k * R + t)) ∧
      (∀ t < R, fk 1 (k * R + t) ≤ 1536) ∧
      ((ctx.guard96 + ctx.ones96 * (((1 : ℕ) <<< wf) - 1) - cnt) &&& ctx.guard96 == ctx.guard96) = true ∧
      fRow = M847f.BaseSieve.compactLoop wf 96 15 0 cm cnt ∧
      pRow = cnt % ((((1 : ℕ) <<< 96) - 1) * (((1 : ℕ) <<< 96) - 1)) % (((1 : ℕ) <<< 96) - 1) ∧
      qRow = cnt % ((((1 : ℕ) <<< 96) - 1) * (((1 : ℕ) <<< 96) - 1)) / (((1 : ℕ) <<< 96) - 1) ∧
      (wantCoarse = true →
        let s4 := (cnt &&& ctx.mMod4) + ((cnt >>> 96) &&& ctx.mMod4) +
          ((cnt >>> 192) &&& ctx.mMod4) + ((cnt >>> 288) &&& ctx.mMod4)
        ((guardC + onesC * (((1 : ℕ) <<< wc) - 1) - s4) &&& guardC == guardC) = true ∧
        cRow = M847f.BaseSieve.compactLoop wc 384 13 0 cmC s4) := by
    cases hrc : sieveRowCnt ctx lo w with
    | mk ok cnt =>
      rw [hrc] at hok
      cases ok with
      | false => simp at hok
      | true =>
        dsimp only at hok
        rw [ite_eq_left rfl] at hok
        by_cases hokF : ((ctx.guard96 + ctx.ones96 * (((1 : ℕ) <<< wf) - 1) - cnt) &&& ctx.guard96 == ctx.guard96) = true
        · rw [ite_eq_left hokF] at hok
          have hcnt_val : cnt = word (2 ^ 96) R (fun t => fk 1 (k * R + t)) ∧
              (∀ t < R, fk 1 (k * R + t) ≤ 1536) := by
            unfold sieveRowCnt at hrc
            by_cases h1 : ((ctx.guard96 + ctx.ones96 * 1 - w) &&& ctx.guard96 == ctx.guard96) = true
            · rw [ite_eq_left h1] at hrc; simp only [Prod.mk.injEq, true_and] at hrc; subst hrc
              have hw1 := hle_sound 1 (by decide) h1
              exact ⟨by rw [hlo_eq, hw_eq, live1Row96_spec ctx hctx loFn wFn (fun t ht => by have := hlo_bd t ht; omega) hw1]; exact M847f.BaseSieve.word_congr hfk_eq,
                fun t ht => le_trans (hfk_le_w t ht) (by have := hw1 t ht; omega)⟩
            · rw [ite_eq_right h1] at hrc
              by_cases h48 : ((ctx.guard96 + ctx.ones96 * 48 - w) &&& ctx.guard96 == ctx.guard96) = true
              · rw [ite_eq_left h48] at hrc; simp only [Prod.mk.injEq, true_and] at hrc; subst hrc
                have hw48 := hle_sound 48 (by decide) h48
                exact ⟨by rw [hlo_eq, hw_eq, live48Slice96_spec ctx hctx loFn wFn (fun t ht => by have := hlo_bd t ht; omega) hw48]; exact M847f.BaseSieve.word_congr hfk_eq,
                  fun t ht => le_trans (hfk_le_w t ht) (by have := hw48 t ht; omega)⟩
              · rw [ite_eq_right h48] at hrc
                have hloop : ∀ fl m, m + fl ≤ 33 →
                    sieveRowCntLoop ctx lo w fl m = (true, cnt) →
                    cnt = word (2 ^ 96) R (fun t => fk 1 (k * R + t)) ∧ (∀ t < R, fk 1 (k * R + t) ≤ 1536) := by
                  intro fl
                  induction fl with
                  | zero => intro m _ h; simp [sieveRowCntLoop] at h
                  | succ fl ih =>
                    intro m hmf h
                    unfold sieveRowCntLoop at h
                    by_cases hchk : ((ctx.guard96 + ctx.ones96 * (48 * m) - w) &&& ctx.guard96 == ctx.guard96) = true
                    · rw [ite_eq_left hchk] at h; simp only [Prod.mk.injEq, true_and] at h; subst h
                      have hm32 : m ≤ 32 := by omega
                      have hwm := hle_sound (48 * m) (lt_of_le_of_lt (by omega : 48 * m ≤ 1536) (by decide)) hchk
                      exact ⟨hslices_eq m hm32 hwm, fun t ht => le_trans (hfk_le_w t ht) (by have := hwm t ht; omega)⟩
                    · rw [ite_eq_right hchk] at h
                      exact ih (m + 1) (by omega) h
                exact hloop 31 2 (by decide) hrc
          cases wantCoarse with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hok
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
            exact ⟨cnt, hcnt_val.1, hcnt_val.2, hokF, rfl, rfl, rfl, fun h => by cases h⟩
          | true =>
            simp only [↓reduceIte] at hok
            set s4 := (cnt &&& ctx.mMod4) + ((cnt >>> 96) &&& ctx.mMod4) +
              ((cnt >>> 192) &&& ctx.mMod4) + ((cnt >>> 288) &&& ctx.mMod4)
            by_cases hokC : ((guardC + onesC * (((1 : ℕ) <<< wc) - 1) - s4) &&& guardC == guardC) = true
            · rw [ite_eq_left hokC] at hok
              simp only [Prod.mk.injEq, true_and] at hok
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
              exact ⟨cnt, hcnt_val.1, hcnt_val.2, hokF, rfl, rfl, rfl, fun _ => ⟨hokC, rfl⟩⟩
            · rw [ite_eq_right hokC] at hok; simp at hok
        · rw [ite_eq_right hokF] at hok; simp at hok
  obtain ⟨cnt, hcnt, hle1536, hokF, hfRow, hpRow, hqRow, hcoarse_branch⟩ := hcnt_branch
  have hmaxF_lt : (((1 : ℕ) <<< wf) - 1) < 2 ^ 95 := by
    rw [Nat.one_shiftLeft]
    have h1 : 2 ^ wf ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 0 < 2) hwf24
    have h2 : 2 ^ 24 < 2 ^ 95 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 24 < 95)
    omega
  have hfk_lt_wf : ∀ t < R, fk 1 (k * R + t) < 2 ^ wf := by
    rw [beq_iff_eq, hguard, hones, hcnt] at hokF
    have hmul : word (2 ^ 96) R (fun _ => 1) * (((1 : ℕ) <<< wf) - 1) =
        word (2 ^ 96) R (fun _ => ((1 : ℕ) <<< wf) - 1) := by
      rw [M847f.BaseSieve.word_mul_right]; apply M847f.BaseSieve.word_congr; intro _ _; simp
    rw [hmul] at hokF
    have hall := M847f.PackedRank.all_le 95 R (2 ^ 96) rfl (fun t => fk 1 (k * R + t))
      (fun _ => ((1 : ℕ) <<< wf) - 1)
      (fun t ht => lt_of_le_of_lt (hle1536 t ht) (by decide)) (fun _ _ => hmaxF_lt) hokF
    intro t ht
    have := hall t ht
    rw [Nat.one_shiftLeft] at this
    have hpos : 0 < 2 ^ wf := Nat.two_pow_pos wf
    omega
  have hcomp_loop : ∀ {Wout W D : ℕ}, 0 < Wout → Wout ≤ W → ∀ (f : ℕ → ℕ), (∀ i < 2 ^ D, f i < 2 ^ Wout) →
      M847f.BaseSieve.compactLoop Wout W D 0 (M847f.Stage1.compactMasks M847f.BaseSieve.compactMask Wout W D D)
        (word (2 ^ W) (2 ^ D) f) = word (2 ^ Wout) (2 ^ D) f := fun hWout hW f hf =>
    M847f.Stage1.compactLoop_spec M847f.BaseSieve.compactMask M847f.BaseSieve.compactLoop
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
      (fun hWout' hW' hk' f' hf' => M847f.BaseSieve.compactStep_spec hWout' hW' hk' f' hf')
      hWout hW f hf
  have hPQ := M847f.Stage1.exactPQ96_row (fun hb f hP hQ => exactPQ_any hb f hP hQ)
    (fun t => fk 1 (k * R + t)) hle1536
  dsimp only at hPQ
  have hcoarse_all : wantCoarse = true →
      cRow = word (2 ^ wc) 8192 (fun q => gk 1 (k * 8192 + q)) ∧
      (∀ q < 8192, gk 1 (k * 8192 + q) < 2 ^ wc) := by
    intro hwt
    obtain ⟨hokC, hcRow⟩ := hcoarse_branch hwt
    have hs4 := M847f.Stage1.sum4_word96
      (fun w n hw f g hf hg => M847f.BaseSieve.word_and hw f g hf hg)
      (fun w n s k' hw hsk f hf => M847f.BaseSieve.word_shr_and hw hsk f hf)
      (n := 8192) (fun t => fk 1 (k * R + t))
      (fun t ht => lt_of_le_of_lt (hle1536 t ht) (by decide))
    dsimp only at hs4
    rw [show 4 * 8192 = R by decide] at hs4
    have hgk_sum : ∀ q, fk 1 (k * R + 4 * q) + fk 1 (k * R + (4 * q + 1)) +
        fk 1 (k * R + (4 * q + 2)) + fk 1 (k * R + (4 * q + 3)) = gk 1 (k * 8192 + q) := fun q => by
      rw [gk_one_eq_sum4]
      have e0 : 4 * (k * 8192 + q) = k * R + 4 * q := by dsimp [R]; ring
      have e1 : 4 * (k * 8192 + q) + 1 = k * R + (4 * q + 1) := by dsimp [R]; ring
      have e2 : 4 * (k * 8192 + q) + 2 = k * R + (4 * q + 2) := by dsimp [R]; ring
      have e3 : 4 * (k * 8192 + q) + 3 = k * R + (4 * q + 3) := by dsimp [R]; ring
      rw [e3, e2, e1, e0]
    have hs4_eq : (cnt &&& ctx.mMod4) + ((cnt >>> 96) &&& ctx.mMod4) +
        ((cnt >>> 192) &&& ctx.mMod4) + ((cnt >>> 288) &&& ctx.mMod4) =
        word (2 ^ 384) 8192 (fun q => gk 1 (k * 8192 + q)) := by
      rw [hmMod4, hcnt, hs4]; exact M847f.BaseSieve.word_congr (fun q _ => hgk_sum q)
    have hgk_lt383 : ∀ q < 8192, gk 1 (k * 8192 + q) < 2 ^ 383 := fun q hq => by
      rw [← hgk_sum q]
      have h0 := hle1536 (4 * q) (by dsimp [R]; omega)
      have h1 := hle1536 (4 * q + 1) (by dsimp [R]; omega)
      have h2 := hle1536 (4 * q + 2) (by dsimp [R]; omega)
      have h3 := hle1536 (4 * q + 3) (by dsimp [R]; omega)
      have hbig : 6144 < 2 ^ 383 := lt_of_lt_of_le (by decide : 6144 < 2 ^ 13)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 13 ≤ 383))
      omega
    have hmaxC_lt : (((1 : ℕ) <<< wc) - 1) < 2 ^ 383 := by
      rw [Nat.one_shiftLeft]
      have h1 : 2 ^ wc ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 0 < 2) hwc24
      have h2 : 2 ^ 24 < 2 ^ 383 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 24 < 383)
      omega
    have hgk_lt_wc : ∀ q < 8192, gk 1 (k * 8192 + q) < 2 ^ wc := by
      rw [beq_iff_eq, hguardC, honesC, hs4_eq] at hokC
      have hmul : word (2 ^ 384) 8192 (fun _ => 1) * (((1 : ℕ) <<< wc) - 1) =
          word (2 ^ 384) 8192 (fun _ => ((1 : ℕ) <<< wc) - 1) := by
        rw [M847f.BaseSieve.word_mul_right]; apply M847f.BaseSieve.word_congr; intro _ _; simp
      rw [hmul] at hokC
      have hall := M847f.PackedRank.all_le 383 8192 (2 ^ 384) rfl (fun q => gk 1 (k * 8192 + q))
        (fun _ => ((1 : ℕ) <<< wc) - 1) hgk_lt383 (fun _ _ => hmaxC_lt) hokC
      intro q hq
      have := hall q hq
      rw [Nat.one_shiftLeft] at this
      have hpos : 0 < 2 ^ wc := Nat.two_pow_pos wc
      omega
    refine ⟨?_, hgk_lt_wc⟩
    rw [hcRow, hcmC, hs4_eq]
    have hcomp := hcomp_loop (Wout := wc) (W := 384) (D := 13) hwc0 (by omega)
      (fun q => gk 1 (k * 8192 + q)) (fun q hq => hgk_lt_wc q (by simpa using hq))
    rw [show (2 : ℕ) ^ 13 = 8192 by decide] at hcomp
    exact hcomp
  refine ⟨?_, fun h => (hcoarse_all h).1, ?_, ?_, hfk_lt_wf, fun h => (hcoarse_all h).2, hle1536⟩
  · rw [hfRow, hcm, hcnt]
    exact hcomp_loop (Wout := wf) (W := 96) (D := 15) hwf0 (by omega) (fun t => fk 1 (k * R + t)) hfk_lt_wf
  · rw [hpRow, hcnt]; simpa [Nat.one_shiftLeft] using hPQ.1
  · rw [hqRow, hcnt]; simpa [Nat.one_shiftLeft] using hPQ.2

def SieveSegValidT (wf wc : ℕ) (wantCoarse : Bool) (startRow n : ℕ)
    (res : Bool × ℕ × ℕ × ℕ × ℕ) : Prop :=
  res.1 = true ∧
  res.2.1 = word (2 ^ wf) (n * R) (fun i => fk 1 (startRow * R + i)) ∧
  (wantCoarse = true → res.2.2.1 = word (2 ^ wc) (n * 8192) (fun i => gk 1 (startRow * 8192 + i))) ∧
  res.2.2.2.1 = ∑ i ∈ range (n * R), fk 1 (startRow * R + i) ∧
  res.2.2.2.2 = ∑ i ∈ range (n * R), i * fk 1 (startRow * R + i) ∧
  (∀ i < n * R, fk 1 (startRow * R + i) < 2 ^ wf) ∧
  (wantCoarse = true → ∀ i < n * 8192, gk 1 (startRow * 8192 + i) < 2 ^ wc) ∧
  (∀ i < n * R, fk 1 (startRow * R + i) ≤ 1536)

theorem sieveRangeT_sound_range (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {wf wc : ℕ} {cm cmC : List ℕ} {guardC onesC : ℕ}
    (hwf0 : 0 < wf) (hwf24 : wf ≤ 24) (hwc0 : 0 < wc) (hwc24 : wc ≤ 24)
    (hcm : cm = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask wf 96 15 15)
    (hcmC : cmC = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask wc 384 13 13)
    (hguardC : guardC = word (2 ^ 384) 8192 (fun _ => 2 ^ 383))
    (honesC : onesC = word (2 ^ 384) 8192 (fun _ => 1))
    (wantCoarse : Bool) (fuel startRow n fOut cOut pOut qOut : ℕ)
    (hlim : startRow + n ≤ nRows)
    (hok : M847f.Stage1.sieveRangeFuel wf wc R 8192 (sieveRow96Tight ctx wf wc cm cmC guardC onesC) wantCoarse fuel startRow n =
      (true, fOut, cOut, pOut, qOut)) :
    SieveSegValidT wf wc wantCoarse startRow n (true, fOut, cOut, pOut, qOut) := by
  have hspec := M847f.Stage1.sieveRangeFuel_spec wf wc R 8192
    (rowFn := fun k wcB => if k < nRows then sieveRow96Tight ctx wf wc cm cmC guardC onesC k wcB else (false, 0, 0, 0, 0))
    (fineCnt := fk 1) (coarseCnt := gk 1)
    (by
      intro k wcB fR cR pR qR hr
      by_cases hk : k < nRows
      · rw [ite_eq_left hk] at hr
        have hs := sieveRow96Tight_spec ctx hctx hwf0 hwf24 hwc0 hwc24 hcm hcmC hguardC honesC k hk wcB fR cR pR qR hr
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
      · rw [ite_eq_right hk] at hr; simp at hr)
    wantCoarse
  have hcongr : ∀ fl sr m, sr + m ≤ nRows →
      M847f.Stage1.sieveRangeFuel wf wc R 8192 (sieveRow96Tight ctx wf wc cm cmC guardC onesC) wantCoarse fl sr m =
      M847f.Stage1.sieveRangeFuel wf wc R 8192
        (fun k wcB => if k < nRows then sieveRow96Tight ctx wf wc cm cmC guardC onesC k wcB else (false, 0, 0, 0, 0)) wantCoarse fl sr m := by
    intro fl
    induction fl with
    | zero =>
      intro sr m hm
      cases m with
      | zero => rfl
      | succ m' => cases m' with
        | zero => simp [M847f.Stage1.sieveRangeFuel, show sr < nRows by omega]
        | succ m'' => rfl
    | succ fl ih =>
      intro sr m hm
      cases m with
      | zero => rfl
      | succ m' => cases m' with
        | zero => simp [M847f.Stage1.sieveRangeFuel, show sr < nRows by omega]
        | succ m'' =>
          simp only [M847f.Stage1.sieveRangeFuel]
          rw [ih sr ((m'' + 2) / 2) (by omega), ih (sr + (m'' + 2) / 2) (m'' + 2 - (m'' + 2) / 2) (by omega)]
  have hok' : M847f.Stage1.sieveRangeFuel wf wc R 8192
      (fun k wcB => if k < nRows then sieveRow96Tight ctx wf wc cm cmC guardC onesC k wcB else (false, 0, 0, 0, 0)) wantCoarse fuel startRow n =
      (true, fOut, cOut, pOut, qOut) := by rw [← hcongr fuel startRow n hlim]; exact hok
  have hres := hspec fuel startRow n fOut cOut pOut qOut hok'
  have hbds : ∀ fl sr m fO cO pO qO, sr + m ≤ nRows →
      M847f.Stage1.sieveRangeFuel wf wc R 8192 (sieveRow96Tight ctx wf wc cm cmC guardC onesC) wantCoarse fl sr m =
        (true, fO, cO, pO, qO) →
      (∀ i < m * R, fk 1 (sr * R + i) < 2 ^ wf) ∧
      (wantCoarse = true → ∀ i < m * 8192, gk 1 (sr * 8192 + i) < 2 ^ wc) ∧
      (∀ i < m * R, fk 1 (sr * R + i) ≤ 1536) := by
    intro fl
    induction fl with
    | zero =>
      intro sr m fO cO pO qO hm hr
      cases m with
      | zero => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi, fun _ hi => by simp at hi⟩
      | succ m' => cases m' with
        | zero =>
          simp only [M847f.Stage1.sieveRangeFuel] at hr
          have hs := sieveRow96Tight_spec ctx hctx hwf0 hwf24 hwc0 hwc24 hcm hcmC hguardC honesC sr (by omega) wantCoarse fO cO pO qO hr
          exact ⟨fun i hi => hs.2.2.2.2.1 i (by simpa using hi),
                 fun hwt i hi => hs.2.2.2.2.2.1 hwt i (by simpa using hi),
                 fun i hi => hs.2.2.2.2.2.2 i (by simpa using hi)⟩
        | succ m'' => simp [M847f.Stage1.sieveRangeFuel] at hr
    | succ fl ih =>
      intro sr m fO cO pO qO hm hr
      cases m with
      | zero => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi, fun _ hi => by simp at hi⟩
      | succ m' => cases m' with
        | zero =>
          simp only [M847f.Stage1.sieveRangeFuel] at hr
          have hs := sieveRow96Tight_spec ctx hctx hwf0 hwf24 hwc0 hwc24 hcm hcmC hguardC honesC sr (by omega) wantCoarse fO cO pO qO hr
          exact ⟨fun i hi => hs.2.2.2.2.1 i (by simpa using hi),
                 fun hwt i hi => hs.2.2.2.2.2.1 hwt i (by simpa using hi),
                 fun i hi => hs.2.2.2.2.2.2 i (by simpa using hi)⟩
        | succ m'' =>
          let half := (m'' + 2) / 2
          simp only [M847f.Stage1.sieveRangeFuel] at hr
          cases h1 : M847f.Stage1.sieveRangeFuel wf wc R 8192 (sieveRow96Tight ctx wf wc cm cmC guardC onesC) wantCoarse fl sr half with
          | mk ok1 r1 =>
            rcases r1 with ⟨f1, c1, p1, q1⟩
            rw [h1] at hr
            cases ok1 with
            | false => simp at hr
            | true =>
              cases h2 : M847f.Stage1.sieveRangeFuel wf wc R 8192 (sieveRow96Tight ctx wf wc cm cmC guardC onesC) wantCoarse fl (sr + half) (m'' + 2 - half) with
              | mk ok2 r2 =>
                rcases r2 with ⟨f2, c2, p2, q2⟩
                rw [h2] at hr
                cases ok2 with
                | false => simp at hr
                | true =>
                  have b1 := ih sr half f1 c1 p1 q1 (by omega) h1
                  have b2 := ih (sr + half) (m'' + 2 - half) f2 c2 p2 q2 (by omega) h2
                  refine ⟨fun i hi => ?_, fun hwt i hi => ?_, fun i hi => ?_⟩
                  · by_cases hil : i < half * R
                    · exact b1.1 i hil
                    · have hi2 : i - half * R < (m'' + 2 - half) * R := by
                        have hsp : (m'' + 1 + 1) * R = half * R + (m'' + 2 - half) * R := by rw [← Nat.add_mul]; congr 1; dsimp [half]; omega
                        omega
                      have h := b2.1 (i - half * R) hi2
                      rwa [show (sr + half) * R + (i - half * R) = sr * R + i by rw [Nat.add_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hil)]] at h
                  · by_cases hil : i < half * 8192
                    · exact b1.2.1 hwt i hil
                    · have hi2 : i - half * 8192 < (m'' + 2 - half) * 8192 := by
                        have hsp : (m'' + 1 + 1) * 8192 = half * 8192 + (m'' + 2 - half) * 8192 := by rw [← Nat.add_mul]; congr 1; dsimp [half]; omega
                        omega
                      have h := b2.2.1 hwt (i - half * 8192) hi2
                      rwa [show (sr + half) * 8192 + (i - half * 8192) = sr * 8192 + i by rw [Nat.add_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hil)]] at h
                  · by_cases hil : i < half * R
                    · exact b1.2.2 i hil
                    · have hi2 : i - half * R < (m'' + 2 - half) * R := by
                        have hsp : (m'' + 1 + 1) * R = half * R + (m'' + 2 - half) * R := by rw [← Nat.add_mul]; congr 1; dsimp [half]; omega
                        omega
                      have h := b2.2.2 (i - half * R) hi2
                      rwa [show (sr + half) * R + (i - half * R) = sr * R + i by rw [Nat.add_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hil)]] at h
  have hb := hbds fuel startRow n fOut cOut pOut qOut hlim hok
  exact ⟨rfl, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2, hb.1, hb.2.1, hb.2.2⟩

theorem sieveRangeT_segValid (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {wf wc : ℕ} {cm cmC : List ℕ} {guardC onesC : ℕ}
    (hwf0 : 0 < wf) (hwf24 : wf ≤ 24) (hwc0 : 0 < wc) (hwc24 : wc ≤ 24)
    (hcm : cm = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask wf 96 15 15)
    (hcmC : cmC = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask wc 384 13 13)
    (hguardC : guardC = word (2 ^ 384) 8192 (fun _ => 2 ^ 383))
    (honesC : onesC = word (2 ^ 384) 8192 (fun _ => 1))
    (wantCoarse : Bool) (fuel startRow n : ℕ) (v : Bool × ℕ × ℕ × ℕ × ℕ)
    (hlim : startRow + n ≤ nRows)
    (hv : v = M847f.Stage1.sieveRangeFuel wf wc R 8192 (sieveRow96Tight ctx wf wc cm cmC guardC onesC) wantCoarse fuel startRow n)
    (hok : v.1 = true) :
    SieveSegValidT wf wc wantCoarse startRow n v := by
  rcases v with ⟨ok, fO, cO, pO, qO⟩
  dsimp only at hok; subst hok
  exact sieveRangeT_sound_range ctx hctx hwf0 hwf24 hwc0 hwc24 hcm hcmC hguardC honesC
    wantCoarse fuel startRow n fO cO pO qO hlim hv.symm

private theorem word_shl_concatT (w l h : ℕ) (f g k : ℕ → ℕ)
    (hf : ∀ i < l, f i = k i) (hg : ∀ j < h, g j = k (l + j)) :
    word (2 ^ w) l f + (word (2 ^ w) h g <<< (w * l)) = word (2 ^ w) (l + h) k := by
  rw [M847f.Stage1.word_split, Nat.shiftLeft_eq, pow_mul, mul_comm _ ((2 ^ w) ^ l)]
  exact congrArg₂ (· + ·) (M847f.BaseSieve.word_congr hf)
    (congrArg ((2 ^ w) ^ l * ·) (M847f.BaseSieve.word_congr hg))

def mergeSieveResT (wf wc : ℕ) (b1 b2 : Bool × ℕ × ℕ × ℕ × ℕ) (n1 : ℕ) (wantCoarse : Bool) :
    Bool × ℕ × ℕ × ℕ × ℕ :=
  if b1.1 && b2.1 then
    (true,
     b1.2.1 + (b2.2.1 <<< (wf * (n1 * R))),
     if wantCoarse then b1.2.2.1 + (b2.2.2.1 <<< (wc * (n1 * 8192))) else 0,
     b1.2.2.2.1 + b2.2.2.2.1,
     b1.2.2.2.2 + b2.2.2.2.2 + (n1 * R) * b2.2.2.2.1)
  else (false, 0, 0, 0, 0)

theorem mergeSieveResT_valid {wf wc : ℕ} {wantCoarse : Bool} {sr n1 n2 : ℕ}
    {b1 b2 : Bool × ℕ × ℕ × ℕ × ℕ}
    (h1 : SieveSegValidT wf wc wantCoarse sr n1 b1) (h2 : SieveSegValidT wf wc wantCoarse (sr + n1) n2 b2) :
    SieveSegValidT wf wc wantCoarse sr (n1 + n2) (mergeSieveResT wf wc b1 b2 n1 wantCoarse) := by
  obtain ⟨ok1, f1, c1, p1, q1, ltf1, ltc1, le1⟩ := h1
  obtain ⟨ok2, f2, c2, p2, q2, ltf2, ltc2, le2⟩ := h2
  unfold mergeSieveResT
  rw [ok1, ok2]
  simp only [Bool.and_self, ↓reduceIte]
  have hlenR : (n1 + n2) * R = n1 * R + n2 * R := Nat.add_mul _ _ _
  have hlenC : (n1 + n2) * 8192 = n1 * 8192 + n2 * 8192 := Nat.add_mul _ _ _
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f1, f2, hlenR]
    exact word_shl_concatT wf (n1 * R) (n2 * R) _ _ _ (fun _ _ => rfl)
      (fun j _ => congrArg (fk 1) (by ring))
  · intro hw
    simp only [hw, ↓reduceIte]
    rw [c1 hw, c2 hw, hlenC]
    exact word_shl_concatT wc (n1 * 8192) (n2 * 8192) _ _ _ (fun _ _ => rfl)
      (fun j _ => congrArg (gk 1) (by ring))
  · rw [p1, p2, hlenR, Finset.sum_range_add]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun j _ => congrArg (fk 1) (by ring)))
  · rw [q1, q2, p2, hlenR]
    have hsc := (M847f.Stage2.pq_shift_combine (fun i => fk 1 (sr * R + i)) (n1 * R) (n2 * R)).2
    rw [hsc]
    have hq2' : ∑ j ∈ range (n2 * R), j * fk 1 ((sr + n1) * R + j) =
        ∑ j ∈ range (n2 * R), j * fk 1 (sr * R + (n1 * R + j)) :=
      Finset.sum_congr rfl (fun j _ => congrArg (fun x => j * fk 1 x) (by ring))
    have hp2' : ∑ j ∈ range (n2 * R), fk 1 ((sr + n1) * R + j) =
        ∑ j ∈ range (n2 * R), fk 1 (sr * R + (n1 * R + j)) :=
      Finset.sum_congr rfl (fun j _ => congrArg (fk 1) (by ring))
    rw [hq2', hp2']
  · intro i hi
    by_cases hil : i < n1 * R
    · exact ltf1 i hil
    · have hi2 : i - n1 * R < n2 * R := by omega
      have h := ltf2 (i - n1 * R) hi2
      rwa [show (sr + n1) * R + (i - n1 * R) = sr * R + i by rw [Nat.add_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hil)]] at h
  · intro hw i hi
    by_cases hil : i < n1 * 8192
    · exact ltc1 hw i hil
    · have hi2 : i - n1 * 8192 < n2 * 8192 := by omega
      have h := ltc2 hw (i - n1 * 8192) hi2
      rwa [show (sr + n1) * 8192 + (i - n1 * 8192) = sr * 8192 + i by rw [Nat.add_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hil)]] at h
  · intro i hi
    by_cases hil : i < n1 * R
    · exact le1 i hil
    · have hi2 : i - n1 * R < n2 * R := by omega
      have h := le2 (i - n1 * R) hi2
      rwa [show (sr + n1) * R + (i - n1 * R) = sr * R + i by rw [Nat.add_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hil)]] at h

theorem mergeSieveResT_valid_eq {wf wc : ℕ} {wantCoarse : Bool} {sr n1 sr2 n2 tot : ℕ}
    {b1 b2 : Bool × ℕ × ℕ × ℕ × ℕ}
    (hsr : sr + n1 = sr2) (htot : n1 + n2 = tot)
    (h1 : SieveSegValidT wf wc wantCoarse sr n1 b1) (h2 : SieveSegValidT wf wc wantCoarse sr2 n2 b2) :
    SieveSegValidT wf wc wantCoarse sr tot (mergeSieveResT wf wc b1 b2 n1 wantCoarse) := by
  subst hsr; subst htot; exact mergeSieveResT_valid h1 h2



def mask48Of (ones96 : ℕ) : ℕ := ones96 * (((1 : ℕ) <<< 48) - 1)

theorem mask48Of_eq {ones96 : ℕ} (h : ones96 = word (2 ^ 96) R (fun _ => 1)) :
    mask48Of ones96 = word (2 ^ 96) R (fun _ => 2 ^ 48 - 1) := by
  unfold mask48Of
  rw [h, Nat.one_shiftLeft, M847f.BaseSieve.word_mul_right]
  apply M847f.BaseSieve.word_congr; intro _ _; simp

def bad23Of (ctx : M847f.SievePipeline.SieveCtx) (lo : ℕ) : ℕ :=
  let r := M847f.BaseSieve.rem96 ctx.mask35 lo
  let sh := M847f.BaseSieve.shiftByRem ctx.ones96
  sh 1 (r 2 549755813888) ctx.p2 ||| sh 2 (r 3 366503875926) ctx.p3

theorem bad23Of_bit (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    (lo : ℕ → ℕ) (hlo : ∀ t < R, lo t < 18000000000) :
    ∀ i < R, ∀ j < 48,
      (bad23Of ctx (word (2 ^ 96) R lo)).testBit (96 * i + j) =
        (decide ((lo i + j) % 2 = 0) || decide ((lo i + j) % 3 = 0)) := by
  obtain ⟨_, _, hones, _, hm35, _, _, _, _, hp2, hp3, _⟩ := hctx
  intro i hi j hj
  unfold bad23Of; dsimp only
  rw [Nat.testBit_or, hones, hm35, hp2, hp3,
    M847f.BaseSieve.rem96_spec (by decide) (by decide) (by decide) (by decide) lo hlo,
    M847f.BaseSieve.rem96_spec (by decide) (by decide) (by decide) (by decide) lo hlo,
    M847f.BaseSieve.shiftByRem_pat (by decide) (by decide) (by decide) (by decide) lo i hi j hj,
    M847f.BaseSieve.shiftByRem_pat (by decide) (by decide) (by decide) (by decide) lo i hi j hj]

def live48FullWith23 (ctx : M847f.SievePipeline.SieveCtx) (mask48 bad23 lo : ℕ) : ℕ :=
  let r := M847f.BaseSieve.rem96 ctx.mask35 lo
  let sh := M847f.BaseSieve.shiftByRem ctx.ones96
  let bad := bad23 |||
    sh 3 (r 5 219902325556) ctx.p5 |||
    sh 3 (r 7 157073089683) ctx.p7 |||
    sh 4 (r 11 99955602526) ctx.p11 |||
    sh 4 (r 13 84577817522) ctx.p13 |||
    sh 5 (r 17 64677154576) ctx.p17 |||
    sh 5 (r 19 57869033041) ctx.p19 |||
    sh 5 (r 23 47804853382) ctx.p23 |||
    sh 5 (r 29 37914194062) ctx.p29 |||
    sh 5 (r 31 35468117026) ctx.p31 |||
    sh 6 (r 37 29716530481) ctx.p37 |||
    sh 6 (r 41 26817356776) ctx.p41 |||
    sh 6 (r 43 25570037856) ctx.p43 |||
    sh 6 (r 47 23393864421) ctx.p47
  let live := mask48 ^^^ (bad &&& mask48)
  M847f.BaseSieve.pop56 ctx.m1 ctx.m2 ctx.m4 ctx.m8 ctx.mask56 live

set_option maxHeartbeats 800000 in
theorem live48FullWith23_spec (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    (mask48 bad23 : ℕ) (lo : ℕ → ℕ)
    (hmask48 : mask48 = word (2 ^ 96) R (fun _ => 2 ^ 48 - 1))
    (hb23 : ∀ i < R, ∀ j < 48,
      bad23.testBit (96 * i + j) = (decide ((lo i + j) % 2 = 0) || decide ((lo i + j) % 3 = 0)))
    (hlo : ∀ t < R, lo t < 18000000000) :
    live48FullWith23 ctx mask48 bad23 (word (2 ^ 96) R lo) =
      word (2 ^ 96) R (fun t => ((Ico (lo t) (lo t + 48)).filter (fun n => n.Coprime wheel)).card) := by
  obtain ⟨_, _, hones, _, hm35, hmask56, _, _, _, _, _, hp5, hp7, hp11, hp13, hp17, hp19, hp23, hp29, hp31, hp37, hp41, hp43, hp47, hm1, hm2, hm4, hm8, _, _, _⟩ := hctx
  unfold live48FullWith23; dsimp only
  have hbit (p bits m pat : ℕ) (hpat : pat = word (2 ^ 96) R (fun _ => M847f.BaseSieve.patMul p))
      (hp : 0 < p) (hp47 : p ≤ 47) (hb6 : bits ≤ 6) (hpb : p ≤ 2 ^ bits)
      (h1 : 2 ^ 40 ≤ p * m) (h2 : p * m < 2 ^ 40 + p) :
      ∀ i < R, ∀ j < 48,
        (M847f.BaseSieve.shiftByRem ctx.ones96 bits
          (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) p m) pat).testBit (96 * i + j) =
        decide ((lo i + j) % p = 0) := by
    rw [hones, hm35, hpat, M847f.BaseSieve.rem96_spec hp hp47 h1 h2 lo hlo]
    exact M847f.BaseSieve.shiftByRem_pat hp hp47 hb6 hpb lo
  set bad := bad23 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 3 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 5 219902325556) ctx.p5 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 3 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 7 157073089683) ctx.p7 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 4 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 11 99955602526) ctx.p11 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 4 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 13 84577817522) ctx.p13 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 17 64677154576) ctx.p17 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 19 57869033041) ctx.p19 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 23 47804853382) ctx.p23 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 29 37914194062) ctx.p29 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 5 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 31 35468117026) ctx.p31 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 6 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 37 29716530481) ctx.p37 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 6 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 41 26817356776) ctx.p41 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 6 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 43 25570037856) ctx.p43 |||
    M847f.BaseSieve.shiftByRem ctx.ones96 6 (M847f.BaseSieve.rem96 ctx.mask35 (word (2 ^ 96) R lo) 47 23393864421) ctx.p47
  have hbad_bit : ∀ i < R, ∀ j < 48, bad.testBit (96 * i + j) = !decide ((lo i + j).Coprime wheel) := by
    intro i hi j hj
    dsimp only [bad]
    simp only [Nat.testBit_or, hb23 i hi j hj,
      hbit 5 3 219902325556 ctx.p5 hp5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 7 3 157073089683 ctx.p7 hp7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 11 4 99955602526 ctx.p11 hp11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 13 4 84577817522 ctx.p13 hp13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 17 5 64677154576 ctx.p17 hp17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 19 5 57869033041 ctx.p19 hp19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 23 5 47804853382 ctx.p23 hp23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 29 5 37914194062 ctx.p29 hp29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 31 5 35468117026 ctx.p31 hp31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 37 6 29716530481 ctx.p37 hp37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 41 6 26817356776 ctx.p41 hp41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 43 6 25570037856 ctx.p43 hp43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj,
      hbit 47 6 23393864421 ctx.p47 hp47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i hi j hj]
    have hdeM : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (!decide (P ∧ Q)) = ((!decide P) || (!decide Q)) := by
      intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    have hnot : ∀ (P : Prop) [Decidable P], (!decide (¬ P)) = decide P := by
      intro P _; by_cases hP : P <;> simp [hP]
    have hdec : decide ((lo i + j).Coprime wheel) =
        decide ((lo i + j) % 2 ≠ 0 ∧ (lo i + j) % 3 ≠ 0 ∧ (lo i + j) % 5 ≠ 0 ∧ (lo i + j) % 7 ≠ 0 ∧
          (lo i + j) % 11 ≠ 0 ∧ (lo i + j) % 13 ≠ 0 ∧ (lo i + j) % 17 ≠ 0 ∧ (lo i + j) % 19 ≠ 0 ∧
          (lo i + j) % 23 ≠ 0 ∧ (lo i + j) % 29 ≠ 0 ∧ (lo i + j) % 31 ≠ 0 ∧ (lo i + j) % 37 ≠ 0 ∧
          (lo i + j) % 41 ≠ 0 ∧ (lo i + j) % 43 ≠ 0 ∧ (lo i + j) % 47 ≠ 0) :=
      decide_eq_decide.mpr (M847f.SievePipeline.exclude_wheel _)
    rw [hdec]
    simp only [hdeM, hnot, Bool.or_assoc]
  let liveFn : ℕ → ℕ := fun t =>
    word (2 ^ 1) 48 (fun j => if (lo t + j).Coprime wheel then 1 else 0)
  have hlive_lt48 : ∀ t < R, liveFn t < 2 ^ 48 := fun t _ => by
    have h := M847f.BaseSieve.word_bound (2 ^ 1) 48
      (fun j => if (lo t + j).Coprime wheel then 1 else 0) (fun _ _ => by split_ifs <;> decide)
    rw [← pow_mul, Nat.one_mul] at h; exact h
  have hlive_lt56 : ∀ t < R, liveFn t < 2 ^ 56 := fun t ht => lt_trans (hlive_lt48 t ht) (by decide)
  have hlive_bit : ∀ t < R, ∀ j, (liveFn t).testBit j = (decide (j < 48) && decide ((lo t + j).Coprime wheel)) := by
    intro t _ j
    by_cases hj48 : j < 48
    · have htb := M847f.BaseSieve.word_testBit (w := 1) (n := 48) (i := j) (j := 0)
        (fun k => if (lo t + k).Coprime wheel then 1 else 0) (fun _ _ => by split_ifs <;> decide) hj48 (by decide)
      simp only [Nat.one_mul, Nat.add_zero] at htb
      rw [htb]
      by_cases h3 : (lo t + j).Coprime wheel
      · rw [ite_eq_left h3, decide_eq_true hj48, decide_eq_true h3]; decide
      · rw [ite_eq_right h3, decide_eq_true hj48, decide_eq_false h3]; decide
    · have hhb := M847f.BaseSieve.high_bit (w := 1) (n := 48) (t := j)
        (fun k => if (lo t + k).Coprime wheel then 1 else 0) (fun _ _ => by split_ifs <;> decide) (by omega)
      rw [hhb]; simp [hj48]
  have hlive_eq : mask48 ^^^ (bad &&& mask48) = word (2 ^ 96) R liveFn := by
    rw [hmask48]
    apply M847f.BaseSieve.word_eq_of_testBit (by decide) liveFn (fun t ht => lt_trans (hlive_lt56 t ht) (by decide))
    · intro i hi j hj
      rw [Nat.testBit_xor, Nat.testBit_and,
        M847f.BaseSieve.word_testBit _ (fun _ _ => by decide) hi hj,
        Nat.testBit_two_pow_sub_one, hlive_bit i hi j]
      by_cases hj48 : j < 48
      · rw [hbad_bit i hi j hj48]; cases decide ((lo i + j).Coprime wheel) <;> simp [hj48]
      · simp [hj48]
    · intro u hu
      rw [Nat.testBit_xor, Nat.testBit_and, M847f.BaseSieve.high_bit _ (fun _ _ => by decide) hu]; simp
  rw [hlive_eq, hm1, hm2, hm4, hm8, hmask56, M847f.BaseSieve.pop56_spec liveFn hlive_lt56]
  apply M847f.BaseSieve.word_congr; intro t ht
  rw [M847f.SievePipeline.card_Ico_eq_range_filter (lo t) 48 (by decide)]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, htb⟩; rw [hlive_bit t ht j] at htb; exact ⟨hj, by simpa using htb⟩
  · rintro ⟨hj, htb⟩; refine ⟨hj, ?_⟩; rw [hlive_bit t ht j]; simpa using htb

def slicesFastGo (ctx : M847f.SievePipeline.SieveCtx) (mask48 b23 lo j0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => slicesFastGo ctx mask48 b23 lo j0 m +
      live48FullWith23 ctx mask48 b23 (lo + ctx.ones96 * (48 * (j0 + m)))

theorem slicesFastGo_spec (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    (mask48 : ℕ) (hmask48 : mask48 = word (2 ^ 96) R (fun _ => 2 ^ 48 - 1))
    (lo : ℕ → ℕ) (j0 m : ℕ) (hlo : ∀ t < R, lo t + 48 * (j0 + m) < 18000000000) :
    slicesFastGo ctx mask48 (bad23Of ctx (word (2 ^ 96) R lo)) (word (2 ^ 96) R lo) j0 m =
      word (2 ^ 96) R (fun t =>
        ((Ico (lo t + 48 * j0) (lo t + 48 * (j0 + m))).filter (fun n => n.Coprime wheel)).card) := by
  have hones := hctx.2.2.1
  have hb23_0 := bad23Of_bit ctx hctx lo (fun t ht => by have := hlo t ht; omega)
  induction m with
  | zero => simp [slicesFastGo, word]
  | succ m ih =>
    unfold slicesFastGo
    have hlo_m : ∀ t < R, lo t + 48 * (j0 + m) < 18000000000 := fun t ht => by have := hlo t ht; omega
    rw [ih hlo_m]
    have hoff : word (2 ^ 96) R lo + ctx.ones96 * (48 * (j0 + m)) =
        word (2 ^ 96) R (fun t => lo t + 48 * (j0 + m)) := by
      rw [hones, M847f.BaseSieve.word_mul_right, M847f.Stage1.word_add]
      apply M847f.BaseSieve.word_congr; intro t _; simp
    have hb23_m : ∀ i < R, ∀ j < 48,
        (bad23Of ctx (word (2 ^ 96) R lo)).testBit (96 * i + j) =
          (decide ((lo i + 48 * (j0 + m) + j) % 2 = 0) || decide ((lo i + 48 * (j0 + m) + j) % 3 = 0)) := by
      intro i hi j hj
      rw [hb23_0 i hi j hj]
      have h2 : (lo i + 48 * (j0 + m) + j) % 2 = (lo i + j) % 2 := by omega
      have h3 : (lo i + 48 * (j0 + m) + j) % 3 = (lo i + j) % 3 := by omega
      rw [h2, h3]
    rw [hoff, live48FullWith23_spec ctx hctx mask48 _ _ hmask48 hb23_m hlo_m, M847f.Stage1.word_add]
    apply M847f.BaseSieve.word_congr; intro t _
    have hadd := M847f.SievePipeline.card_Ico_rough_add (lo t + 48 * j0) (48 * m) 48
    have e1 : lo t + 48 * j0 + (48 * m + 48) = lo t + 48 * (j0 + (m + 1)) := by ring
    have e2 : lo t + 48 * j0 + 48 * m = lo t + 48 * (j0 + m) := by ring
    rw [e1, e2] at hadd
    exact hadd.symm

abbrev rowLoFn (k t : ℕ) : ℕ := M847f.MicroBins.prevEdge (k * R + t) + 1
abbrev rowWFn (k t : ℕ) : ℕ := M847f.MicroBins.edgeClamped (k * R + t) - M847f.MicroBins.prevEdge (k * R + t)

def rowLoW (ctx : M847f.SievePipeline.SieveCtx) (k : ℕ) : ℕ × ℕ :=
  let a := M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69
  let rawEdges := ((a * ctx.rowPoly96) >>> 61) &&& ctx.mask35
  let curEdges := M847f.BaseSieve.min96 ctx.guard96 ctx.ones96 rawEdges ctx.valB
  let prev0 := if k = 0 then 52 else min (M847f.MicroAnchor.edge (r0 + k - 1) (R - 1)) B
  let prevEdges := prev0 + ((curEdges <<< 96) % ctx.cap96)
  (prevEdges + ctx.ones96, curEdges - prevEdges)

theorem rowLoW_spec (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {k : ℕ} (hk : k < nRows) :
    rowLoW ctx k = (word (2 ^ 96) R (rowLoFn k), word (2 ^ 96) R (rowWFn k)) ∧
    (∀ t < R, rowLoFn k t + 1536 < 18000000000) ∧
    (∀ t < R, rowWFn k t < 2 ^ 95) ∧
    (∀ t < R, ((Ico (rowLoFn k t) (rowLoFn k t + rowWFn k t)).filter (fun n => n.Coprime wheel)).card =
      fk 1 (k * R + t)) := by
  have hpoly_eq := hctx.1
  have hcap_eq := hctx.2.1
  have hones := hctx.2.2.1
  have hguard := hctx.2.2.2.1
  have hm35 := hctx.2.2.2.2.1
  have hvB := hctx.2.2.2.2.2.2.2.2.1
  have hrk : r0 + k ≤ 8342 := by dsimp [r0, nRows] at *; omega
  have hA_lt : M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69 < 2 ^ 61 :=
    M847f.MicroAnchor.rowAnchor_shr69_lt hrk
  have hprod_lt : ∀ t < R, (M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69) * M847f.MicroAnchor.poly3 (t + 1) < 2 ^ 96 := by
    intro t ht
    have hp := M847f.MicroAnchor.poly3_lt (t + 1) (by omega)
    have h96 : 2 ^ 61 * 2 ^ 35 = 2 ^ 96 := by decide
    nlinarith
  set rawEdges := (((M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69) * ctx.rowPoly96) >>> 61) &&& ctx.mask35
  set curEdges := M847f.BaseSieve.min96 ctx.guard96 ctx.ones96 rawEdges ctx.valB
  set prev0 := if k = 0 then 52 else min (M847f.MicroAnchor.edge (r0 + k - 1) (R - 1)) B
  set prevEdges := prev0 + ((curEdges <<< 96) % ctx.cap96)
  set lo := prevEdges + ctx.ones96
  set w := curEdges - prevEdges
  have hraw_eq : rawEdges = word (2 ^ 96) R (fun t => M847f.MicroBins.rawEdge (k * R + t)) := by
    dsimp only [rawEdges]
    rw [hpoly_eq, hm35, M847f.Stage1.word_mul_left,
      M847f.BaseSieve.word_shr_and (w := 96) (s := 61) (k := 35) (by decide) (by decide) _ hprod_lt]
    apply M847f.BaseSieve.word_congr; intro t ht
    have hshr_lt : ((M847f.MicroAnchor.rowAnchor (r0 + k) >>> 69) * M847f.MicroAnchor.poly3 (t + 1)) >>> 61 < 2 ^ 35 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 61)).mpr
        (by rw [show 2 ^ 35 * 2 ^ 61 = 2 ^ 96 by decide]; exact hprod_lt t ht)
    rw [Nat.mod_eq_of_lt hshr_lt]
    unfold M847f.MicroBins.rawEdge M847f.MicroAnchor.edge
    have hd : (k * R + t) / R = k := by rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt ht, Nat.add_zero]
    have hm : (k * R + t) % R = t := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    rw [hd, hm]
  have hraw_lt : ∀ t < R, M847f.MicroBins.rawEdge (k * R + t) < 2 ^ 95 := by
    intro t ht
    unfold M847f.MicroBins.rawEdge M847f.MicroAnchor.edge
    have hd : (k * R + t) / R = k := by rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt ht, Nat.add_zero]
    have hm : (k * R + t) % R = t := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    rw [hd, hm, Nat.shiftRight_eq_div_pow]
    exact lt_trans ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 61)).mpr (by rw [show 2 ^ 35 * 2 ^ 61 = 2 ^ 96 by decide]; exact hprod_lt t ht)) (by decide)
  have hcur_eq : curEdges = word (2 ^ 96) R (fun t => M847f.MicroBins.edgeClamped (k * R + t)) := by
    dsimp only [curEdges]
    rw [hguard, hones, hraw_eq, hvB]
    exact M847f.BaseSieve.min96_spec _ _ hraw_lt (fun _ _ => by decide)
  have hprev0_eq : prev0 = M847f.MicroBins.prevEdge (k * R) := by
    dsimp only [prev0]
    unfold M847f.MicroBins.prevEdge
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, show k * R = 0 by rw [hk0, Nat.zero_mul], ite_eq_left rfl]
    · have hkR : k * R ≠ 0 := Nat.mul_ne_zero hk0 (by decide)
      rw [ite_eq_right hk0, ite_eq_right hkR]
      unfold M847f.MicroBins.edgeClamped M847f.MicroBins.rawEdge
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hR1 : 1 ≤ R := by decide
      have hsub : k * R - 1 = (k - 1) * R + (R - 1) := by
        have h1 : k * R = (k - 1) * R + R := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.add_mul, Nat.one_mul]
        rw [h1, Nat.add_sub_assoc hR1]
      have hd : (k * R - 1) / R = k - 1 := by
        rw [hsub, Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide : R - 1 < R), Nat.add_zero]
      have hm : (k * R - 1) % R = R - 1 := by
        rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide : R - 1 < R)]
      rw [hd, hm]
      exact congrArg (fun x => min (M847f.MicroAnchor.edge x (R - 1)) B) (by omega)
  have hcur_lt96 : ∀ t < R, M847f.MicroBins.edgeClamped (k * R + t) < 2 ^ 96 := fun _ _ =>
    lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
  have hple : ∀ t < R, M847f.MicroBins.prevEdge (k * R + t) ≤ M847f.MicroBins.edgeClamped (k * R + t) :=
    fun t ht => M847f.MicroBins.prevEdge_le_edgeClamped (by
      have h1 : (k + 1) * R ≤ nRows * R := Nat.mul_le_mul_right R (by omega)
      rw [Nat.succ_mul] at h1; dsimp only [lenB]; omega)
  have hprev_eq : prevEdges = word (2 ^ 96) R (fun t => M847f.MicroBins.prevEdge (k * R + t)) := by
    dsimp only [prevEdges]
    rw [hcur_eq, hcap_eq, M847f.Stage1.word_shift_insert (w := 96) (n := R) (by decide) prev0 _ hcur_lt96]
    apply M847f.BaseSieve.word_congr; intro t _
    cases t with
    | zero => rw [ite_eq_left rfl, Nat.add_zero]; exact hprev0_eq
    | succ t' =>
      have hnz : k * R + (t' + 1) ≠ 0 := by omega
      have hnz' : t' + 1 ≠ 0 := Nat.succ_ne_zero t'
      unfold M847f.MicroBins.prevEdge
      rw [ite_eq_right hnz', ite_eq_right hnz]
      exact congrArg M847f.MicroBins.edgeClamped (by omega)
  have hlo_eq : lo = word (2 ^ 96) R (rowLoFn k) := by
    dsimp only [lo]; rw [hprev_eq, hones]; exact M847f.Stage1.word_add _ _ _ _
  have hw_eq : w = word (2 ^ 96) R (rowWFn k) := by
    dsimp only [w]; rw [hcur_eq, hprev_eq]; exact M847f.Stage1.word_sub _ _ _ _ hple
  have hrow_pair : rowLoW ctx k = (lo, w) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrow_pair, hlo_eq, hw_eq]
  · intro t ht
    have h1 := hple t ht
    have h2 : M847f.MicroBins.edgeClamped (k * R + t) ≤ B := Nat.min_le_right _ _
    dsimp only [rowLoFn, B] at h2 ⊢; omega
  · intro t _
    have h2 : M847f.MicroBins.edgeClamped (k * R + t) ≤ B := Nat.min_le_right _ _
    dsimp only [rowWFn, B] at h2 ⊢; omega
  · intro t ht
    exact (fk_one_eq_Ico (by
      have h1 : (k + 1) * R ≤ nRows * R := Nat.mul_le_mul_right R (by omega)
      rw [Nat.succ_mul] at h1; dsimp only [lenB]; omega)).symm

def sieveFullChunk (ctx : M847f.SievePipeline.SieveCtx) (mask48 : ℕ) (cm12 : List ℕ)
    (k j0 m : ℕ) : ℕ × ℕ × ℕ :=
  let (lo, _) := rowLoW ctx k
  let b23 := bad23Of ctx lo
  let cnt := slicesFastGo ctx mask48 b23 lo j0 m
  let b96 := ((1 : ℕ) <<< 96) - 1
  let pq := cnt % (b96 * b96)
  let fine := M847f.BaseSieve.compactLoop 12 96 15 0 cm12 cnt
  (fine, pq % b96, pq / b96)

def RowSliceValid (k j0 j1 : ℕ) (v : ℕ × ℕ × ℕ) : Prop :=
  let c : ℕ → ℕ := fun t =>
    ((Ico (rowLoFn k t + 48 * j0) (rowLoFn k t + 48 * j1)).filter (fun n => n.Coprime wheel)).card
  j0 ≤ j1 ∧ j1 ≤ 32 ∧
  v.1 = word (2 ^ 12) R c ∧
  v.2.1 = ∑ t ∈ range R, c t ∧
  v.2.2 = ∑ t ∈ range R, t * c t

theorem sieveFullChunk_spec (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {mask48 : ℕ} {cm12 : List ℕ}
    (hmask48 : mask48 = word (2 ^ 96) R (fun _ => 2 ^ 48 - 1))
    (hcm12 : cm12 = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask 12 96 15 15)
    {k j0 m : ℕ} (hk : k < nRows) (hjm : j0 + m ≤ 32) :
    RowSliceValid k j0 (j0 + m) (sieveFullChunk ctx mask48 cm12 k j0 m) := by
  obtain ⟨hlw, hlo_bd, _, _⟩ := rowLoW_spec ctx hctx hk
  unfold sieveFullChunk; rw [hlw]; dsimp only
  have hcnt := slicesFastGo_spec ctx hctx mask48 hmask48 (rowLoFn k) j0 m
    (fun t ht => by have := hlo_bd t ht; omega)
  let c : ℕ → ℕ := fun t =>
    ((Ico (rowLoFn k t + 48 * j0) (rowLoFn k t + 48 * (j0 + m))).filter (fun n => n.Coprime wheel)).card
  have hc_le : ∀ t < R, c t ≤ 1536 := fun t _ => by
    dsimp [c]
    calc ((Ico _ _).filter _).card ≤ (Ico _ _).card := Finset.card_filter_le _ _
      _ = 48 * m := by rw [Nat.card_Ico]; omega
      _ ≤ 1536 := by omega
  have hc_lt12 : ∀ t < R, c t < 2 ^ 12 := fun t ht => lt_of_le_of_lt (hc_le t ht) (by decide)
  have hcomp := M847f.Stage1.compactLoop_spec M847f.BaseSieve.compactMask M847f.BaseSieve.compactLoop
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (fun hWout' hW' hk' f' hf' => M847f.BaseSieve.compactStep_spec hWout' hW' hk' f' hf')
    (Wout := 12) (W := 96) (D := 15) (by decide) (by decide) c hc_lt12
  rw [show (2 : ℕ) ^ 15 = R by decide] at hcomp
  have hPQ := M847f.Stage1.exactPQ96_row (fun hb f hP hQ => exactPQ_any hb f hP hQ) c hc_le
  dsimp only at hPQ
  refine ⟨by omega, hjm, ?_, ?_, ?_⟩
  · rw [hcm12, hcnt]; exact hcomp
  · rw [hcnt]; simpa only [Nat.one_shiftLeft] using hPQ.1
  · rw [hcnt]; simpa only [Nat.one_shiftLeft] using hPQ.2

theorem rowSlice_add {k j0 j1 j2 : ℕ} {v1 v2 : ℕ × ℕ × ℕ}
    (h1 : RowSliceValid k j0 j1 v1) (h2 : RowSliceValid k j1 j2 v2) :
    RowSliceValid k j0 j2 (v1.1 + v2.1, v1.2.1 + v2.2.1, v1.2.2 + v2.2.2) := by
  obtain ⟨h01, _, hf1, hp1, hq1⟩ := h1
  obtain ⟨h12, h232, hf2, hp2, hq2⟩ := h2
  have hadd_pt : ∀ t,
      ((Ico (rowLoFn k t + 48 * j0) (rowLoFn k t + 48 * j1)).filter (fun n => n.Coprime wheel)).card +
      ((Ico (rowLoFn k t + 48 * j1) (rowLoFn k t + 48 * j2)).filter (fun n => n.Coprime wheel)).card =
      ((Ico (rowLoFn k t + 48 * j0) (rowLoFn k t + 48 * j2)).filter (fun n => n.Coprime wheel)).card := by
    intro t
    have h := M847f.SievePipeline.card_Ico_rough_add (rowLoFn k t + 48 * j0) (48 * (j1 - j0)) (48 * (j2 - j1))
    have e1 : rowLoFn k t + 48 * j0 + (48 * (j1 - j0) + 48 * (j2 - j1)) = rowLoFn k t + 48 * j2 := by omega
    have e2 : rowLoFn k t + 48 * j0 + 48 * (j1 - j0) = rowLoFn k t + 48 * j1 := by omega
    have e3 : rowLoFn k t + 48 * j1 + 48 * (j2 - j1) = rowLoFn k t + 48 * j2 := by omega
    rw [e1, e2, e3] at h
    exact h.symm
  refine ⟨by omega, h232, ?_, ?_, ?_⟩
  · dsimp only; rw [hf1, hf2, M847f.Stage1.word_add]
    exact M847f.BaseSieve.word_congr (fun t _ => hadd_pt t)
  · dsimp only; rw [hp1, hp2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => hadd_pt t)
  · dsimp only; rw [hq1, hq2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => by rw [← Nat.mul_add, hadd_pt t])

def tailCnt (ctx : M847f.SievePipeline.SieveCtx) (lo w fullCnt : ℕ) : Bool × ℕ :=
  let off := ctx.ones96 * (48 * fullCnt)
  if ((ctx.guard96 + w - off) &&& ctx.guard96 == ctx.guard96) then
    let wRem := w - off
    let loTail := lo + off
    if ((ctx.guard96 + ctx.ones96 * 48 - wRem) &&& ctx.guard96 == ctx.guard96) then
      (true, live48Slice96 ctx loTail wRem)
    else if ((ctx.guard96 + ctx.ones96 * 96 - wRem) &&& ctx.guard96 == ctx.guard96) then
      let w0 := M847f.BaseSieve.min96 ctx.guard96 ctx.ones96 wRem ctx.val48
      let w1 := wRem - w0
      (true, live48Slice96 ctx loTail w0 + live48Slice96 ctx (loTail + ctx.val48) w1)
    else (false, 0)
  else (false, 0)

def sieveTailRow (ctx : M847f.SievePipeline.SieveCtx) (cm12 : List ℕ) (k fullCnt : ℕ) :
    Bool × ℕ × ℕ × ℕ :=
  let (lo, w) := rowLoW ctx k
  let (ok, cnt) := tailCnt ctx lo w fullCnt
  if ok then
    let b96 := ((1 : ℕ) <<< 96) - 1
    let pq := cnt % (b96 * b96)
    let fine := M847f.BaseSieve.compactLoop 12 96 15 0 cm12 cnt
    (true, fine, pq % b96, pq / b96)
  else (false, 0, 0, 0)

def RowTailValid (k fullCnt : ℕ) (v : Bool × ℕ × ℕ × ℕ) : Prop :=
  let c : ℕ → ℕ := fun t =>
    ((Ico (rowLoFn k t + 48 * fullCnt) (rowLoFn k t + rowWFn k t)).filter (fun n => n.Coprime wheel)).card
  v.1 = true ∧
  (∀ t < R, 48 * fullCnt ≤ rowWFn k t ∧ rowWFn k t ≤ 48 * fullCnt + 96) ∧
  v.2.1 = word (2 ^ 12) R c ∧
  v.2.2.1 = ∑ t ∈ range R, c t ∧
  v.2.2.2 = ∑ t ∈ range R, t * c t

private theorem tailCnt_h96_aux (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    (loTailFn wRemFn : ℕ → ℕ)
    (hlo : ∀ t < R, loTailFn t + 48 < 18000000000)
    (hw96 : ∀ t < R, wRemFn t ≤ 96) :
    live48Slice96 ctx (word (2 ^ 96) R loTailFn)
        (M847f.BaseSieve.min96 ctx.guard96 ctx.ones96 (word (2 ^ 96) R wRemFn) ctx.val48) +
      live48Slice96 ctx (word (2 ^ 96) R loTailFn + ctx.val48)
        (word (2 ^ 96) R wRemFn - M847f.BaseSieve.min96 ctx.guard96 ctx.ones96 (word (2 ^ 96) R wRemFn) ctx.val48) =
      word (2 ^ 96) R (fun t =>
        ((Ico (loTailFn t) (loTailFn t + wRemFn t)).filter (fun n => n.Coprime wheel)).card) := by
  have hones := hctx.2.2.1
  have hguard := hctx.2.2.2.1
  have hv48 := hctx.2.2.2.2.2.2.2.1
  have hwRem_lt95 : ∀ t < R, wRemFn t < 2 ^ 95 := fun t ht => lt_of_le_of_lt (hw96 t ht) (by decide)
  let w0Fn : ℕ → ℕ := fun t => min (wRemFn t) 48
  let w1Fn : ℕ → ℕ := fun t => wRemFn t - w0Fn t
  have hw0_eq : M847f.BaseSieve.min96 ctx.guard96 ctx.ones96 (word (2 ^ 96) R wRemFn) ctx.val48 =
      word (2 ^ 96) R w0Fn := by
    rw [hguard, hones, hv48]
    exact M847f.BaseSieve.min96_spec wRemFn (fun _ => 48) hwRem_lt95 (fun _ _ => by decide)
  have hw1_eq : word (2 ^ 96) R wRemFn - word (2 ^ 96) R w0Fn = word (2 ^ 96) R w1Fn :=
    M847f.Stage1.word_sub (2 ^ 96) R wRemFn w0Fn (fun _ _ => Nat.min_le_left _ _)
  have hlo1_eq : word (2 ^ 96) R loTailFn + ctx.val48 = word (2 ^ 96) R (fun t => loTailFn t + 48) := by
    rw [hv48]; exact M847f.Stage1.word_add (2 ^ 96) R loTailFn (fun _ => 48)
  rw [hw0_eq, hw1_eq, hlo1_eq,
    live48Slice96_spec ctx hctx loTailFn w0Fn (fun t ht => by have := hlo t ht; omega)
      (fun _ _ => Nat.min_le_right _ _),
    live48Slice96_spec ctx hctx (fun t => loTailFn t + 48) w1Fn (fun t ht => hlo t ht)
      (fun t ht => by have := hw96 t ht; dsimp [w1Fn, w0Fn]; omega),
    M847f.Stage1.word_add]
  apply M847f.BaseSieve.word_congr; intro t ht
  by_cases hlt : wRemFn t ≤ 48
  · have e0 : w0Fn t = wRemFn t := Nat.min_eq_left hlt
    have e1 : w1Fn t = 0 := by dsimp [w1Fn]; omega
    rw [e0, e1, Nat.add_zero, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.add_zero]
  · have e0 : w0Fn t = 48 := Nat.min_eq_right (by omega)
    rw [e0]
    have hadd := M847f.SievePipeline.card_Ico_rough_add (loTailFn t) 48 (w1Fn t)
    have heq : 48 + w1Fn t = wRemFn t := by dsimp [w1Fn, w0Fn]; omega
    rw [heq] at hadd
    exact hadd.symm

private theorem tailCnt_h96_eq (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {loTail wRem : ℕ} {loTailFn wRemFn : ℕ → ℕ}
    (hloTail_eq : loTail = word (2 ^ 96) R loTailFn)
    (hwRem_eq : wRem = word (2 ^ 96) R wRemFn)
    (hlo : ∀ t < R, loTailFn t + 48 < 18000000000)
    (hw96 : ∀ t < R, wRemFn t ≤ 96) :
    (let w0 := M847f.BaseSieve.min96 ctx.guard96 ctx.ones96 wRem ctx.val48
     let w1 := wRem - w0
     live48Slice96 ctx loTail w0 + live48Slice96 ctx (loTail + ctx.val48) w1) =
      word (2 ^ 96) R (fun t =>
        ((Ico (loTailFn t) (loTailFn t + wRemFn t)).filter (fun n => n.Coprime wheel)).card) := by
  have h := tailCnt_h96_aux ctx hctx loTailFn wRemFn hlo hw96
  rw [← hloTail_eq, ← hwRem_eq] at h
  exact h

private theorem tailCnt_spec (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {k fullCnt lo w cnt : ℕ} (hk : k < nRows) (hfc : fullCnt ≤ 30)
    (hlo_eq : lo = word (2 ^ 96) R (rowLoFn k))
    (hw_eq : w = word (2 ^ 96) R (rowWFn k))
    (htc : tailCnt ctx lo w fullCnt = (true, cnt)) :
    let c : ℕ → ℕ := fun t =>
      ((Ico (rowLoFn k t + 48 * fullCnt) (rowLoFn k t + rowWFn k t)).filter (fun n => n.Coprime wheel)).card
    cnt = word (2 ^ 96) R c ∧
    (∀ t < R, 48 * fullCnt ≤ rowWFn k t ∧ rowWFn k t ≤ 48 * fullCnt + 96) := by
  have hones := hctx.2.2.1
  have hguard := hctx.2.2.2.1
  have hv48 := hctx.2.2.2.2.2.2.2.1
  obtain ⟨_, hlo_bd, hw_lt95, _⟩ := rowLoW_spec ctx hctx hk
  unfold tailCnt at htc
  set off := ctx.ones96 * (48 * fullCnt)
  have hoff_eq : off = word (2 ^ 96) R (fun _ => 48 * fullCnt) := by
    dsimp only [off]; rw [hones, M847f.BaseSieve.word_mul_right]
    apply M847f.BaseSieve.word_congr; intro _ _; simp
  by_cases hge : ((ctx.guard96 + w - off) &&& ctx.guard96 == ctx.guard96) = true
  · rw [ite_eq_left hge] at htc
    have h48le : ∀ t < R, 48 * fullCnt ≤ rowWFn k t := by
      rw [beq_iff_eq, hguard, hw_eq, hoff_eq] at hge
      exact M847f.PackedRank.all_le 95 R (2 ^ 96) rfl (fun _ => 48 * fullCnt) (rowWFn k)
        (fun _ _ => by omega) hw_lt95 hge
    set wRem := w - off
    set loTail := lo + off
    let wRemFn : ℕ → ℕ := fun t => rowWFn k t - 48 * fullCnt
    let loTailFn : ℕ → ℕ := fun t => rowLoFn k t + 48 * fullCnt
    have hwRem_eq : wRem = word (2 ^ 96) R wRemFn := by
      dsimp only [wRem]; rw [hw_eq, hoff_eq]; exact M847f.Stage1.word_sub _ _ _ _ h48le
    have hloTail_eq : loTail = word (2 ^ 96) R loTailFn := by
      dsimp only [loTail]; rw [hlo_eq, hoff_eq]; exact M847f.Stage1.word_add _ _ _ _
    have hwRem_lt95 : ∀ t < R, wRemFn t < 2 ^ 95 := fun t ht => by
      have := hw_lt95 t ht; dsimp [wRemFn]; omega
    by_cases h48 : ((ctx.guard96 + ctx.ones96 * 48 - wRem) &&& ctx.guard96 == ctx.guard96) = true
    · rw [ite_eq_left h48] at htc; simp only [Prod.mk.injEq, true_and] at htc; subst htc
      have hw48 : ∀ t < R, wRemFn t ≤ 48 := by
        rw [beq_iff_eq, hguard, hones, hwRem_eq] at h48
        have hm48 : word (2 ^ 96) R (fun _ => 1) * 48 = word (2 ^ 96) R (fun _ => 48) := by
          rw [M847f.BaseSieve.word_mul_right]
        rw [hm48] at h48
        exact M847f.PackedRank.all_le 95 R (2 ^ 96) rfl wRemFn (fun _ => 48) hwRem_lt95 (fun _ _ => by decide) h48
      refine ⟨?_, fun t ht => ⟨h48le t ht,
        le_trans (Nat.sub_le_iff_le_add'.mp (hw48 t ht)) (Nat.add_le_add_left (by decide) _)⟩⟩
      rw [hloTail_eq, hwRem_eq,
        live48Slice96_spec ctx hctx loTailFn wRemFn (fun t ht => by have := hlo_bd t ht; dsimp [loTailFn]; omega) hw48]
      apply M847f.BaseSieve.word_congr; intro t ht
      have := h48le t ht
      have heq : loTailFn t + wRemFn t = rowLoFn k t + rowWFn k t := by dsimp [loTailFn, wRemFn]; omega
      rw [heq]
    · rw [ite_eq_right h48] at htc
      by_cases h96 : ((ctx.guard96 + ctx.ones96 * 96 - wRem) &&& ctx.guard96 == ctx.guard96) = true
      · rw [ite_eq_left h96] at htc; simp only [Prod.mk.injEq, true_and] at htc; subst htc
        have hw96 : ∀ t < R, wRemFn t ≤ 96 := by
          rw [beq_iff_eq, hguard, hones, hwRem_eq] at h96
          have hm96 : word (2 ^ 96) R (fun _ => 1) * 96 = word (2 ^ 96) R (fun _ => 96) := by
            rw [M847f.BaseSieve.word_mul_right]
          rw [hm96] at h96
          exact M847f.PackedRank.all_le 95 R (2 ^ 96) rfl wRemFn (fun _ => 96) hwRem_lt95 (fun _ _ => by decide) h96
        refine ⟨?_, fun t ht => ⟨h48le t ht, Nat.sub_le_iff_le_add'.mp (hw96 t ht)⟩⟩
        refine (tailCnt_h96_eq ctx hctx hloTail_eq hwRem_eq
          (fun t ht => by have := hlo_bd t ht; dsimp [loTailFn]; omega) hw96).trans ?_
        apply M847f.BaseSieve.word_congr; intro t ht
        have := h48le t ht
        have heq : loTailFn t + wRemFn t = rowLoFn k t + rowWFn k t := by dsimp [loTailFn, wRemFn]; omega
        rw [heq]
      · rw [ite_eq_right h96] at htc; cases htc
  · rw [ite_eq_right hge] at htc; cases htc

theorem sieveTailRow_spec (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {cm12 : List ℕ} (hcm12 : cm12 = M847f.Stage1.compactMasks M847f.BaseSieve.compactMask 12 96 15 15)
    {k fullCnt : ℕ} (hk : k < nRows) (hfc : fullCnt ≤ 30)
    {v : Bool × ℕ × ℕ × ℕ} (hv : v = sieveTailRow ctx cm12 k fullCnt) (hok : v.1 = true) :
    RowTailValid k fullCnt v := by
  obtain ⟨hlw, _, _, _⟩ := rowLoW_spec ctx hctx hk
  set lw := rowLoW ctx k
  set lo := lw.1
  set w := lw.2
  have hlo_eq : lo = word (2 ^ 96) R (rowLoFn k) := by dsimp only [lo]; rw [hlw]
  have hw_eq : w = word (2 ^ 96) R (rowWFn k) := by dsimp only [w]; rw [hlw]
  have hlw_p : rowLoW ctx k = (lo, w) := rfl
  unfold sieveTailRow at hv; rw [hlw_p] at hv; dsimp only at hv
  cases htc : tailCnt ctx lo w fullCnt with
  | mk ok cnt =>
    rw [htc] at hv
    cases ok with
    | false => dsimp only at hv; rw [hv] at hok; cases hok
    | true =>
      dsimp only at hv; rw [ite_eq_left rfl] at hv
      obtain ⟨hcnt, hwb⟩ := tailCnt_spec ctx hctx hk hfc hlo_eq hw_eq htc
      let c : ℕ → ℕ := fun t =>
        ((Ico (rowLoFn k t + 48 * fullCnt) (rowLoFn k t + rowWFn k t)).filter (fun n => n.Coprime wheel)).card
      have hc_le : ∀ t < R, c t ≤ 1536 := fun t ht => by
        have h1 := (hwb t ht).1; have h2 := (hwb t ht).2
        dsimp [c]
        calc ((Ico _ _).filter _).card ≤ (Ico _ _).card := Finset.card_filter_le _ _
          _ = rowWFn k t - 48 * fullCnt := by rw [Nat.card_Ico]; omega
          _ ≤ 1536 := by omega
      have hc_lt12 : ∀ t < R, c t < 2 ^ 12 := fun t ht => lt_of_le_of_lt (hc_le t ht) (by decide)
      have hcomp := M847f.Stage1.compactLoop_spec M847f.BaseSieve.compactMask M847f.BaseSieve.compactLoop
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
        (fun hWout' hW' hk' f' hf' => M847f.BaseSieve.compactStep_spec hWout' hW' hk' f' hf')
        (Wout := 12) (W := 96) (D := 15) (by decide) (by decide) c hc_lt12
      rw [show (2 : ℕ) ^ 15 = R by decide] at hcomp
      have hPQ := M847f.Stage1.exactPQ96_row (fun hb f hP hQ => exactPQ_any hb f hP hQ) c hc_le
      dsimp only at hPQ
      rw [hv]
      refine ⟨rfl, hwb, ?_, ?_, ?_⟩
      · dsimp only; rw [hcm12, hcnt]; exact hcomp
      · dsimp only; rw [hcnt]; simpa only [Nat.one_shiftLeft] using hPQ.1
      · dsimp only; rw [hcnt]; simpa only [Nat.one_shiftLeft] using hPQ.2

theorem rowSlice_finish (ctx : M847f.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {k fullCnt : ℕ} (hk : k < nRows) (hfc : fullCnt ≤ 30)
    {vFull : ℕ × ℕ × ℕ} {vTail : Bool × ℕ × ℕ × ℕ}
    (hFull : RowSliceValid k 0 fullCnt vFull)
    (hTail : RowTailValid k fullCnt vTail) :
    SieveSegValidT 12 1 false k 1
      (true, vFull.1 + vTail.2.1, 0, vFull.2.1 + vTail.2.2.1, vFull.2.2 + vTail.2.2.2) := by
  obtain ⟨_, _, _, hfk_eq⟩ := rowLoW_spec ctx hctx hk
  obtain ⟨_, _, hfF, hpF, hqF⟩ := hFull
  obtain ⟨_, hwb, hfT, hpT, hqT⟩ := hTail
  have hsum_pt : ∀ t < R,
      ((Ico (rowLoFn k t + 48 * 0) (rowLoFn k t + 48 * fullCnt)).filter (fun n => n.Coprime wheel)).card +
      ((Ico (rowLoFn k t + 48 * fullCnt) (rowLoFn k t + rowWFn k t)).filter (fun n => n.Coprime wheel)).card =
      fk 1 (k * R + t) := by
    intro t ht
    have hle := (hwb t ht).1
    have h := M847f.SievePipeline.card_Ico_rough_add (rowLoFn k t) (48 * fullCnt) (rowWFn k t - 48 * fullCnt)
    have e1 : rowLoFn k t + (48 * fullCnt + (rowWFn k t - 48 * fullCnt)) = rowLoFn k t + rowWFn k t := by omega
    have e2 : rowLoFn k t + 48 * fullCnt + (rowWFn k t - 48 * fullCnt) = rowLoFn k t + rowWFn k t := by omega
    rw [e1, e2, hfk_eq t ht] at h
    simpa [Nat.mul_zero, Nat.add_zero] using h.symm
  have hle1536 : ∀ t < R, fk 1 (k * R + t) ≤ 1536 := fun t ht => by
    rw [← hfk_eq t ht]
    have hhi := (hwb t ht).2
    calc ((Ico _ _).filter _).card ≤ (Ico _ _).card := Finset.card_filter_le _ _
      _ = rowWFn k t := by rw [Nat.card_Ico]; omega
      _ ≤ 1536 := by omega
  refine ⟨rfl, ?_, (fun h => by cases h), ?_, ?_, ?_, (fun h => by cases h), ?_⟩
  · dsimp only; rw [Nat.one_mul, hfF, hfT, M847f.Stage1.word_add]
    exact M847f.BaseSieve.word_congr (fun t ht => hsum_pt t ht)
  · dsimp only; rw [Nat.one_mul, hpF, hpT, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t ht => hsum_pt t (Finset.mem_range.mp ht))
  · dsimp only; rw [Nat.one_mul, hqF, hqT, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t ht => by rw [← Nat.mul_add, hsum_pt t (Finset.mem_range.mp ht)])
  · intro i hi; rw [Nat.one_mul] at hi; exact lt_of_le_of_lt (hle1536 i hi) (by decide)
  · intro i hi; rw [Nat.one_mul] at hi; exact hle1536 i hi


structure BaseData where
  h1_0 : ℕ
  h1_1 : ℕ
  h1_2 : ℕ
  h1_3 : ℕ
  h1_4 : ℕ
  h1_5 : ℕ
  h1_6 : ℕ
  h1_7 : ℕ
  h1_8 : ℕ
  h1_9 : ℕ
  h1_10 : ℕ
  g1_0 : ℕ
  g1_1 : ℕ
  g1_2 : ℕ
  p1_0 : ℕ
  q1_0 : ℕ
  p1_1 : ℕ
  q1_1 : ℕ
  p1_2 : ℕ
  q1_2 : ℕ
  p1_3 : ℕ
  q1_3 : ℕ
  p1_4 : ℕ
  q1_4 : ℕ
  p1_5 : ℕ
  q1_5 : ℕ
  p1_6 : ℕ
  q1_6 : ℕ
  p1_7 : ℕ
  q1_7 : ℕ
  p1_8 : ℕ
  q1_8 : ℕ
  p1_9 : ℕ
  q1_9 : ℕ
  p1_10 : ℕ
  q1_10 : ℕ
  P1 : ℕ
  Q1 : ℕ
  wcB : ℕ

def FineChunk24Valid (c : ℕ) (w24 p q : ℕ) : Prop :=
  w24 = word (2 ^ 24) L (fun r => fk 1 (c * L + r)) ∧
  p = ∑ r ∈ range L, fk 1 (c * L + r) ∧
  q = ∑ r ∈ range L, r * fk 1 (c * L + r) ∧
  (∀ r < L, fk 1 (c * L + r) < 2 ^ 12)

def CoarseChunk24Valid (c : ℕ) (w24 : ℕ) : Prop :=
  w24 = word (2 ^ 24) Lc (fun r => gk 1 (c * Lc + r)) ∧
  (∀ r < Lc, gk 1 (c * Lc + r) < 2 ^ 1)

theorem fineChunk24_of_seg {wf wc c : ℕ} {wantCoarse : Bool}
    {seg : Bool × ℕ × ℕ × ℕ × ℕ}
    (hwf0 : 0 < wf) (hwf12 : wf ≤ 12)
    (hs : SieveSegValidT wf wc wantCoarse (c * 632) 632 seg) :
    FineChunk24Valid c
      (unpackRowsFuel wf 24 15 R (spreadMasks wf 24 15 15) 10 632 seg.2.1)
      seg.2.2.2.1 seg.2.2.2.2 := by
  have hL : 632 * R = L := rfl
  have hcL : c * 632 * R = c * L := by rw [Nat.mul_assoc, hL]
  have hlt : ∀ i < 632 * R, fk 1 (c * 632 * R + i) < 2 ^ wf := hs.2.2.2.2.2.1
  have hunp := unpackRowsFuel_spec (Win := wf) (Wout := 24) (D := 15) (rowLen := R)
    (sp := spreadMasks wf 24 15 15) hwf0 (by omega) (by decide) rfl (fk 1) 10 632 (c * 632 * R) (by decide) hlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs.2.1, hunp, hL]; exact M847f.BaseSieve.word_congr (fun r _ => by rw [hcL])
  · rw [hs.2.2.2.1, hL]; exact Finset.sum_congr rfl (fun r _ => by rw [hcL])
  · rw [hs.2.2.2.2.1, hL]; exact Finset.sum_congr rfl (fun r _ => by rw [hcL])
  · intro r hr
    have h1 := hlt r (by rw [hL]; exact hr)
    rw [hcL] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) hwf12)

theorem fineChunk24_tail_of_seg {wf wc c n1 n2 : ℕ} {wantCoarse : Bool}
    {seg : Bool × ℕ × ℕ × ℕ × ℕ}
    (hwf0 : 0 < wf) (hwf12 : wf ≤ 12)
    (hn1 : n1 ≤ 2 ^ 10) (hLsp : L = n1 * R + n2 * R) (hlen : lenB ≤ c * L + n1 * R)
    (hs : SieveSegValidT wf wc wantCoarse (c * 632) n1 seg) :
    FineChunk24Valid c
      (unpackRowsFuel wf 24 15 R (spreadMasks wf 24 15 15) 10 n1 seg.2.1)
      seg.2.2.2.1 seg.2.2.2.2 := by
  have hL : 632 * R = L := rfl
  have hcL : c * 632 * R = c * L := by rw [Nat.mul_assoc, hL]
  have hlt : ∀ i < n1 * R, fk 1 (c * 632 * R + i) < 2 ^ wf := hs.2.2.2.2.2.1
  have hunp := unpackRowsFuel_spec (Win := wf) (Wout := 24) (D := 15) (rowLen := R)
    (sp := spreadMasks wf 24 15 15) hwf0 (by omega) (by decide) rfl (fk 1) 10 n1 (c * 632 * R) hn1 hlt
  have hzero : ∀ r, n1 * R ≤ r → fk 1 (c * L + r) = 0 := fun r hr =>
    fk_one_zero_ge (by omega)
  have hpad := M847f.Stage1.word_pad_zero (b := 2 ^ 24) (N := n1 * R) (M0 := L) (by omega)
    (fun r => fk 1 (c * L + r))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs.2.1, hunp]
    have heq : word (2 ^ 24) (n1 * R) (fun r => fk 1 (c * 632 * R + r)) =
        word (2 ^ 24) (n1 * R) (fun r => fk 1 (c * L + r)) :=
      M847f.BaseSieve.word_congr (fun r _ => by rw [hcL])
    rw [heq, hpad]
    apply M847f.BaseSieve.word_congr; intro r _
    by_cases h : r < n1 * R
    · simp [h]
    · simp [h, hzero r (by omega)]
  · rw [hs.2.2.2.1]
    have hsum := Finset.sum_range_add (fun i => fk 1 (c * L + i)) (n1 * R) (n2 * R)
    rw [← hLsp] at hsum
    have htail : ∑ j ∈ range (n2 * R), fk 1 (c * L + (n1 * R + j)) = 0 :=
      Finset.sum_eq_zero (fun j _ => hzero (n1 * R + j) (by omega))
    rw [hsum, htail, Nat.add_zero]
    exact Finset.sum_congr rfl (fun r _ => by rw [hcL])
  · rw [hs.2.2.2.2.1]
    have hsum := Finset.sum_range_add (fun i => i * fk 1 (c * L + i)) (n1 * R) (n2 * R)
    rw [← hLsp] at hsum
    have htail : ∑ j ∈ range (n2 * R), (n1 * R + j) * fk 1 (c * L + (n1 * R + j)) = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hzero (n1 * R + j) (by omega), Nat.mul_zero])
    rw [hsum, htail, Nat.add_zero]
    exact Finset.sum_congr rfl (fun r _ => by rw [hcL])
  · intro r _
    by_cases h : r < n1 * R
    · have h1 := hlt r h
      rw [hcL] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) hwf12)
    · rw [hzero r (by omega)]; exact Nat.pos_of_ne_zero (by decide)

theorem fineChunk24_last_of_seg {wf wc : ℕ} {wantCoarse : Bool}
    {seg : Bool × ℕ × ℕ × ℕ × ℕ}
    (hwf0 : 0 < wf) (hwf12 : wf ≤ 12)
    (hs : SieveSegValidT wf wc wantCoarse (10 * 632) 618 seg) :
    FineChunk24Valid 10
      (unpackRowsFuel wf 24 15 R (spreadMasks wf 24 15 15) 10 618 seg.2.1)
      seg.2.2.2.1 seg.2.2.2.2 :=
  fineChunk24_tail_of_seg (c := 10) (n1 := 618) (n2 := 14) hwf0 hwf12 (by decide)
    (by dsimp [L]; ring) (by dsimp [lenB, nRows, L]; omega) hs

theorem coarseChunk24_of_pair {wf1 wf2 c : ℕ}
    {segA segB : Bool × ℕ × ℕ × ℕ × ℕ}
    (hsA : SieveSegValidT wf1 1 true (2 * c * 632) 632 segA)
    (hsB : SieveSegValidT wf2 1 true ((2 * c + 1) * 632) 632 segB) :
    CoarseChunk24Valid c
      (unpackRowsFuel 1 24 13 8192 (spreadMasks 1 24 13 13) 11 1264
        (segA.2.2.1 + (segB.2.2.1 <<< (632 * 8192)))) := by
  have hcA : 2 * c * 632 * 8192 = c * Lc := by dsimp [Lc]; ring
  have hcB : (2 * c + 1) * 632 * 8192 = c * Lc + 632 * 8192 := by dsimp [Lc]; ring
  have hcat : segA.2.2.1 + (segB.2.2.1 <<< (632 * 8192)) =
      word (2 ^ 1) (1264 * 8192) (fun i => gk 1 (c * Lc + i)) := by
    rw [hsA.2.2.1 rfl, hsB.2.2.1 rfl]
    have h1 : 1 * (632 * 8192) = 632 * 8192 := Nat.one_mul _
    conv_lhs => arg 2; arg 2; rw [← h1]
    have hlen : 1264 * 8192 = 632 * 8192 + 632 * 8192 := by decide
    conv_rhs => arg 2; rw [hlen]
    exact word_shl_concatT 1 (632 * 8192) (632 * 8192) _ _ _
      (fun i _ => by rw [hcA])
      (fun j _ => by rw [hcB, Nat.add_assoc])
  have hlt : ∀ i < 1264 * 8192, gk 1 (c * Lc + i) < 2 ^ 1 := fun i hi => by
    by_cases h : i < 632 * 8192
    · have := hsA.2.2.2.2.2.2.1 rfl i h; rwa [hcA] at this
    · have := hsB.2.2.2.2.2.2.1 rfl (i - 632 * 8192) (by omega)
      rwa [hcB, show c * Lc + 632 * 8192 + (i - 632 * 8192) = c * Lc + i by omega] at this
  have hunp := unpackRowsFuel_spec (Win := 1) (Wout := 24) (D := 13) (rowLen := 8192)
    (sp := spreadMasks 1 24 13 13) (by decide) (by decide) (by decide) rfl (gk 1) 11 1264 (c * Lc) (by decide) hlt
  refine ⟨?_, hlt⟩
  rw [hcat, hunp]; rfl

def BaseData.Valid (bd : BaseData) : Prop :=
  FineChunk24Valid 0 bd.h1_0 bd.p1_0 bd.q1_0 ∧
  FineChunk24Valid 1 bd.h1_1 bd.p1_1 bd.q1_1 ∧
  FineChunk24Valid 2 bd.h1_2 bd.p1_2 bd.q1_2 ∧
  FineChunk24Valid 3 bd.h1_3 bd.p1_3 bd.q1_3 ∧
  FineChunk24Valid 4 bd.h1_4 bd.p1_4 bd.q1_4 ∧
  FineChunk24Valid 5 bd.h1_5 bd.p1_5 bd.q1_5 ∧
  FineChunk24Valid 6 bd.h1_6 bd.p1_6 bd.q1_6 ∧
  FineChunk24Valid 7 bd.h1_7 bd.p1_7 bd.q1_7 ∧
  FineChunk24Valid 8 bd.h1_8 bd.p1_8 bd.q1_8 ∧
  FineChunk24Valid 9 bd.h1_9 bd.p1_9 bd.q1_9 ∧
  FineChunk24Valid 10 bd.h1_10 bd.p1_10 bd.q1_10 ∧
  CoarseChunk24Valid 0 bd.g1_0 ∧
  CoarseChunk24Valid 1 bd.g1_1 ∧
  CoarseChunk24Valid 2 bd.g1_2 ∧
  (∀ i, fk 1 i < 2 ^ 12) ∧
  (∀ q, gk 1 q < 2 ^ 24) ∧
  bd.P1 = ∑ i ∈ range lenB, fk 1 i ∧
  bd.Q1 = ∑ i ∈ range lenB, i * fk 1 i ∧
  bd.wcB = M847f.Wheel17.wheelCount wheel (B : ℝ)

private theorem pq_sum_11_chunks (f : ℕ → ℕ)
    (hfz : ∀ i, lenB ≤ i → f i = 0)
    (ps qs : ℕ → ℕ)
    (hp : ∀ c < 11, ps c = ∑ r ∈ range L, f (c * L + r))
    (hq : ∀ c < 11, qs c = ∑ r ∈ range L, r * f (c * L + r)) :
    (∑ c ∈ range 11, ps c) = ∑ i ∈ range lenB, f i ∧
    (∑ c ∈ range 11, (qs c + (c * L) * ps c)) = ∑ i ∈ range lenB, i * f i := by
  have hpad1 : ∑ i ∈ range (11 * L), f i = ∑ i ∈ range lenB, f i := by
    have hsp : 11 * L = lenB + 14 * R := by decide
    rw [hsp, Finset.sum_range_add]
    have hz : ∑ j ∈ range (14 * R), f (lenB + j) = 0 :=
      Finset.sum_eq_zero (fun j _ => hfz (lenB + j) (by omega))
    rw [hz, Nat.add_zero]
  have hpad2 : ∑ i ∈ range (11 * L), i * f i = ∑ i ∈ range lenB, i * f i := by
    have hsp : 11 * L = lenB + 14 * R := by decide
    rw [hsp, Finset.sum_range_add]
    have hz : ∑ j ∈ range (14 * R), (lenB + j) * f (lenB + j) = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hfz (lenB + j) (by omega), Nat.mul_zero])
    rw [hz, Nat.add_zero]
  have hrec : ∀ m, m ≤ 11 →
      (∑ c ∈ range m, ps c) = ∑ i ∈ range (m * L), f i ∧
      (∑ c ∈ range m, (qs c + (c * L) * ps c)) = ∑ i ∈ range (m * L), i * f i := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hsc := M847f.Stage2.pq_shift_combine f (m * L) L
      rw [show m * L + L = (m + 1) * L by ring] at hsc
      constructor
      · rw [Finset.sum_range_succ, hprev.1, hp m (by omega), hsc.1]
      · rw [Finset.sum_range_succ, hprev.2, hp m (by omega), hq m (by omega), hsc.2]
        ring
  have h11 := hrec 11 le_rfl
  exact ⟨h11.1.trans hpad1, h11.2.trans hpad2⟩

theorem baseData_valid_of_chunks (bd : BaseData)
    (h0 : FineChunk24Valid 0 bd.h1_0 bd.p1_0 bd.q1_0)
    (h1 : FineChunk24Valid 1 bd.h1_1 bd.p1_1 bd.q1_1)
    (h2 : FineChunk24Valid 2 bd.h1_2 bd.p1_2 bd.q1_2)
    (h3 : FineChunk24Valid 3 bd.h1_3 bd.p1_3 bd.q1_3)
    (h4 : FineChunk24Valid 4 bd.h1_4 bd.p1_4 bd.q1_4)
    (h5 : FineChunk24Valid 5 bd.h1_5 bd.p1_5 bd.q1_5)
    (h6 : FineChunk24Valid 6 bd.h1_6 bd.p1_6 bd.q1_6)
    (h7 : FineChunk24Valid 7 bd.h1_7 bd.p1_7 bd.q1_7)
    (h8 : FineChunk24Valid 8 bd.h1_8 bd.p1_8 bd.q1_8)
    (h9 : FineChunk24Valid 9 bd.h1_9 bd.p1_9 bd.q1_9)
    (h10 : FineChunk24Valid 10 bd.h1_10 bd.p1_10 bd.q1_10)
    (hg0 : CoarseChunk24Valid 0 bd.g1_0)
    (hg1 : CoarseChunk24Valid 1 bd.g1_1)
    (hg2 : CoarseChunk24Valid 2 bd.g1_2)
    (hP : bd.P1 = bd.p1_0 + bd.p1_1 + bd.p1_2 + bd.p1_3 + bd.p1_4 + bd.p1_5 +
        bd.p1_6 + bd.p1_7 + bd.p1_8 + bd.p1_9 + bd.p1_10)
    (hQ : bd.Q1 = bd.q1_0 + (bd.q1_1 + 1 * L * bd.p1_1) + (bd.q1_2 + 2 * L * bd.p1_2) +
        (bd.q1_3 + 3 * L * bd.p1_3) + (bd.q1_4 + 4 * L * bd.p1_4) + (bd.q1_5 + 5 * L * bd.p1_5) +
        (bd.q1_6 + 6 * L * bd.p1_6) + (bd.q1_7 + 7 * L * bd.p1_7) + (bd.q1_8 + 8 * L * bd.p1_8) +
        (bd.q1_9 + 9 * L * bd.p1_9) + (bd.q1_10 + 10 * L * bd.p1_10))
    (hwc : bd.wcB = bd.P1 + 1) :
    bd.Valid := by
  have hfk12 : ∀ i, fk 1 i < 2 ^ 12 := fun i => by
    by_cases hi : i < 11 * L
    · have hc : i / L < 11 := (Nat.div_lt_iff_lt_mul (by decide : 0 < L)).mpr hi
      have hr : i % L < L := Nat.mod_lt i (by decide)
      have heq : i / L * L + i % L = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i L
      rw [← heq]
      interval_cases hdiv : i / L
      · exact h0.2.2.2 _ hr
      · exact h1.2.2.2 _ hr
      · exact h2.2.2.2 _ hr
      · exact h3.2.2.2 _ hr
      · exact h4.2.2.2 _ hr
      · exact h5.2.2.2 _ hr
      · exact h6.2.2.2 _ hr
      · exact h7.2.2.2 _ hr
      · exact h8.2.2.2 _ hr
      · exact h9.2.2.2 _ hr
      · exact h10.2.2.2 _ hr
    · rw [fk_one_zero_ge (by dsimp [lenB, nRows, L, R] at *; omega)]; decide
  have hgk24 : ∀ q, gk 1 q < 2 ^ 24 := fun q => by
    rw [gk_one_eq_sum4]
    have a0 := hfk12 (4 * q); have a1 := hfk12 (4 * q + 1)
    have a2 := hfk12 (4 * q + 2); have a3 := hfk12 (4 * q + 3)
    omega
  let ps : ℕ → ℕ := fun c => match c with
    | 0 => bd.p1_0 | 1 => bd.p1_1 | 2 => bd.p1_2 | 3 => bd.p1_3 | 4 => bd.p1_4
    | 5 => bd.p1_5 | 6 => bd.p1_6 | 7 => bd.p1_7 | 8 => bd.p1_8 | 9 => bd.p1_9
    | _ => bd.p1_10
  let qs : ℕ → ℕ := fun c => match c with
    | 0 => bd.q1_0 | 1 => bd.q1_1 | 2 => bd.q1_2 | 3 => bd.q1_3 | 4 => bd.q1_4
    | 5 => bd.q1_5 | 6 => bd.q1_6 | 7 => bd.q1_7 | 8 => bd.q1_8 | 9 => bd.q1_9
    | _ => bd.q1_10
  have hPQ := pq_sum_11_chunks (fk 1) (fun i hi => fk_one_zero_ge hi) ps qs
    (fun c hc => by interval_cases c <;> [exact h0.2.1; exact h1.2.1; exact h2.2.1; exact h3.2.1; exact h4.2.1; exact h5.2.1; exact h6.2.1; exact h7.2.1; exact h8.2.1; exact h9.2.1; exact h10.2.1])
    (fun c hc => by interval_cases c <;> [exact h0.2.2.1; exact h1.2.2.1; exact h2.2.2.1; exact h3.2.2.1; exact h4.2.2.1; exact h5.2.2.1; exact h6.2.2.1; exact h7.2.2.1; exact h8.2.2.1; exact h9.2.2.1; exact h10.2.2.1])
  have hP_eq : bd.P1 = ∑ i ∈ range lenB, fk 1 i := by
    rw [hP, ← hPQ.1]
    simp [ps, Finset.sum_range_succ]
  have hQ_eq : bd.Q1 = ∑ i ∈ range lenB, i * fk 1 i := by
    rw [hQ, ← hPQ.2]
    simp [ps, qs, Finset.sum_range_succ]
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hg0, hg1, hg2, hfk12, hgk24, hP_eq, hQ_eq, ?_⟩
  rw [hwc, hP_eq, Nat.add_comm, ← wheelCount_B_val]

end M847f.Pipeline
end


noncomputable section

namespace M847f.FastProfile

open Finset M847f.Const

def bindNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem bindNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : bindNat x f = f x := by
  cases x <;> rfl

def checkProfileBlock (pctx : M847f.ProfileCtxMod.ProfileCtx) (blk : ℕ) (sm : ℕ × ℕ) : Bool :=
  if blk = 0 then decide (sm.1 = 0)
  else
    bindNat (blk &&& pctx.mask24_48) fun e =>
    bindNat ((blk >>> 24) &&& pctx.mask24_48) fun o =>
    let sumP := (e % pctx.b48) + (o % pctx.b48)
    decide (sumP = sm.1) && decide (sm.2 < 2 ^ 24) &&
      M847f.ProfileCtxMod.le48 pctx e sm.2 && M847f.ProfileCtxMod.le48 pctx o sm.2

theorem checkProfileBlock_sound {pctx : M847f.ProfileCtxMod.ProfileCtx} (hp : pctx.Valid)
    {f : ℕ → ℕ} (hf : ∀ r < LP, f r < 2 ^ 24) {s m : ℕ}
    (hok : checkProfileBlock pctx (word (2 ^ 24) LP f) (s, m) = true) :
    s = ∑ r ∈ range LP, f r ∧ ∀ r < LP, f r ≤ m := by
  have hLP : LP = 2 * 65536 := by decide
  unfold checkProfileBlock at hok
  by_cases hz : word (2 ^ 24) LP f = 0
  · rw [ite_eq_left hz] at hok
    simp only [decide_eq_true_eq] at hok
    have hf0 : ∀ r < LP, f r = 0 := (M847f.ProfileCtxMod.word_eq_zero_iff (by decide) f).mp hz
    constructor
    · rw [hok]; symm; apply Finset.sum_eq_zero; intro r hr; exact hf0 r (Finset.mem_range.mp hr)
    · intro r hr; rw [hf0 r hr]; exact Nat.zero_le m
  · rw [ite_eq_right hz] at hok
    simp only [bindNat_eq, Bool.and_eq_true, decide_eq_true_eq, M847f.ProfileCtxMod.le48, beq_iff_eq] at hok
    obtain ⟨⟨⟨hsum, hlt24⟩, hle_e⟩, hle_o⟩ := hok
    have hf2 : ∀ i < 2 * 65536, f i < 2 ^ 24 := fun i hi => hf i (by omega)
    have hsplit := M847f.PQProfile.word24_even_odd (m := 65536) f hf2
    obtain ⟨hb48, _, hones, hguard, hmask, _⟩ := hp
    have he_eq : word (2 ^ 24) LP f &&& pctx.mask24_48 = word (2 ^ 48) 65536 (fun j => f (2 * j)) := by
      rw [hLP, hmask]; exact hsplit.1
    have ho_eq : (word (2 ^ 24) LP f >>> 24) &&& pctx.mask24_48 = word (2 ^ 48) 65536 (fun j => f (2 * j + 1)) := by
      rw [hLP, hmask]; exact hsplit.2
    have hsum_eq : (word (2 ^ 24) LP f &&& pctx.mask24_48) % pctx.b48 +
        ((word (2 ^ 24) LP f >>> 24) &&& pctx.mask24_48) % pctx.b48 = ∑ r ∈ range LP, f r := by
      rw [he_eq, ho_eq, hb48, M847f.Pipeline.sum48_mod_b48 _ (fun j hj => hf2 (2 * j) (by omega)),
        M847f.Pipeline.sum48_mod_b48 _ (fun j hj => hf2 (2 * j + 1) (by omega)),
        ← M847f.PQProfile.sum_range_two_mul 65536 f, ← hLP]
    refine ⟨hsum.symm.trans hsum_eq, fun r hr => ?_⟩
    have hmv : pctx.ones48 * m = word (2 ^ 48) 65536 (fun _ => m) := by
      rw [hones]; unfold word; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [he_eq, hguard, hmv] at hle_e
    rw [ho_eq, hguard, hmv] at hle_o
    have hge := M847f.PackedRank.all_le 47 65536 (2 ^ 48) rfl (fun j => f (2 * j)) (fun _ => m)
      (fun j hj => lt_trans (hf2 (2 * j) (by omega)) (by decide))
      (fun _ _ => lt_trans hlt24 (by decide)) hle_e
    have hgo := M847f.PackedRank.all_le 47 65536 (2 ^ 48) rfl (fun j => f (2 * j + 1)) (fun _ => m)
      (fun j hj => lt_trans (hf2 (2 * j + 1) (by omega)) (by decide))
      (fun _ _ => lt_trans hlt24 (by decide)) hle_o
    have hj : r / 2 < 65536 := by omega
    by_cases heven : r % 2 = 0
    · have hr2 : 2 * (r / 2) = r := by omega
      rw [← hr2]; exact hge (r / 2) hj
    · have hr2 : 2 * (r / 2) + 1 = r := by omega
      rw [← hr2]; exact hgo (r / 2) hj

def checkProfileTreeFuel (pctx : M847f.ProfileCtxMod.ProfileCtx) (lp : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, 0, _, ps => ps.isEmpty
  | _, 1, w, [sm] => checkProfileBlock pctx w sm
  | _, 1, _, _ => false
  | 0, _, _, _ => false
  | fuel + 1, n + 2, w, ps =>
      let half := (n + 2) / 2
      let shift := 24 * lp * half
      bindNat (w >>> shift) fun hi =>
      bindNat (w - (hi <<< shift)) fun lo =>
      checkProfileTreeFuel pctx lp fuel half lo (ps.take half) &&
        checkProfileTreeFuel pctx lp fuel (n + 2 - half) hi (ps.drop half)

def checkProfileTree (pctx : M847f.ProfileCtxMod.ProfileCtx) (n w : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  bindNat w fun w => checkProfileTreeFuel pctx LP 10 n w ps

theorem checkProfileTreeFuel_sound (pctx : M847f.ProfileCtxMod.ProfileCtx) (hp : pctx.Valid) (f : ℕ → ℕ) :
    ∀ (fuel n base : ℕ) (ps : List (ℕ × ℕ)),
      (∀ i < n * LP, f (base + i) < 2 ^ 24) →
      checkProfileTreeFuel pctx LP fuel n (word (2 ^ 24) (n * LP) (fun i => f (base + i))) ps = true →
      ps.length = n ∧
      ∀ p < n, (ps.getD p (0, 0)).1 = ∑ r ∈ range LP, f (base + p * LP + r) ∧
        ∀ r < LP, f (base + p * LP + r) ≤ (ps.getD p (0, 0)).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro n base ps hf hok
    match n with
    | 0 =>
      simp only [checkProfileTreeFuel, List.isEmpty_iff] at hok
      subst hok; simp
    | 1 =>
      match ps with
      | [sm] =>
        rcases sm with ⟨s, m⟩
        simp only [checkProfileTreeFuel, Nat.one_mul] at hok
        have hs := checkProfileBlock_sound hp (fun r hr => hf r (by omega)) hok
        refine ⟨rfl, fun p hp1 => ?_⟩
        have hp0 : p = 0 := by omega
        subst hp0; simpa [List.getD] using hs
      | [] => simp [checkProfileTreeFuel] at hok
      | _ :: _ :: _ => simp [checkProfileTreeFuel] at hok
    | m + 2 => simp [checkProfileTreeFuel] at hok
  | succ fuel ih =>
    intro n base ps hf hok
    match n with
    | 0 =>
      simp only [checkProfileTreeFuel, List.isEmpty_iff] at hok
      subst hok; simp
    | 1 =>
      match ps with
      | [sm] =>
        rcases sm with ⟨s, m⟩
        simp only [checkProfileTreeFuel, Nat.one_mul] at hok
        have hs := checkProfileBlock_sound hp (fun r hr => hf r (by omega)) hok
        refine ⟨rfl, fun p hp1 => ?_⟩
        have hp0 : p = 0 := by omega
        subst hp0; simpa [List.getD] using hs
      | [] => simp [checkProfileTreeFuel] at hok
      | _ :: _ :: _ => simp [checkProfileTreeFuel] at hok
    | m + 2 =>
      let half := (m + 2) / 2
      have hlen : (m + 2) * LP = half * LP + (m + 2 - half) * LP := by
        rw [← Nat.add_mul]; congr 1; dsimp [half]; omega
      have hsh : 24 * LP * half = 24 * (half * LP) := by ring
      have hsp := M847f.ProfileCtxMod.word_mod_split (w := 24) (l := half * LP) (h := (m + 2 - half) * LP)
        (fun i => f (base + i)) (by intro i hi; apply hf; omega)
      have hlo := M847f.ProfileCtxMod.word_sub_shr (w := 24) (l := half * LP) (h := (m + 2 - half) * LP)
        (fun i => f (base + i)) (by intro i hi; apply hf; omega)
      simp only [checkProfileTreeFuel, bindNat_eq, Bool.and_eq_true] at hok
      rw [hlen, hsh, hlo, hsp.2] at hok
      have hhi_eq : word (2 ^ 24) ((m + 2 - half) * LP) (fun j => f (base + (half * LP + j))) =
          word (2 ^ 24) ((m + 2 - half) * LP) (fun j => f (base + half * LP + j)) := by
        apply M847f.ProfileCtxMod.word_congr; intro j _; rw [Nat.add_assoc]
      rw [hhi_eq] at hok
      have hr1 := ih half base (ps.take half) (fun i hi => hf i (by omega)) hok.1
      have hr2 := ih (m + 2 - half) (base + half * LP) (ps.drop half) (fun i hi => by
        have := hf (half * LP + i) (by omega); rwa [← Nat.add_assoc] at this) hok.2
      have hps_eq : ps = ps.take half ++ ps.drop half := (List.take_append_drop half ps).symm
      constructor
      · rw [hps_eq, List.length_append, hr1.1, hr2.1]; dsimp [half]; omega
      · intro p hp'
        rw [hps_eq]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
        by_cases hph : p < half
        · have hlt : p < (ps.take half).length := by rw [hr1.1]; exact hph
          rw [ite_eq_left hlt]
          have := hr1.2 p hph
          simpa only [List.getD_eq_getElem?_getD] using this
        · have hlt : ¬ p < (ps.take half).length := by rw [hr1.1]; exact hph
          rw [ite_eq_right hlt, hr1.1]
          have := hr2.2 (p - half) (by omega)
          simp only [List.getD_eq_getElem?_getD] at this
          have hp_eq : base + half * LP + (p - half) * LP = base + p * LP := by
            rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
          simpa only [hp_eq] using this

theorem checkProfileTree_sound (pctx : M847f.ProfileCtxMod.ProfileCtx) (hp : pctx.Valid) (f : ℕ → ℕ)
    (n base : ℕ) (ps : List (ℕ × ℕ))
    (hf : ∀ i < n * LP, f (base + i) < 2 ^ 24)
    (hok : checkProfileTree pctx n (word (2 ^ 24) (n * LP) (fun i => f (base + i))) ps = true) :
    ps.length = n ∧
    ∀ p < n, (ps.getD p (0, 0)).1 = ∑ r ∈ range LP, f (base + p * LP + r) ∧
      ∀ r < LP, f (base + p * LP + r) ≤ (ps.getD p (0, 0)).2 := by
  unfold checkProfileTree at hok; rw [bindNat_eq] at hok
  exact checkProfileTreeFuel_sound pctx hp f 10 n base ps hf hok

def checkProfAndPQTreeFuel (pctx : M847f.ProfileCtxMod.ProfileCtx) (lp : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool × ℕ × ℕ
  | _, 0, _, ps => (ps.isEmpty, 0, 0)
  | _, 1, w, [sm] =>
      if checkProfileBlock pctx w sm then
        let pq := M847f.PQProfile.pqTree24Fuel pctx.b48 pctx.b48sq pctx.mask24_48_4096 4 lp w
        (true, pq.1, pq.2)
      else (false, 0, 0)
  | _, 1, _, _ => (false, 0, 0)
  | 0, _, _, _ => (false, 0, 0)
  | fuel + 1, n + 2, w, ps =>
      let half := (n + 2) / 2
      let shift := 24 * lp * half
      bindNat (w >>> shift) fun hi =>
      bindNat (w - (hi <<< shift)) fun lo =>
      match checkProfAndPQTreeFuel pctx lp fuel half lo (ps.take half) with
      | (false, _, _) => (false, 0, 0)
      | (true, p1, q1) =>
        match checkProfAndPQTreeFuel pctx lp fuel (n + 2 - half) hi (ps.drop half) with
        | (false, _, _) => (false, 0, 0)
        | (true, p2, q2) => (true, p1 + p2, q1 + q2 + (half * lp) * p2)

def checkProfAndPQTree (pctx : M847f.ProfileCtxMod.ProfileCtx) (n w : ℕ) (ps : List (ℕ × ℕ)) : Bool × ℕ × ℕ :=
  bindNat w fun w => checkProfAndPQTreeFuel pctx LP 10 n w ps

theorem checkProfAndPQTreeFuel_sound (pctx : M847f.ProfileCtxMod.ProfileCtx) (hp : pctx.Valid) (f : ℕ → ℕ) :
    ∀ (fuel n base : ℕ) (ps : List (ℕ × ℕ)) (P Q : ℕ),
      (∀ i < n * LP, f (base + i) < 2 ^ 24) →
      checkProfAndPQTreeFuel pctx LP fuel n (word (2 ^ 24) (n * LP) (fun i => f (base + i))) ps = (true, P, Q) →
      ps.length = n ∧
      (∀ p < n, (ps.getD p (0, 0)).1 = ∑ r ∈ range LP, f (base + p * LP + r) ∧
        ∀ r < LP, f (base + p * LP + r) ≤ (ps.getD p (0, 0)).2) ∧
      P = ∑ i ∈ range (n * LP), f (base + i) ∧
      Q = ∑ i ∈ range (n * LP), i * f (base + i) := by
  have hpq_leaf : ∀ (g : ℕ → ℕ), (∀ i < LP, g i < 2 ^ 24) →
      M847f.PQProfile.pqTree24Fuel pctx.b48 pctx.b48sq pctx.mask24_48_4096 4 LP (word (2 ^ 24) LP g) =
        (∑ i ∈ range LP, g i, ∑ i ∈ range LP, i * g i) := by
    intro g hg
    obtain ⟨hb48, hb48sq, _, _, _, hmask⟩ := hp
    rw [hb48sq, hb48, hmask]
    exact M847f.PQProfile.pqTree24Fuel_spec M847f.Pipeline.exactPQ48_leaf 4 LP g (by decide) hg
  intro fuel
  induction fuel with
  | zero =>
    intro n base ps P Q hf hok
    match n with
    | 0 =>
      simp only [checkProfAndPQTreeFuel, Prod.mk.injEq, List.isEmpty_iff] at hok
      obtain ⟨rfl, rfl, rfl⟩ := hok
      simp
    | 1 =>
      match ps with
      | [sm] =>
        rcases sm with ⟨s, m⟩
        simp only [checkProfAndPQTreeFuel, Nat.one_mul] at hok
        split_ifs at hok with hchk
        · have hs := checkProfileBlock_sound hp (fun r hr => hf r (by omega)) hchk
          rw [hpq_leaf (fun i => f (base + i)) (fun r hr => hf r (by omega))] at hok
          simp only [Prod.mk.injEq, true_and] at hok
          obtain ⟨rfl, rfl⟩ := hok
          refine ⟨rfl, fun p hp1 => ?_, rfl, rfl⟩
          have hp0 : p = 0 := by omega
          subst hp0; simpa [List.getD] using hs
        · simp at hok
      | [] => simp [checkProfAndPQTreeFuel] at hok
      | _ :: _ :: _ => simp [checkProfAndPQTreeFuel] at hok
    | m + 2 => simp [checkProfAndPQTreeFuel] at hok
  | succ fuel ih =>
    intro n base ps P Q hf hok
    match n with
    | 0 =>
      simp only [checkProfAndPQTreeFuel, Prod.mk.injEq, List.isEmpty_iff] at hok
      obtain ⟨rfl, rfl, rfl⟩ := hok
      simp
    | 1 =>
      match ps with
      | [sm] =>
        rcases sm with ⟨s, m⟩
        simp only [checkProfAndPQTreeFuel, Nat.one_mul] at hok
        split_ifs at hok with hchk
        · have hs := checkProfileBlock_sound hp (fun r hr => hf r (by omega)) hchk
          rw [hpq_leaf (fun i => f (base + i)) (fun r hr => hf r (by omega))] at hok
          simp only [Prod.mk.injEq, true_and] at hok
          obtain ⟨rfl, rfl⟩ := hok
          refine ⟨rfl, fun p hp1 => ?_, rfl, rfl⟩
          have hp0 : p = 0 := by omega
          subst hp0; simpa [List.getD] using hs
        · simp at hok
      | [] => simp [checkProfAndPQTreeFuel] at hok
      | _ :: _ :: _ => simp [checkProfAndPQTreeFuel] at hok
    | m + 2 =>
      let half := (m + 2) / 2
      have hlen : (m + 2) * LP = half * LP + (m + 2 - half) * LP := by
        rw [← Nat.add_mul]; congr 1; dsimp [half]; omega
      have hsh : 24 * LP * half = 24 * (half * LP) := by ring
      have hsp := M847f.ProfileCtxMod.word_mod_split (w := 24) (l := half * LP) (h := (m + 2 - half) * LP)
        (fun i => f (base + i)) (by intro i hi; apply hf; omega)
      have hlo := M847f.ProfileCtxMod.word_sub_shr (w := 24) (l := half * LP) (h := (m + 2 - half) * LP)
        (fun i => f (base + i)) (by intro i hi; apply hf; omega)
      simp only [checkProfAndPQTreeFuel, bindNat_eq] at hok
      rw [hlen, hsh, hlo, hsp.2] at hok
      have hhi_eq : word (2 ^ 24) ((m + 2 - half) * LP) (fun j => f (base + (half * LP + j))) =
          word (2 ^ 24) ((m + 2 - half) * LP) (fun j => f (base + half * LP + j)) := by
        apply M847f.ProfileCtxMod.word_congr; intro j _; rw [Nat.add_assoc]
      rw [hhi_eq] at hok
      cases h1 : checkProfAndPQTreeFuel pctx LP fuel half (word (2 ^ 24) (half * LP) (fun i => f (base + i))) (ps.take half) with
      | mk ok1 pq1 =>
        rw [h1] at hok
        cases ok1 with
        | false => simp at hok
        | true =>
          rcases pq1 with ⟨p1, q1⟩
          cases h2 : checkProfAndPQTreeFuel pctx LP fuel (m + 2 - half)
              (word (2 ^ 24) ((m + 2 - half) * LP) (fun j => f (base + half * LP + j))) (ps.drop half) with
          | mk ok2 pq2 =>
            rw [h2] at hok
            cases ok2 with
            | false => simp at hok
            | true =>
              rcases pq2 with ⟨p2, q2⟩
              simp only [Prod.mk.injEq, true_and] at hok
              obtain ⟨rfl, rfl⟩ := hok
              have hr1 := ih half base (ps.take half) p1 q1 (fun i hi => hf i (by omega)) h1
              have hr2 := ih (m + 2 - half) (base + half * LP) (ps.drop half) p2 q2 (fun i hi => by
                have := hf (half * LP + i) (by omega); rwa [← Nat.add_assoc] at this) h2
              have hps_eq : ps = ps.take half ++ ps.drop half := (List.take_append_drop half ps).symm
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hps_eq, List.length_append, hr1.1, hr2.1]; dsimp [half]; omega
              · intro p hp'
                rw [hps_eq]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
                by_cases hph : p < half
                · have hlt : p < (ps.take half).length := by rw [hr1.1]; exact hph
                  rw [ite_eq_left hlt]
                  have := hr1.2.1 p hph
                  simpa only [List.getD_eq_getElem?_getD] using this
                · have hlt : ¬ p < (ps.take half).length := by rw [hr1.1]; exact hph
                  rw [ite_eq_right hlt, hr1.1]
                  have := hr2.2.1 (p - half) (by omega)
                  simp only [List.getD_eq_getElem?_getD] at this
                  have hp_eq : base + half * LP + (p - half) * LP = base + p * LP := by
                    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
                  simpa only [hp_eq] using this
              · rw [hlen, Finset.sum_range_add, hr1.2.2.1, hr2.2.2.1]
                congr 1; apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]
              · rw [hlen, Finset.sum_range_add, hr1.2.2.2, hr2.2.2.2, hr2.2.2.1]
                have hr : ∑ j ∈ range ((m + 2 - half) * LP), (half * LP + j) * f (base + (half * LP + j)) =
                    (∑ j ∈ range ((m + 2 - half) * LP), j * f (base + half * LP + j)) +
                    (half * LP) * (∑ j ∈ range ((m + 2 - half) * LP), f (base + half * LP + j)) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]; ring
                rw [hr]; ring

theorem checkProfAndPQTree_sound (pctx : M847f.ProfileCtxMod.ProfileCtx) (hp : pctx.Valid) (f : ℕ → ℕ)
    (n base : ℕ) (ps : List (ℕ × ℕ)) (P Q : ℕ)
    (hf : ∀ i < n * LP, f (base + i) < 2 ^ 24)
    (hok : checkProfAndPQTree pctx n (word (2 ^ 24) (n * LP) (fun i => f (base + i))) ps = (true, P, Q)) :
    ps.length = n ∧
    (∀ p < n, (ps.getD p (0, 0)).1 = ∑ r ∈ range LP, f (base + p * LP + r) ∧
      ∀ r < LP, f (base + p * LP + r) ≤ (ps.getD p (0, 0)).2) ∧
    P = ∑ i ∈ range (n * LP), f (base + i) ∧
    Q = ∑ i ∈ range (n * LP), i * f (base + i) := by
  unfold checkProfAndPQTree at hok; rw [bindNat_eq] at hok
  exact checkProfAndPQTreeFuel_sound pctx hp f 10 n base ps P Q hf hok



def checkPQPrefix24 (pctx : M847f.ProfileCtxMod.ProfileCtx) (n w P Q : ℕ) : Bool :=
  bindNat w fun w =>
  let hi := w >>> (24 * n)
  bindNat (w - (hi <<< (24 * n))) fun lo =>
  let pq := M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 n lo
  decide (pq.1 = P) && decide (pq.2 = Q)

theorem checkPQPrefix24_sound {pctx : M847f.ProfileCtxMod.ProfileCtx} (hp : pctx.Valid)
    {N n : ℕ} (hnN : n ≤ N) (hn : n ≤ 536870912) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ 24) {P Q : ℕ}
    (hok : checkPQPrefix24 pctx n (word (2 ^ 24) N f) P Q = true) :
    P = ∑ i ∈ range n, f i ∧ Q = ∑ i ∈ range n, i * f i := by
  unfold checkPQPrefix24 at hok
  simp only [bindNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hN : N = n + (N - n) := by omega
  have hlo : word (2 ^ 24) N f - ((word (2 ^ 24) N f >>> (24 * n)) <<< (24 * n)) =
      word (2 ^ 24) n f := by
    rw [hN]
    exact M847f.ProfileCtxMod.word_sub_shr (w := 24) (l := n) (h := N - n) f (fun i hi => hf i (by omega))
  obtain ⟨hb48, hb48sq, _, _, _, hmask⟩ := hp
  rw [hlo, hb48sq, hb48, hmask] at hok
  rw [M847f.PQProfile.pqTree24_spec M847f.Pipeline.exactPQ48_leaf hn f (fun i hi => hf i (by omega))] at hok
  exact ⟨hok.1.symm, hok.2.symm⟩

end M847f.FastProfile
end


-- ==================== m847f_stage2_24.lean ====================

noncomputable section

namespace M847f.Pipeline
open M847f.Const M847f.FastProfile Finset

def mkProfileCtx : M847f.ProfileCtxMod.ProfileCtx :=
  let b48 := ((1 : ℕ) <<< 48) - 1
  let b48sq := b48 * b48
  let ones48 := (((1 : ℕ) <<< (48 * 65536)) - 1) / b48
  let guard48 := ones48 * ((1 : ℕ) <<< 47)
  let mask24_48 := ones48 * (((1 : ℕ) <<< 24) - 1)
  let mask24_48_4096 := ((((1 : ℕ) <<< (48 * 4096)) - 1) / b48) * (((1 : ℕ) <<< 24) - 1)
  ⟨b48, b48sq, ones48, guard48, mask24_48, mask24_48_4096⟩

theorem mkProfileCtx_valid : mkProfileCtx.Valid := by
  refine ⟨rfl, rfl, ones_eq_word 48 65536 (by decide),
    ones_mul_eq_word 48 65536 _ (by decide),
    ones_mul_eq_word 48 65536 _ (by decide),
    ones_mul_eq_word 48 4096 _ (by decide)⟩

def profileListValid (f : ℕ → ℕ) (n : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ps.length = n ∧
  ∀ p < n, (ps.getD p (0, 0)).1 = ∑ r ∈ range LP, f (p * LP + r) ∧
    ∀ r < LP, f (p * LP + r) ≤ (ps.getD p (0, 0)).2

theorem profileListValid_append {f : ℕ → ℕ} {n1 n2 : ℕ} {ps1 ps2 : List (ℕ × ℕ)}
    (h1 : profileListValid f n1 ps1)
    (h2 : ps2.length = n2 ∧ ∀ p < n2, (ps2.getD p (0, 0)).1 = ∑ r ∈ range LP, f ((n1 + p) * LP + r) ∧
      ∀ r < LP, f ((n1 + p) * LP + r) ≤ (ps2.getD p (0, 0)).2) :
    profileListValid f (n1 + n2) (ps1 ++ ps2) := by
  have hl1 : ps1.length = n1 := h1.1
  refine ⟨by simp [hl1, h2.1], fun p hp => ?_⟩
  by_cases hlt : p < n1
  · have hget : (ps1 ++ ps2).getD p (0, 0) = ps1.getD p (0, 0) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : p < ps1.length)]
    rw [hget]; exact h1.2 p hlt
  · have hget : (ps1 ++ ps2).getD p (0, 0) = ps2.getD (p - n1) (0, 0) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : ps1.length ≤ p), hl1]
    rw [hget]
    have h := h2.2 (p - n1) (by omega)
    rwa [show n1 + (p - n1) = p by omega] at h

theorem profileListValid_of_chunks {f : ℕ → ℕ} {nPer c : ℕ} {ps1 ps2 : List (ℕ × ℕ)}
    (h1 : profileListValid f (c * nPer) ps1)
    (h2 : ps2.length = nPer ∧ ∀ p < nPer, (ps2.getD p (0, 0)).1 = ∑ r ∈ range LP, f (c * (nPer * LP) + p * LP + r) ∧
      ∀ r < LP, f (c * (nPer * LP) + p * LP + r) ≤ (ps2.getD p (0, 0)).2) :
    profileListValid f ((c + 1) * nPer) (ps1 ++ ps2) := by
  have hmul : (c + 1) * nPer = c * nPer + nPer := by ring
  rw [hmul]
  apply profileListValid_append h1
  refine ⟨h2.1, fun p hp => ?_⟩
  have heq : (c * nPer + p) * LP = c * (nPer * LP) + p * LP := by ring
  simpa only [heq] using h2.2 p hp

theorem conv_of_checkBands_lim (lim : ℕ) {f g : ℕ → ℕ} {nA nB nOut : ℕ}
    {psA psB : List (ℕ × ℕ)}
    (hA : profileListValid f nA psA) (hB : profileListValid g nB psB)
    (hA_cov : nOut ≤ nA ∨ ∀ i, nA * LP ≤ i → f i = 0)
    (hB_cov : nOut ≤ nB ∨ ∀ i, nB * LP ≤ i → g i = 0)
    (hchk : M847f.StreamProfile.checkBands lim nOut psA psB = true) :
    ∀ k < nOut * LP, conv f g k < lim := by
  let fT : ℕ → ℕ := fun i => if i < nA * LP then f i else 0
  let gT : ℕ → ℕ := fun j => if j < nB * LP then g j else 0
  let pf : M847f.Profile24.Profile LP fT :=
    { len := psA.length
      sums := fun p => (psA.getD p (0, 0)).1
      maxs := fun p => (psA.getD p (0, 0)).2
      zero_above := fun i hi => by rw [hA.1] at hi; simp [fT, show ¬ i < nA * LP by omega]
      sum_ok := fun p hp => by
        rw [hA.1] at hp; rw [(hA.2 p hp).1]
        apply Finset.sum_le_sum; intro r hr
        have hlt : p * LP + r < nA * LP := by
          have hr' := Finset.mem_range.mp hr
          have : (p + 1) * LP ≤ nA * LP := Nat.mul_le_mul_right LP (by omega)
          rw [Nat.succ_mul] at this; omega
        simp [fT, hlt]
      max_ok := fun p hp r hr => by
        rw [hA.1] at hp
        have hlt : p * LP + r < nA * LP := by
          have : (p + 1) * LP ≤ nA * LP := Nat.mul_le_mul_right LP (by omega)
          rw [Nat.succ_mul] at this; omega
        simp only [fT, hlt, ↓reduceIte]; exact (hA.2 p hp).2 r hr }
  let pg : M847f.Profile24.Profile LP gT :=
    { len := psB.length
      sums := fun p => (psB.getD p (0, 0)).1
      maxs := fun p => (psB.getD p (0, 0)).2
      zero_above := fun i hi => by rw [hB.1] at hi; simp [gT, show ¬ i < nB * LP by omega]
      sum_ok := fun p hp => by
        rw [hB.1] at hp; rw [(hB.2 p hp).1]
        apply Finset.sum_le_sum; intro r hr
        have hlt : p * LP + r < nB * LP := by
          have hr' := Finset.mem_range.mp hr
          have : (p + 1) * LP ≤ nB * LP := Nat.mul_le_mul_right LP (by omega)
          rw [Nat.succ_mul] at this; omega
        simp [gT, hlt]
      max_ok := fun p hp r hr => by
        rw [hB.1] at hp
        have hlt : p * LP + r < nB * LP := by
          have : (p + 1) * LP ≤ nB * LP := Nat.mul_le_mul_right LP (by omega)
          rw [Nat.succ_mul] at this; omega
        simp only [gT, hlt, ↓reduceIte]; exact (hB.2 p hp).2 r hr }
  have hbd := M847f.StreamProfile.checkBands_sound hchk
  intro k hk
  have hkLP : k / LP < nOut := (Nat.div_lt_iff_lt_mul (by decide : 0 < LP)).mpr hk
  have hconv_eq : conv f g k = conv fT gT k := by
    unfold conv; apply Finset.sum_congr rfl; intro v hv
    have hvk := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    have hf_eq : f v.1 = fT v.1 := by
      dsimp only [fT]
      rcases hA_cov with hle | hz
      · simp [lt_of_lt_of_le (by omega : v.1 < nOut * LP) (Nat.mul_le_mul_right LP hle)]
      · by_cases hlt : v.1 < nA * LP
        · simp [hlt]
        · simp [hlt, hz v.1 (by omega)]
    have hg_eq : g v.2 = gT v.2 := by
      dsimp only [gT]
      rcases hB_cov with hle | hz
      · simp [lt_of_lt_of_le (by omega : v.2 < nOut * LP) (Nat.mul_le_mul_right LP hle)]
      · by_cases hlt : v.2 < nB * LP
        · simp [hlt]
        · simp [hlt, hz v.2 (by omega)]
    rw [hf_eq, hg_eq]
  rw [hconv_eq]
  exact lt_of_le_of_lt (M847f.Profile24.Profile.convolution_le (by decide) pf pg k) (hbd (k / LP) hkLP)

theorem hsub_le_conv (L0 a b k : ℕ) (f g : ℕ → ℕ) :
    conv (fun i => if i < L0 then f (L0 * a + i) else 0)
         (fun j => if j < L0 then g (L0 * b + j) else 0) k ≤
      conv f g (L0 * (a + b) + k) := by
  unfold conv
  have hfilt : (∑ v ∈ antidiagonal k,
      (if v.1 < L0 then f (L0 * a + v.1) else 0) * (if v.2 < L0 then g (L0 * b + v.2) else 0)) =
      ∑ v ∈ (antidiagonal k).filter (fun v => v.1 < L0 ∧ v.2 < L0),
        f (L0 * a + v.1) * g (L0 * b + v.2) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro v _
    by_cases h1 : v.1 < L0 <;> by_cases h2 : v.2 < L0 <;> simp [h1, h2]
  rw [hfilt]
  let img := ((antidiagonal k).filter (fun v => v.1 < L0 ∧ v.2 < L0)).image
    (fun v => (L0 * a + v.1, L0 * b + v.2))
  have heq : ∑ v ∈ (antidiagonal k).filter (fun v => v.1 < L0 ∧ v.2 < L0),
      f (L0 * a + v.1) * g (L0 * b + v.2) = ∑ u ∈ img, f u.1 * g u.2 := by
    symm
    refine Finset.sum_image (fun x _ y _ hxy => Prod.ext ?_ ?_)
    · have := congrArg Prod.fst hxy; omega
    · have := congrArg Prod.snd hxy; omega
  rw [heq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hvk := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hv).1
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; linarith)
  · intro _ _ _; exact Nat.zero_le _

def truncLow24S (n w : ℕ) : ℕ :=
  bindNat w fun w => w - ((w >>> (24 * n)) <<< (24 * n))

theorem truncLow24S_eq_mod (n w : ℕ) :
    truncLow24S n w = w % ((1 : ℕ) <<< (24 * n)) := by
  unfold truncLow24S; rw [bindNat_eq]
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h := Nat.div_add_mod w (2 ^ (24 * n))
  rw [Nat.mul_comm] at h; omega

def mulSplitN (L0 wA wB : ℕ) : ℕ × ℕ :=
  bindNat (wA * wB) fun p =>
  let hi := p >>> (24 * L0)
  (p - (hi <<< (24 * L0)), hi)

def mulLowN (L0 wA wB : ℕ) : ℕ :=
  truncLow24S L0 (wA * wB)

def mulHighN (L0 wA wB : ℕ) : ℕ :=
  (wA * wB) >>> (24 * L0)

theorem mulSplitN_spec {L0 : ℕ} {f g : ℕ → ℕ} {a b : ℕ}
    (hbd : ∀ k < 2 * L0, conv f g (L0 * (a + b) + k) < 2 ^ 24) :
    let res := mulSplitN L0 (word (2 ^ 24) L0 (fun r => f (L0 * a + r))) (word (2 ^ 24) L0 (fun r => g (L0 * b + r)))
    let hsub := fun k => conv (fun i => if i < L0 then f (L0 * a + i) else 0)
                              (fun j => if j < L0 then g (L0 * b + j) else 0) k
    res.1 = word (2 ^ 24) L0 (fun r => hsub r) ∧
    res.2 = word (2 ^ 24) L0 (fun r => hsub (L0 + r)) := by
  dsimp only
  have heq : mulSplitN L0 (word (2 ^ 24) L0 (fun r => f (L0 * a + r))) (word (2 ^ 24) L0 (fun r => g (L0 * b + r))) =
      ((word (2 ^ 24) L0 (fun r => f (L0 * a + r)) * word (2 ^ 24) L0 (fun r => g (L0 * b + r))) % ((1 : ℕ) <<< (24 * L0)),
       (word (2 ^ 24) L0 (fun r => f (L0 * a + r)) * word (2 ^ 24) L0 (fun r => g (L0 * b + r))) >>> (24 * L0)) := by
    unfold mulSplitN; rw [bindNat_eq]
    exact Prod.ext (by
      have := truncLow24S_eq_mod L0 (word (2 ^ 24) L0 (fun r => f (L0 * a + r)) * word (2 ^ 24) L0 (fun r => g (L0 * b + r)))
      unfold truncLow24S at this; rw [bindNat_eq] at this; exact this) rfl
  rw [heq]
  exact M847f.Stage2.word_mul_split_exact
    (fun b0 n0 m0 f0 g0 => M847f.BlockMul.word_mul_eq_conv b0 n0 m0 f0 g0)
    (fun r => f (L0 * a + r)) (fun r => g (L0 * b + r))
    (fun k hk => lt_of_le_of_lt (hsub_le_conv L0 a b k f g) (hbd k hk))

theorem mulLowN_spec {L0 : ℕ} {f g : ℕ → ℕ} {a b : ℕ}
    (hbd : ∀ k < L0, conv f g (L0 * (a + b) + k) < 2 ^ 24) :
    let hsub := fun k => conv (fun i => if i < L0 then f (L0 * a + i) else 0)
                              (fun j => if j < L0 then g (L0 * b + j) else 0) k
    mulLowN L0 (word (2 ^ 24) L0 (fun r => f (L0 * a + r))) (word (2 ^ 24) L0 (fun r => g (L0 * b + r))) =
      word (2 ^ 24) L0 (fun r => hsub r) := by
  have h1 := M847f.Stage2.word_mul_mod_low
    (fun b0 n0 m0 f0 g0 => M847f.BlockMul.word_mul_eq_conv b0 n0 m0 f0 g0)
    (fun r => f (L0 * a + r)) (fun r => g (L0 * b + r))
    (fun k hk => lt_of_le_of_lt (hsub_le_conv L0 a b k f g) (hbd k hk))
  rw [mulLowN, truncLow24S_eq_mod, h1]
  apply M847f.BaseSieve.word_congr; intro r hr
  unfold conv; apply Finset.sum_congr rfl; intro v hv
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  simp [show v.1 < L0 by omega, show v.2 < L0 by omega]

theorem mulHighN_spec {L0 : ℕ} {f g : ℕ → ℕ} {a b : ℕ}
    (hbd : ∀ k < 2 * L0, conv f g (L0 * (a + b) + k) < 2 ^ 24) :
    let hsub := fun k => conv (fun i => if i < L0 then f (L0 * a + i) else 0)
                              (fun j => if j < L0 then g (L0 * b + j) else 0) k
    mulHighN L0 (word (2 ^ 24) L0 (fun r => f (L0 * a + r))) (word (2 ^ 24) L0 (fun r => g (L0 * b + r))) =
      word (2 ^ 24) L0 (fun r => hsub (L0 + r)) := by
  have h := (mulSplitN_spec (L0 := L0) (f := f) (g := g) (a := a) (b := b) hbd).2
  unfold mulSplitN at h; rw [bindNat_eq] at h; exact h

/-- 48-bit even/odd-lane split multiplication for the 7 fine + 4 coarse pairs where block-level checkBands >= 2^24! -/
def mkMask24_48 (M0 : ℕ) : ℕ :=
  ((((1 : ℕ) <<< (48 * M0)) - 1) / (((1 : ℕ) <<< 48) - 1)) * (((1 : ℕ) <<< 24) - 1)

theorem mkMask24_48_eq (M0 : ℕ) : mkMask24_48 M0 = word (2 ^ 48) M0 (fun _ => 2 ^ 24 - 1) :=
  ones_mul_eq_word 48 M0 _ (by decide)

def mul24SafeSplit (M0 m24 wA wB : ℕ) : Bool × ℕ × ℕ :=
  bindNat (wA &&& m24) fun ae =>
  bindNat ((wA >>> 24) &&& m24) fun ao =>
  bindNat (wB &&& m24) fun be =>
  bindNat ((wB >>> 24) &&& m24) fun bo =>
  bindNat (ae * be + ((ao * bo) <<< 48)) fun ev =>
  bindNat (ae * bo + ao * be) fun od =>
  let sh := 48 * M0
  let hiMask := m24 <<< 24
  bindNat (ev >>> sh) fun evHi =>
  bindNat (ev - (evHi <<< sh)) fun evLo =>
  bindNat (od >>> sh) fun odHi =>
  bindNat (od - (odHi <<< sh)) fun odLo =>
  if (evLo &&& hiMask) == 0 && (odLo &&& hiMask) == 0 &&
     (evHi &&& hiMask) == 0 && (odHi &&& hiMask) == 0 then
    (true, evLo + (odLo <<< 24), evHi + (odHi <<< 24))
  else (false, 0, 0)

theorem mul24SafeSplit_spec {M0 : ℕ} (hM0 : 0 < M0) {f g : ℕ → ℕ} {a b : ℕ}
    (hf : ∀ r < 2 * M0, f (2 * M0 * a + r) < 2 ^ 24)
    (hg : ∀ r < 2 * M0, g (2 * M0 * b + r) < 2 ^ 24)
    (hbd48 : ∀ k < 4 * M0, conv f g (2 * M0 * (a + b) + k) < 2 ^ 48)
    {lo hi : ℕ}
    (hok : mul24SafeSplit M0 (mkMask24_48 M0)
      (word (2 ^ 24) (2 * M0) (fun r => f (2 * M0 * a + r)))
      (word (2 ^ 24) (2 * M0) (fun r => g (2 * M0 * b + r))) = (true, lo, hi)) :
    let hsub := fun k => conv (fun i => if i < 2 * M0 then f (2 * M0 * a + i) else 0)
                              (fun j => if j < 2 * M0 then g (2 * M0 * b + j) else 0) k
    lo = word (2 ^ 24) (2 * M0) (fun r => hsub r) ∧
    hi = word (2 ^ 24) (2 * M0) (fun r => hsub (2 * M0 + r)) ∧
    ∀ k < 4 * M0, hsub k < 2 ^ 24 := by
  intro hsub
  have hm24 := mkMask24_48_eq M0
  have hhiMask : mkMask24_48 M0 <<< 24 = word (2 ^ 48) M0 (fun _ => (2 ^ 24 - 1) <<< 24) := by
    rw [hm24, Nat.shiftLeft_eq, M847f.BaseSieve.word_mul_right]
    apply M847f.BaseSieve.word_congr; intro _ _; rw [Nat.shiftLeft_eq]
  have hsafe := M847f.Stage2.mul24Safe_spec
    (fun b0 n0 m0 f0 g0 => M847f.BlockMul.word_mul_eq_conv b0 n0 m0 f0 g0)
    hM0 (fun r => f (2 * M0 * a + r)) (fun r => g (2 * M0 * b + r)) hf hg
  dsimp only [M847f.Stage2.mul24Safe] at hsafe
  have hbd_sub : ∀ k < 4 * M0, hsub k < 2 ^ 48 := fun k hk =>
    lt_of_le_of_lt (hsub_le_conv (2 * M0) a b k f g) (hbd48 k hk)
  unfold mul24SafeSplit at hok
  simp only [bindNat_eq] at hok
  rw [hm24] at hok
  rw [hsafe.1, hsafe.2] at hok
  have h2M : 2 * M0 = M0 + M0 := by omega
  have hev_sp := M847f.ProfileCtxMod.word_mod_split (w := 48) (l := M0) (h := M0)
    (fun r => hsub (2 * r)) (fun r hr => hbd_sub (2 * r) (by omega))
  have hev_lo := M847f.ProfileCtxMod.word_sub_shr (w := 48) (l := M0) (h := M0)
    (fun r => hsub (2 * r)) (fun r hr => hbd_sub (2 * r) (by omega))
  have hod_sp := M847f.ProfileCtxMod.word_mod_split (w := 48) (l := M0) (h := M0)
    (fun r => hsub (2 * r + 1)) (fun r hr => hbd_sub (2 * r + 1) (by omega))
  have hod_lo := M847f.ProfileCtxMod.word_sub_shr (w := 48) (l := M0) (h := M0)
    (fun r => hsub (2 * r + 1)) (fun r hr => hbd_sub (2 * r + 1) (by omega))
  rw [← h2M] at hev_sp hev_lo hod_sp hod_lo
  rw [hev_lo, hev_sp.2, hod_lo, hod_sp.2, ← hm24, hhiMask] at hok
  split_ifs at hok with hchk
  · simp only [Prod.mk.injEq, true_and] at hok
    obtain ⟨rfl, rfl⟩ := hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨he1, ho1⟩, he2⟩, ho2⟩ := hchk
    have hrec_lo := M847f.Stage2.mul24Safe_recombine (N := M0) hsub rfl rfl
      (fun k hk => hbd_sub k (by omega)) he1 ho1
    have hev_hi_eq : word (2 ^ 48) M0 (fun j => hsub (2 * (M0 + j))) =
        word (2 ^ 48) M0 (fun j => hsub (2 * M0 + 2 * j)) :=
      M847f.BaseSieve.word_congr (fun j _ => congrArg hsub (by ring))
    have hod_hi_eq : word (2 ^ 48) M0 (fun j => hsub (2 * (M0 + j) + 1)) =
        word (2 ^ 48) M0 (fun j => hsub (2 * M0 + (2 * j + 1))) :=
      M847f.BaseSieve.word_congr (fun j _ => congrArg hsub (by ring))
    have hrec_hi := M847f.Stage2.mul24Safe_recombine (N := M0) (fun r => hsub (2 * M0 + r))
      hev_hi_eq hod_hi_eq (fun k hk => hbd_sub (2 * M0 + k) (by omega)) he2 ho2
    refine ⟨hrec_lo.1, hrec_hi.1, fun k hk => ?_⟩
    by_cases hlt : k < 2 * M0
    · exact hrec_lo.2 k hlt
    · have := hrec_hi.2 (k - 2 * M0) (by omega)
      rwa [show 2 * M0 + (k - 2 * M0) = k by omega] at this
  · simp at hok

def mul24SafeLow (M0 m24 wA wB : ℕ) : Bool × ℕ :=
  let r := mul24SafeSplit M0 m24 wA wB
  (r.1, r.2.1)

/-- Stream24 concatenation of two adjacent `Stream24` lists (used to span chunk boundaries cleanly!). -/
theorem stream24_valid_of_splitRange {f : ℕ → ℕ} {chunkLen nBlks baseIdx blockBins startBlk count : ℕ}
    (hchunk : chunkLen = nBlks * blockBins) (hbb : 0 < blockBins)
    (hlim : startBlk + count ≤ nBlks) (hcnt : count ≤ 4096)
    (hbd : ∀ i < chunkLen, f (baseIdx + i) < 2 ^ 24) :
    let blks := M847f.StreamProfile.splitRange24 blockBins startBlk count
      (word (2 ^ 24) chunkLen (fun i => f (baseIdx + i)))
    blks.length = count ∧
    ∀ k < count, blks.getD k 0 = word (2 ^ 24) blockBins (fun r => f (baseIdx + (startBlk + k) * blockBins + r)) := by
  subst hchunk
  have _ := hbb
  have hsp := M847f.StreamProfile.splitRange24_spec blockBins startBlk count nBlks baseIdx f hlim hcnt hbd
  refine ⟨hsp.1, fun k hk => ?_⟩
  rw [hsp.2 k hk]
  apply M847f.BaseSieve.word_congr; intro r _
  congr 1; ring

theorem stream24_valid_append {f : ℕ → ℕ} {base blockBins n1 n2 : ℕ} {b1 b2 : List ℕ}
    (hbb : 0 < blockBins)
    (h1 : b1.length = n1 ∧ ∀ k < n1, b1.getD k 0 = word (2 ^ 24) blockBins (fun r => f (base + k * blockBins + r)))
    (h2 : b2.length = n2 ∧ ∀ k < n2, b2.getD k 0 = word (2 ^ 24) blockBins (fun r => f (base + (n1 + k) * blockBins + r)))
    (hbd : ∀ i, base ≤ i → i < base + (n1 + n2) * blockBins → f i < 2 ^ 24) :
    M847f.StreamProfile.Stream24.Valid f ⟨blockBins, base, b1 ++ b2⟩ := by
  have hl1 : b1.length = n1 := h1.1
  refine ⟨hbb, ?_, ?_⟩
  · intro i hlo hhi
    simp only [List.length_append, hl1, h2.1] at hhi
    exact hbd i hlo hhi
  · intro k hk
    simp only [List.length_append, hl1, h2.1] at hk
    by_cases hk1 : k < n1
    · have hget : (b1 ++ b2).getD k 0 = b1.getD k 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < b1.length)]
      rw [hget]; exact h1.2 k hk1
    · have hget : (b1 ++ b2).getD k 0 = b2.getD (k - n1) 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : b1.length ≤ k), hl1]
      rw [hget]
      have h := h2.2 (k - n1) (by omega)
      rwa [show n1 + (k - n1) = k by omega] at h

-- Stream24 exact block boundaries (65536 fine, 16384 coarse; L = 316 * 65536, Lc = 632 * 16384)
def st2Base : ℕ := 11 * L + 9 * 65536
def st2End : ℕ := st2Base + 860 * 65536
def st3Base : ℕ := 8 * L + 255 * 65536
def st3End : ℕ := st3Base + 860 * 65536
def st4Base : ℕ := 6 * L + 184 * 65536
def st4End : ℕ := st4Base + 860 * 65536
def st5Base : ℕ := 4 * L + 114 * 65536
def st5End : ℕ := st5Base + 860 * 65536
def st6Base : ℕ := 1 * Lc + 43 * 16384
def st6End : ℕ := st6Base + 860 * 16384
def st7Base : ℕ := 0
def st7End : ℕ := 833 * 16384
def st8Base : ℕ := 0
def st8End : ℕ := 130 * 16384

structure PowerData where
  P2Up : ℕ
  Q2Up : ℕ
  P3Up : ℕ
  Q3Up : ℕ
  P4Up : ℕ
  Q4Up : ℕ
  P5Up : ℕ
  Q5Up : ℕ
  P6Up : ℕ
  Q6Up : ℕ
  P2Lo : ℕ
  Q2Lo : ℕ
  P3Lo : ℕ
  Q3Lo : ℕ
  P4Lo : ℕ
  Q4Lo : ℕ
  P5Lo : ℕ
  Q5Lo : ℕ
  P6Lo : ℕ
  Q6Lo : ℕ
  st2 : M847f.StreamProfile.Stream24
  st3 : M847f.StreamProfile.Stream24
  st4 : M847f.StreamProfile.Stream24
  st5 : M847f.StreamProfile.Stream24
  st6 : M847f.StreamProfile.Stream24
  st7 : M847f.StreamProfile.Stream24
  st8 : M847f.StreamProfile.Stream24

def initPos2Up : ℕ := jMin - 2 * off - 1
def initPos3Up : ℕ := jMin - 3 * off + 1
def initPos4Up : ℕ := jMin - 4 * off - 3
def initPos5Up : ℕ := jMin - 5 * off + 1
def initPos6Up : ℕ := (jMin - 6 * off - 24) / 4 + 1

def initPos2Lo : ℕ := (jMin - 2) - 2 * off + 1
def initPos3Lo : ℕ := (jMin - 2) - 3 * off - 2
def initPos4Lo : ℕ := (jMin - 2) - 4 * off + 1
def initPos5Lo : ℕ := (jMin - 2) - 5 * off - 4
def initPos6Lo : ℕ := ((jMin - 2) - 6 * off) / 4 + 1

def PowerData.Valid (pd : PowerData) : Prop :=
  pd.P2Up = ∑ i ∈ range initPos2Up, fk 2 i ∧ pd.Q2Up = ∑ i ∈ range initPos2Up, i * fk 2 i ∧
  pd.P3Up = ∑ i ∈ range initPos3Up, fk 3 i ∧ pd.Q3Up = ∑ i ∈ range initPos3Up, i * fk 3 i ∧
  pd.P4Up = ∑ i ∈ range initPos4Up, fk 4 i ∧ pd.Q4Up = ∑ i ∈ range initPos4Up, i * fk 4 i ∧
  pd.P5Up = ∑ i ∈ range initPos5Up, fk 5 i ∧ pd.Q5Up = ∑ i ∈ range initPos5Up, i * fk 5 i ∧
  pd.P6Up = ∑ i ∈ range initPos6Up, gk 6 i ∧ pd.Q6Up = ∑ i ∈ range initPos6Up, (4 * i) * gk 6 i ∧
  pd.P2Lo = ∑ i ∈ range initPos2Lo, fk 2 i ∧ pd.Q2Lo = ∑ i ∈ range initPos2Lo, i * fk 2 i ∧
  pd.P3Lo = ∑ i ∈ range initPos3Lo, fk 3 i ∧ pd.Q3Lo = ∑ i ∈ range initPos3Lo, i * fk 3 i ∧
  pd.P4Lo = ∑ i ∈ range initPos4Lo, fk 4 i ∧ pd.Q4Lo = ∑ i ∈ range initPos4Lo, i * fk 4 i ∧
  pd.P5Lo = ∑ i ∈ range initPos5Lo, fk 5 i ∧ pd.Q5Lo = ∑ i ∈ range initPos5Lo, i * fk 5 i ∧
  pd.P6Lo = ∑ i ∈ range initPos6Lo, gk 6 i ∧ pd.Q6Lo = ∑ i ∈ range initPos6Lo, (4 * i) * gk 6 i ∧
  pd.st2.Valid (fk 2) ∧ pd.st2.baseIdx = st2Base ∧ pd.st2.blockBins = 65536 ∧ pd.st2.blocks.length = 860 ∧
  pd.st3.Valid (fk 3) ∧ pd.st3.baseIdx = st3Base ∧ pd.st3.blockBins = 65536 ∧ pd.st3.blocks.length = 860 ∧
  pd.st4.Valid (fk 4) ∧ pd.st4.baseIdx = st4Base ∧ pd.st4.blockBins = 65536 ∧ pd.st4.blocks.length = 860 ∧
  pd.st5.Valid (fk 5) ∧ pd.st5.baseIdx = st5Base ∧ pd.st5.blockBins = 65536 ∧ pd.st5.blocks.length = 860 ∧
  pd.st6.Valid (gk 6) ∧ pd.st6.baseIdx = st6Base ∧ pd.st6.blockBins = 16384 ∧ pd.st6.blocks.length = 860 ∧
  pd.st7.Valid (gk 7) ∧ pd.st7.baseIdx = st7Base ∧ pd.st7.blockBins = 16384 ∧ pd.st7.blocks.length = 833 ∧
  pd.st8.Valid (gk 8) ∧ pd.st8.baseIdx = st8Base ∧ pd.st8.blockBins = 16384 ∧ pd.st8.blocks.length = 130

end M847f.Pipeline
end


-- ==================== m847f_pipeline_walk.lean ====================

noncomputable section

namespace M847f.PipelineWalk
open M847f.Const M847f.Pipeline M847f.ProfileCtxMod M847f.StreamProfile M847f.PQProfile
open M847f.TileBound M847f.MobProfile M847f.RoughMobius Finset

-- ==================== GridCtx (24-bit) & Positions ====================

structure GridCtx where
  b96 : ℕ
  cap96 : ℕ
  ones96 : ℕ
  guard96 : ℕ
  idx96 : ℕ
  mask24_96 : ℕ
  sm48_96 : List ℕ
  sm24_192 : List ℕ
  bm0 : ℕ
  bm1 : ℕ
  bm2 : ℕ
  bm3 : ℕ
  bm4 : ℕ
  bm5 : ℕ
  bm6 : ℕ
  bm7 : ℕ
  bm8 : ℕ
  bm9 : ℕ
  logBLo56 : ℕ
  logBHi56 : ℕ
  P1 : ℕ
  Q1 : ℕ
  wcB : ℕ

def cap96Val : ℕ := (1 : ℕ) <<< (96 * 1024)

private theorem cap96Val_pow : ((1 : ℕ) <<< (96 * 1024)) = (2 ^ 96) ^ 1024 := by
  rw [Nat.one_shiftLeft, pow_mul]

def mkGridCtx (bd : BaseData) : GridCtx :=
  let b96 := ((1 : ℕ) <<< 96) - 1
  let cap96 := cap96Val
  let ones96 := (cap96 - 1) / b96
  let guard96 := ones96 * ((1 : ℕ) <<< 95)
  let idx96 := ((1024 * cap96 - ones96) / b96) - ones96
  let mask24_96 := ones96 * (((1 : ℕ) <<< 24) - 1)
  { b96 := b96
    cap96 := cap96
    ones96 := ones96
    guard96 := guard96
    idx96 := idx96
    mask24_96 := mask24_96
    sm48_96 := spreadMasks 48 96 10 10
    sm24_192 := spreadMasks 24 192 9 9
    bm0 := M847f.Spread96.bitMask10 0
    bm1 := M847f.Spread96.bitMask10 1
    bm2 := M847f.Spread96.bitMask10 2
    bm3 := M847f.Spread96.bitMask10 3
    bm4 := M847f.Spread96.bitMask10 4
    bm5 := M847f.Spread96.bitMask10 5
    bm6 := M847f.Spread96.bitMask10 6
    bm7 := M847f.Spread96.bitMask10 7
    bm8 := M847f.Spread96.bitMask10 8
    bm9 := M847f.Spread96.bitMask10 9
    logBLo56 := 34 * M847f.RoundedLog.log2Lo56
    logBHi56 := 34 * M847f.RoundedLog.log2Hi56
    P1 := bd.P1
    Q1 := bd.Q1
    wcB := bd.wcB }

def GridCtx.Valid (gctx : GridCtx) (bd : BaseData) : Prop :=
  gctx.b96 = ((1 : ℕ) <<< 96) - 1 ∧
  gctx.cap96 = (1 : ℕ) <<< (96 * 1024) ∧
  gctx.ones96 = word (2 ^ 96) 1024 (fun _ => 1) ∧
  gctx.guard96 = word (2 ^ 96) 1024 (fun _ => 2 ^ 95) ∧
  gctx.idx96 = word (2 ^ 96) 1024 (fun u => u) ∧
  gctx.mask24_96 = word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) ∧
  gctx.sm48_96 = spreadMasks 48 96 10 10 ∧
  gctx.sm24_192 = spreadMasks 24 192 9 9 ∧
  gctx.bm0 = M847f.Spread96.bitMask10 0 ∧ gctx.bm1 = M847f.Spread96.bitMask10 1 ∧
  gctx.bm2 = M847f.Spread96.bitMask10 2 ∧ gctx.bm3 = M847f.Spread96.bitMask10 3 ∧
  gctx.bm4 = M847f.Spread96.bitMask10 4 ∧ gctx.bm5 = M847f.Spread96.bitMask10 5 ∧
  gctx.bm6 = M847f.Spread96.bitMask10 6 ∧ gctx.bm7 = M847f.Spread96.bitMask10 7 ∧
  gctx.bm8 = M847f.Spread96.bitMask10 8 ∧ gctx.bm9 = M847f.Spread96.bitMask10 9 ∧
  gctx.logBLo56 = 34 * M847f.RoundedLog.log2Lo56 ∧
  gctx.logBHi56 = 34 * M847f.RoundedLog.log2Hi56 ∧
  gctx.P1 = bd.P1 ∧ gctx.Q1 = bd.Q1 ∧ gctx.wcB = bd.wcB

theorem mkGridCtx_valid (bd : BaseData) : (mkGridCtx bd).Valid bd := by
  have hones : (cap96Val - 1) / (((1 : ℕ) <<< 96) - 1) = word (2 ^ 96) 1024 (fun _ => 1) := by
    unfold cap96Val; exact ones_eq_word 96 1024 (by decide)
  refine ⟨rfl, rfl, hones,
    by dsimp only [mkGridCtx, cap96Val]; exact ones_mul_eq_word 96 1024 _ (by decide),
    ?_,
    by dsimp only [mkGridCtx, cap96Val]; exact ones_mul_eq_word 96 1024 _ (by decide),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hi := M847f.PackedRank.indices 1024 (2 ^ 96) (by decide)
  have h2 : (1 : ℕ) <<< 96 = 2 ^ 96 := Nat.one_shiftLeft 96
  dsimp only [mkGridCtx, cap96Val]
  rw [cap96Val_pow, h2]
  exact hi

def rK7Up : ℕ := 878486
def rK8Up : ℕ := 23898022
def rK7Lo : ℕ := 878501
def rK8Lo : ℕ := 23898007

def pos2Up (r : ℕ) : ℕ := (jMin + 2 * r) - 2 * off - 1
def pos3Up (r : ℕ) : ℕ := (jMin + 2 * r) - 3 * off + 1
def pos4Up (r : ℕ) : ℕ := (jMin + 2 * r) - 4 * off - 3
def pos5Up (r : ℕ) : ℕ := (jMin + 2 * r) - 5 * off + 1
def pos6Up (r : ℕ) : ℕ := ((jMin + 2 * r) - 6 * off - 24) / 4 + 1
def pos7Up (r : ℕ) : ℕ := if 7 * off ≤ jMin + 2 * r then ((jMin + 2 * r) - 7 * off) / 4 + 1 else 0
def pos8Up (r : ℕ) : ℕ := if 8 * off + 32 ≤ jMin + 2 * r then ((jMin + 2 * r) - 8 * off - 32) / 4 + 1 else 0

def pos2Lo (r : ℕ) : ℕ := (jMin + 2 * r - 2) - 2 * off + 1
def pos3Lo (r : ℕ) : ℕ := (jMin + 2 * r - 2) - 3 * off - 2
def pos4Lo (r : ℕ) : ℕ := (jMin + 2 * r - 2) - 4 * off + 1
def pos5Lo (r : ℕ) : ℕ := (jMin + 2 * r - 2) - 5 * off - 4
def pos6Lo (r : ℕ) : ℕ := ((jMin + 2 * r - 2) - 6 * off) / 4 + 1
def pos7Lo (r : ℕ) : ℕ := if 7 * off + 28 ≤ jMin + 2 * r - 2 then ((jMin + 2 * r - 2) - 7 * off - 28) / 4 + 1 else 0
def pos8Lo (r : ℕ) : ℕ := if 8 * off ≤ jMin + 2 * r - 2 then ((jMin + 2 * r - 2) - 8 * off) / 4 + 1 else 0

-- ==================== Shared Helpers ====================

private theorem expHalf_node_bounds {j : ℕ} (hj : j / R < 16384) :
    let b := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j
    b.1 ≤ M847f.MonotonicityBridge.node j ∧ M847f.MonotonicityBridge.node j ≤ b.2 := by
  have h := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
    (fun r hr => M847f.MicroAnchor.rowAnchor_bounds hr) hj
  exact ⟨Nat.le_floor h.1, Nat.floor_le_of_le h.2⟩

private theorem logB_bounds56 :
    ((34 * M847f.RoundedLog.log2Lo56 : ℕ) : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) ∧
    (Q56 : ℝ) * Real.log (B : ℝ) ≤ ((34 * M847f.RoundedLog.log2Hi56 : ℕ) : ℝ) := by
  have hB : (B : ℝ) = (2 : ℝ) ^ (34 : ℕ) := by norm_num [B]
  rw [hB, Real.log_pow]
  have h2 := M847f.RoundedLog.log2_bounds56
  push_cast
  constructor <;> linarith [h2.1, h2.2]

private theorem lg_D_large_eq (w B0 n : ℕ) :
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

private theorem mobius_const_of_zero {mu : ℕ → ℤ} {D1 D2 : ℕ} (hle : D1 ≤ D2)
    (hz : ∀ d, D1 < d → d ≤ D2 → mu d = 0) :
    M847f.LargeGrouped.H_real mu D2 = H_real mu D1 ∧
    M847f.LargeGrouped.M_real mu D2 = M_real mu D1 ∧
    M847f.LargeGrouped.L_real mu D2 = L_real mu D1 ∧
    M847f.LargeGrouped.A_real mu D2 = A_real mu D1 ∧
    M847f.LargeGrouped.AL_real mu D2 = AL_real mu D1 := by
  have hsum : ∀ (f : ℕ → ℝ), (∀ d, D1 < d → d ≤ D2 → f d = 0) →
      ∑ d ∈ Icc 1 D2, f d = ∑ d ∈ Icc 1 D1, f d := fun f hf => by
    symm; apply Finset.sum_subset (Finset.Icc_subset_Icc_right hle)
    intro d hd hnot; simp only [Finset.mem_Icc] at hd hnot
    exact hf d (by omega) hd.2
  refine ⟨hsum _ (fun d h1 h2 => by simp [hz d h1 h2]),
    hsum _ (fun d h1 h2 => by simp [hz d h1 h2]),
    hsum _ (fun d h1 h2 => by simp [hz d h1 h2]),
    hsum _ (fun d h1 h2 => by simp [hz d h1 h2]),
    hsum _ (fun d h1 h2 => by simp [hz d h1 h2])⟩

private theorem sum_range_two_mul_pair (f : ℕ → ℕ) (p : ℕ) :
    ∀ m, (∑ i ∈ range (2 * (m + 1)), f (p + i) = ∑ v ∈ range (m + 1), (f (p + 2 * v) + f (p + 2 * v + 1))) ∧
      (∑ i ∈ range (2 * (m + 1)), (p + i) * f (p + i) =
        ∑ v ∈ range (m + 1), ((p + 2 * v) * f (p + 2 * v) + (p + 2 * v + 1) * f (p + 2 * v + 1))) := by
  intro m
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ m ih =>
    have h2 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by ring
    constructor
    · rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih.1]
      simp only [Nat.add_assoc]
    · rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih.2]
      simp only [Nat.add_assoc]

private theorem word24_as_word48 (n : ℕ) (f : ℕ → ℕ) :
    word (2 ^ 24) (2 * n) f = word (2 ^ 48) n (fun u => f (2 * u) + 2 ^ 24 * f (2 * u + 1)) := by
  induction n with
  | zero => simp [word]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, M847f.Stage1.word_split, ih]
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, Nat.mul_one, pow_one]
    have hpow : (2 ^ 24 : ℕ) ^ (2 * m) = (2 ^ 48) ^ m := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hpow]; ring

private theorem word_mod_low24 {N n : ℕ} (hn : n ≤ N) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ 24) :
    word (2 ^ 24) N f % ((1 : ℕ) <<< (24 * n)) = word (2 ^ 24) n f := by
  have hN : N = n + (N - n) := by omega
  rw [hN]
  exact (M847f.ProfileCtxMod.word_mod_split (w := 24) (l := n) (h := N - n) f (fun i hi => hf i (by omega))).1

private theorem pair96_lo_hi_24 {n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < 2 * n, f i < 2 ^ 24) :
    let w := word (2 ^ 96) n (fun u => f (2 * u) + 2 ^ 24 * f (2 * u + 1))
    let m24 := word (2 ^ 96) n (fun _ => 2 ^ 24 - 1)
    w &&& m24 = word (2 ^ 96) n (fun u => f (2 * u)) ∧
    (w >>> 24) &&& m24 = word (2 ^ 96) n (fun u => f (2 * u + 1)) := by
  intro w m24
  have hB : ∀ u < n, f (2 * u) + 2 ^ 24 * f (2 * u + 1) < 2 ^ 96 := fun u hu => by
    have a0 := hf (2 * u) (by omega); have a1 := hf (2 * u + 1) (by omega); omega
  constructor
  · rw [M847f.BaseSieve.word_and (w := 96) (by decide) _ _ hB (fun _ _ => by decide)]
    apply M847f.BaseSieve.word_congr; intro u hu
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf (2 * u) (by omega))]
  · rw [M847f.BaseSieve.word_shr_and (w := 96) (s := 24) (k := 24) (by decide) (by decide) _ hB]
    apply M847f.BaseSieve.word_congr; intro u hu
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 24),
      Nat.div_eq_of_lt (hf (2 * u) (by omega)), Nat.zero_add, Nat.mod_eq_of_lt (hf (2 * u + 1) (by omega))]

private theorem slice_2048_lo_hi_24 {f : ℕ → ℕ} {st st' : Stream24} {p raw : ℕ}
    (hv : st.Valid f) (hge : st.baseIdx ≤ p) (hbb : st.blockBins = 65536)
    (hbd : p + 2048 ≤ st.baseIdx + st.blocks.length * st.blockBins)
    (hsl : st.slice p 2048 = (st', raw)) :
    st'.Valid f ∧ st'.baseIdx ≤ p ∧ st'.blockBins = 65536 ∧
    st'.baseIdx + st'.blocks.length * st'.blockBins = st.baseIdx + st.blocks.length * st.blockBins ∧
    raw = word (2 ^ 24) 2048 (fun i => f (p + i)) ∧
    (∀ i < 2048, f (p + i) < 2 ^ 24) ∧
    let w := M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw
    let m24 := word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1)
    w &&& m24 = word (2 ^ 96) 1024 (fun v => f (p + 2 * v)) ∧
    (w >>> 24) &&& m24 = word (2 ^ 96) 1024 (fun v => f (p + 2 * v + 1)) := by
  have hs := Stream24.slice_spec hv hge (by omega) hbd
  rw [hsl] at hs; dsimp only at hs
  obtain ⟨hv', hbb', htot', hbase', hraw⟩ := hs
  have hlt24 : ∀ i < 2048, f (p + i) < 2 ^ 24 := fun i hi => hv.2.1 (p + i) (by omega) (by omega)
  have h48 : raw = word (2 ^ 48) 1024 (fun v => f (p + 2 * v) + 2 ^ 24 * f (p + 2 * v + 1)) := by
    rw [hraw]
    have h := word24_as_word48 1024 (fun i => f (p + i))
    rw [show 2 * 1024 = 2048 by decide] at h; rw [h]
    apply M847f.BaseSieve.word_congr; intro v _; simp only [Nat.add_assoc]
  have hsp : M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw =
      word (2 ^ 96) 1024 (fun v => f (p + 2 * v) + 2 ^ 24 * f (p + 2 * v + 1)) := by
    rw [h48]
    exact spreadLoop_spec (Win := 48) (Wout := 96) (D := 10) (by decide) (by decide)
      (fun v => f (p + 2 * v) + 2 ^ 24 * f (p + 2 * v + 1)) (fun v hv => by
        have a0 := hlt24 (2 * v) (by omega); have a1 := hlt24 (2 * v + 1) (by omega); rw [← Nat.add_assoc] at a1; omega)
  have hpair := pair96_lo_hi_24 (n := 1024) (fun i => f (p + i)) hlt24
  dsimp only at hpair
  have hp1 : word (2 ^ 96) 1024 (fun u => f (p + 2 * u) + 2 ^ 24 * f (p + (2 * u + 1))) =
      word (2 ^ 96) 1024 (fun v => f (p + 2 * v) + 2 ^ 24 * f (p + 2 * v + 1)) :=
    M847f.BaseSieve.word_congr (fun v _ => by simp only [Nat.add_assoc])
  have hp2 : word (2 ^ 96) 1024 (fun u => f (p + (2 * u + 1))) =
      word (2 ^ 96) 1024 (fun v => f (p + 2 * v + 1)) :=
    M847f.BaseSieve.word_congr (fun v _ => by simp only [Nat.add_assoc])
  rw [hp1, hp2] at hpair
  exact ⟨hv', hbase', by omega, htot', hraw, hlt24, by rw [hsp]; exact hpair.1, by rw [hsp]; exact hpair.2⟩

private def fvCoarse (isEven : Bool) (g : ℕ → ℕ) (p v : ℕ) : ℕ :=
  if isEven then (if v % 2 = 0 then g (p + v / 2) else 0)
  else (if v % 2 = 1 then g (p + v / 2) else 0)

private theorem slice_512_coarse_24 {g : ℕ → ℕ} {st st' : Stream24} {p raw : ℕ} (isEven : Bool)
    (hv : st.Valid g) (hge : st.baseIdx ≤ p) (hbb : st.blockBins = 16384)
    (hbd : p + 512 ≤ st.baseIdx + st.blocks.length * st.blockBins)
    (hsl : st.slice p 512 = (st', raw)) :
    st'.Valid g ∧ st'.baseIdx ≤ p ∧ st'.blockBins = 16384 ∧
    st'.baseIdx + st'.blocks.length * st'.blockBins = st.baseIdx + st.blocks.length * st.blockBins ∧
    raw = word (2 ^ 24) 512 (fun i => g (p + i)) ∧
    (∀ i < 512, g (p + i) < 2 ^ 24) ∧
    (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw
     if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven g p) := by
  have hs := Stream24.slice_spec hv hge (by omega) hbd
  rw [hsl] at hs; dsimp only at hs
  obtain ⟨hv', hbb', htot', hbase', hraw⟩ := hs
  have hlt24 : ∀ i < 512, g (p + i) < 2 ^ 24 := fun i hi => hv.2.1 (p + i) (by omega) (by omega)
  have hsp : M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw =
      word (2 ^ 192) 512 (fun i => g (p + i)) := by
    rw [hraw]
    exact spreadLoop_spec (Win := 24) (Wout := 192) (D := 9) (by decide) (by decide) (fun i => g (p + i)) hlt24
  refine ⟨hv', hbase', by omega, htot', hraw, hlt24, ?_⟩
  dsimp only; rw [hsp]
  cases isEven with
  | true =>
    simp only [↓reduceIte]
    exact M847f.Stage3.word192_as_word96_even 512 (fun i => g (p + i))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact M847f.Stage3.word192_shl96_as_word96_odd 512 (fun i => g (p + i))

private theorem pqLeaf24_update_fine {pctx : ProfileCtx} (hp : pctx.Valid)
    {f : ℕ → ℕ} {p K raw : ℕ} (hK : K ≤ 1024)
    (hraw : raw = word (2 ^ 24) 2048 (fun i => f (p + i)))
    (hlt : ∀ i < 2048, f (p + i) < 2 ^ 24) :
    let res := pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw % ((1 : ℕ) <<< (24 * (2 * K))))
    (∑ i ∈ range p, f i) + res.1 = ∑ i ∈ range (p + 2 * K), f i ∧
    (∑ i ∈ range p, i * f i) + res.2 + p * res.1 = ∑ i ∈ range (p + 2 * K), i * f i := by
  have hmod : raw % ((1 : ℕ) <<< (24 * (2 * K))) = word (2 ^ 24) (2 * K) (fun i => f (p + i)) := by
    rw [hraw]
    exact word_mod_low24 (by omega) _ hlt
  have hpq : pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw % ((1 : ℕ) <<< (24 * (2 * K)))) =
      (∑ i ∈ range (2 * K), f (p + i), ∑ i ∈ range (2 * K), i * f (p + i)) := by
    rw [hmod, hp.1, hp.2.1, hp.2.2.2.2.2]
    exact pqLeaf24_spec exactPQ48_leaf (by omega) _ (fun i hi => hlt i (by omega))
  dsimp only; rw [hpq]; dsimp only
  have hsc := M847f.Stage2.pq_shift_combine f p (2 * K)
  exact ⟨hsc.1.symm, by rw [hsc.2]⟩

private theorem pqLeaf24_update_coarse {pctx : ProfileCtx} (hp : pctx.Valid)
    {g : ℕ → ℕ} {p nC raw : ℕ} (hnC : nC ≤ 512)
    (hraw : raw = word (2 ^ 24) 512 (fun i => g (p + i)))
    (hlt : ∀ i < 512, g (p + i) < 2 ^ 24) :
    let res := pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw % ((1 : ℕ) <<< (24 * nC)))
    (∑ i ∈ range p, g i) + res.1 = ∑ i ∈ range (p + nC), g i ∧
    (∑ i ∈ range p, (4 * i) * g i) + 4 * (res.2 + p * res.1) = ∑ i ∈ range (p + nC), (4 * i) * g i := by
  have hmod : raw % ((1 : ℕ) <<< (24 * nC)) = word (2 ^ 24) nC (fun i => g (p + i)) := by
    rw [hraw]
    exact word_mod_low24 hnC _ hlt
  have hpq : pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw % ((1 : ℕ) <<< (24 * nC))) =
      (∑ i ∈ range nC, g (p + i), ∑ i ∈ range nC, i * g (p + i)) := by
    rw [hmod, hp.1, hp.2.1, hp.2.2.2.2.2]
    exact pqLeaf24_spec exactPQ48_leaf (by omega) _ (fun i hi => hlt i (by omega))
  dsimp only; rw [hpq]; dsimp only
  have hsc := M847f.Stage2.pq_shift_combine g p nC
  refine ⟨hsc.1.symm, ?_⟩
  have h4 : ∀ N, ∑ i ∈ range N, (4 * i) * g i = 4 * ∑ i ∈ range N, i * g i := fun N => by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [h4 p, h4 (p + nC), hsc.2]; ring

private theorem prefixes96_of_lt94 (f : ℕ → ℕ) (hf : ∀ v < 1024, f v < 2 ^ 72) :
    let w := word (2 ^ 96) 1024 f
    let b96 := 2 ^ 96 - 1
    let tot := w % b96
    (tot * ((1 : ℕ) <<< (96 * 1024)) - w) / b96 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), f v) ∧
    ∀ u < 1024, (∑ v ∈ range (u + 1), f v) < 2 ^ 94 := by
  intro w b96 tot
  have htot_lt : M847f.PackedRank.total f 1024 < 2 ^ 94 := by
    unfold M847f.PackedRank.total
    have hsum : ∑ v ∈ range 1024, f v ≤ ∑ _v ∈ range 1024, 2 ^ 72 :=
      Finset.sum_le_sum (fun v hv => (hf v (Finset.mem_range.mp hv)).le)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hbd : 1024 * 2 ^ 72 < 2 ^ 94 := by decide
    omega
  have htot_eq : tot = M847f.PackedRank.total f 1024 := by
    have hm := M847f.PackedRank.word_mod f 1024 (2 ^ 96) (by decide)
    change w % (2 ^ 96 - 1) = M847f.PackedRank.total f 1024 % (2 ^ 96 - 1) at hm
    have hlt96 : M847f.PackedRank.total f 1024 < 2 ^ 96 - 1 := lt_trans htot_lt (by decide)
    dsimp only [tot, b96]
    rw [hm, Nat.mod_eq_of_lt hlt96]
  constructor
  · rw [htot_eq]
    have hpre := M847f.PackedRank.prefixes f 1024 (2 ^ 96) (by decide)
    dsimp only [b96, w]
    rw [cap96Val_pow]
    exact hpre
  · intro u hu
    have hle : ∑ v ∈ range (u + 1), f v ≤ M847f.PackedRank.total f 1024 :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega

private theorem nat_mul_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * b < A * B :=
  lt_of_le_of_lt (Nat.mul_le_mul_right b ha.le) (Nat.mul_lt_mul_of_pos_left hb (Nat.zero_lt_of_lt ha))

private theorem sum_shift_mul (f : ℕ → ℕ) (p m : ℕ) :
    ∑ i ∈ range (p + m), i * f i =
      (∑ i ∈ range p, i * f i) + ∑ j ∈ range m, (p + j) * f (p + j) := by
  rw [Finset.sum_range_add]

private theorem if_not_false_eq_true {α : Type*} {b : Bool} {x y : α}
    (h : (if !b then (false, x) else (true, y)).1 = true) : b = true := by
  cases b <;> simp at h ⊢

theorem brackets_sound
    (hok : (decide (B ≤ (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1) &&
            decide ((M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).2 ≤ 10 ^ 12) &&
            decide (128000000000000 ≤ (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).1) &&
            decide ((M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)) = true) :
    (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B ∧
    M847f.MonotonicityBridge.node jMin ≤ 10 ^ 12 ∧
    128000000000000 ≤ M847f.MonotonicityBridge.node jMax ∧
    (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  exact ⟨h1, le_trans (expHalf_node_bounds (by decide)).2 h2,
         le_trans h3 (expHalf_node_bounds (by decide)).1, h4⟩

-- ============================================================================
-- PART A: UPPER BOUND 32-BIT SWAR WALK (psi(x) <= x + x / (10080 * log x))
-- ============================================================================

structure GridStateUp where
  r : ℕ
  P2 : ℕ
  Q2 : ℕ
  P3 : ℕ
  Q3 : ℕ
  P4 : ℕ
  Q4 : ℕ
  P5 : ℕ
  Q5 : ℕ
  P6 : ℕ
  Q6 : ℕ
  P7 : ℕ
  Q7 : ℕ
  P8 : ℕ
  Q8 : ℕ
  st2 : Stream24
  st3 : Stream24
  st4 : Stream24
  st5 : Stream24
  st6 : Stream24
  st7 : Stream24
  st8 : Stream24
  mob : MobState

def GridStateUp.Valid (gs : GridStateUp) : Prop :=
  gs.r ≤ nGrid - 1 ∧
  gs.P2 = ∑ i ∈ range (pos2Up gs.r), fk 2 i ∧ gs.Q2 = ∑ i ∈ range (pos2Up gs.r), i * fk 2 i ∧
  gs.P3 = ∑ i ∈ range (pos3Up gs.r), fk 3 i ∧ gs.Q3 = ∑ i ∈ range (pos3Up gs.r), i * fk 3 i ∧
  gs.P4 = ∑ i ∈ range (pos4Up gs.r), fk 4 i ∧ gs.Q4 = ∑ i ∈ range (pos4Up gs.r), i * fk 4 i ∧
  gs.P5 = ∑ i ∈ range (pos5Up gs.r), fk 5 i ∧ gs.Q5 = ∑ i ∈ range (pos5Up gs.r), i * fk 5 i ∧
  gs.P6 = ∑ i ∈ range (pos6Up gs.r), gk 6 i ∧ gs.Q6 = ∑ i ∈ range (pos6Up gs.r), (4 * i) * gk 6 i ∧
  gs.P7 = ∑ i ∈ range (pos7Up gs.r), gk 7 i ∧ gs.Q7 = ∑ i ∈ range (pos7Up gs.r), (4 * i) * gk 7 i ∧
  gs.P8 = ∑ i ∈ range (pos8Up gs.r), gk 8 i ∧ gs.Q8 = ∑ i ∈ range (pos8Up gs.r), (4 * i) * gk 8 i ∧
  gs.st2.Valid (fk 2) ∧ gs.st2.baseIdx ≤ pos2Up gs.r ∧ gs.st2.blockBins = 65536 ∧
    gs.st2.baseIdx + gs.st2.blocks.length * gs.st2.blockBins = st2End ∧
  gs.st3.Valid (fk 3) ∧ gs.st3.baseIdx ≤ pos3Up gs.r ∧ gs.st3.blockBins = 65536 ∧
    gs.st3.baseIdx + gs.st3.blocks.length * gs.st3.blockBins = st3End ∧
  gs.st4.Valid (fk 4) ∧ gs.st4.baseIdx ≤ pos4Up gs.r ∧ gs.st4.blockBins = 65536 ∧
    gs.st4.baseIdx + gs.st4.blocks.length * gs.st4.blockBins = st4End ∧
  gs.st5.Valid (fk 5) ∧ gs.st5.baseIdx ≤ pos5Up gs.r ∧ gs.st5.blockBins = 65536 ∧
    gs.st5.baseIdx + gs.st5.blocks.length * gs.st5.blockBins = st5End ∧
  gs.st6.Valid (gk 6) ∧ gs.st6.baseIdx ≤ pos6Up gs.r ∧ gs.st6.blockBins = 16384 ∧
    gs.st6.baseIdx + gs.st6.blocks.length * gs.st6.blockBins = st6End ∧
  gs.st7.Valid (gk 7) ∧ gs.st7.baseIdx ≤ pos7Up gs.r ∧ gs.st7.blockBins = 16384 ∧
    gs.st7.baseIdx + gs.st7.blocks.length * gs.st7.blockBins = st7End ∧
  gs.st8.Valid (gk 8) ∧ gs.st8.baseIdx ≤ pos8Up gs.r ∧ gs.st8.blockBins = 16384 ∧
    gs.st8.baseIdx + gs.st8.blocks.length * gs.st8.blockBins = st8End ∧
  gs.mob.Valid roughMu

def tileChkW (j0 dNext k : ℕ) : Bool :=
  decide ((M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (k - 1))).2 < dNext * B)

-- Upper: odd k in {1,3,5,7} use highWeight; even k in {2,4,6,8} use lowWeight.
def tileDeltaOddUp (gctx : GridCtx) (hasK7 isEven : Bool) (p3 p5 p7 raw3 raw5 raw7 : ℕ) : ℕ :=
  let spF := M847f.Spread96.spreadLoop 48 96 9 gctx.sm48_96
  let spC := M847f.Spread96.spreadLoop 24 192 8 gctx.sm24_192
  let w3 := spF raw3; let lo3 := w3 &&& gctx.mask24_96; let hi3 := (w3 >>> 24) &&& gctx.mask24_96; let dP3 := lo3 + hi3
  let w5 := spF raw5; let lo5 := w5 &&& gctx.mask24_96; let hi5 := (w5 >>> 24) &&& gctx.mask24_96; let dP5 := lo5 + hi5
  let v7 := if hasK7 then (let w := spC raw7; if isEven then w else w <<< 96) else 0
  let mulI := M847f.Spread96.mulIndex10 gctx.bm0 gctx.bm1 gctx.bm2 gctx.bm3 gctx.bm4 gctx.bm5 gctx.bm6 gctx.bm7 gctx.bm8 gctx.bm9
  let c7b := if hasK7 then (if isEven then 120 * (7 * off + 28 + 4 * p7) else 120 * (7 * off + 28 + (4 * p7 - 2))) else 0
  let oddLin := 560 * dP3 + 336 * dP5 + 240 * v7
  let oddConst := (280 * (3 * off + 3 + p3)) * dP3 + 280 * hi3 +
    (168 * (5 * off + 5 + p5)) * dP5 + 168 * hi5 + c7b * v7
  let oddStep := oddConst + mulI oddLin
  let oddTot := oddStep % gctx.b96
  (oddTot * gctx.cap96 - oddStep) / gctx.b96

def tileDeltaEvenUp (gctx : GridCtx) (hasK8 isEven : Bool) (p2 p4 p6 p8 raw2 raw4 raw6 raw8 : ℕ) : ℕ :=
  let spF := M847f.Spread96.spreadLoop 48 96 9 gctx.sm48_96
  let spC := M847f.Spread96.spreadLoop 24 192 8 gctx.sm24_192
  let w2 := spF raw2; let lo2 := w2 &&& gctx.mask24_96; let hi2 := (w2 >>> 24) &&& gctx.mask24_96; let dP2 := lo2 + hi2
  let w4 := spF raw4; let lo4 := w4 &&& gctx.mask24_96; let hi4 := (w4 >>> 24) &&& gctx.mask24_96; let dP4 := lo4 + hi4
  let v6 := let w := spC raw6; if isEven then w else w <<< 96
  let v8 := if hasK8 then (let w := spC raw8; if isEven then w else w <<< 96) else 0
  let mulI := M847f.Spread96.mulIndex10 gctx.bm0 gctx.bm1 gctx.bm2 gctx.bm3 gctx.bm4 gctx.bm5 gctx.bm6 gctx.bm7 gctx.bm8 gctx.bm9
  let c6b := if isEven then (840 * off - 3) + 140 * (4 * p6) else (840 * off - 3) + 140 * (4 * p6 - 2)
  let c8b := if hasK8 then (if isEven then (840 * off - 3) + 105 * (4 * p8) else (840 * off - 3) + 105 * (4 * p8 - 2)) else 0
  let evenLin := 840 * dP2 + 420 * dP4 + 280 * v6 + 210 * v8
  let evenConst := ((840 * off - 3) + 420 * p2) * dP2 + 420 * hi2 +
    ((840 * off - 3) + 210 * p4) * dP4 + 210 * hi4 + c6b * v6 + c8b * v8
  let evenStep := evenConst + mulI evenLin
  let evenTot := evenStep % gctx.b96
  (evenTot * gctx.cap96 - evenStep) / gctx.b96

def tileCheckSwarUp (gctx : GridCtx) (K : ℕ) (A_tile B_tile : ℤ)
    (baseOdd baseEven deltaOdd deltaEven : ℕ) : Bool :=
  let C0 : ℤ := A_tile + (baseEven : ℤ) - (baseOdd : ℤ)
  let C_pos := C0.toNat; let C_neg := (-C0).toNat
  let B_pos := B_tile.toNat; let B_neg := (-B_tile).toNat
  let lhs := (deltaOdd + C_neg * gctx.ones96 + B_neg * gctx.idx96) % ((1 : ℕ) <<< (96 * K))
  let rhs := deltaEven + C_pos * gctx.ones96 + B_pos * gctx.idx96
  decide (C_neg + 1024 * B_neg < 2 ^ 94) &&
    decide (C_pos + 1024 * B_pos < 2 ^ 94) &&
    (((gctx.guard96 + rhs - lhs) &&& gctx.guard96) == gctx.guard96)

def tileAdvanceStateUp (pctx : ProfileCtx) (hasK7 hasK8 isEven : Bool) (K : ℕ) (gs : GridStateUp)
    (p2 p3 p4 p5 p6 p7 p8 raw2 raw3 raw4 raw5 raw6 raw7 raw8 : ℕ)
    (st2' st3' st4' st5' st6' st7' st8' : Stream24) (mob1 : MobState) : GridStateUp :=
  let pqL := pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096
  let nF := 2 * K
  let maskF := (1 : ℕ) <<< (24 * nF)
  let nC := if isEven then (K + 1) / 2 else K / 2
  let maskC := (1 : ℕ) <<< (24 * nC)
  let (dp2, dq2) := pqL (raw2 % maskF)
  let (dp3, dq3) := pqL (raw3 % maskF)
  let (dp4, dq4) := pqL (raw4 % maskF)
  let (dp5, dq5) := pqL (raw5 % maskF)
  let (dp6, dq6) := pqL (raw6 % maskC)
  let (dp7, dq7) := if hasK7 then pqL (raw7 % maskC) else (0, 0)
  let (dp8, dq8) := if hasK8 then pqL (raw8 % maskC) else (0, 0)
  ⟨gs.r + K,
    gs.P2 + dp2, gs.Q2 + dq2 + p2 * dp2,
    gs.P3 + dp3, gs.Q3 + dq3 + p3 * dp3,
    gs.P4 + dp4, gs.Q4 + dq4 + p4 * dp4,
    gs.P5 + dp5, gs.Q5 + dq5 + p5 * dp5,
    gs.P6 + dp6, gs.Q6 + 4 * (dq6 + p6 * dp6),
    gs.P7 + dp7, gs.Q7 + 4 * (dq7 + p7 * dp7),
    gs.P8 + dp8, gs.Q8 + 4 * (dq8 + p8 * dp8),
    st2', st3', st4', st5', st6', st7', st8', mob1⟩

def checkTileUp (pctx : ProfileCtx) (gctx : GridCtx) (hasK7 hasK8 : Bool)
    (limit : ℕ) (gs : GridStateUp) : Bool × GridStateUp :=
  let j0 := jMin + 2 * gs.r + 2
  let maxK := min 1024 (limit - gs.r)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo := x0.1 / B
  let (okMob, mob1) := advanceMob roughMu M847f.RoundedLog.logNatBounds56
    gctx.logBLo56 gctx.logBHi56 dLo gs.mob
  if !okMob then (false, gs)
  else
  let dNext := nextNonZeroMuLoop roughMu 1000 (dLo + 1)
  if !tileChkW j0 dNext 1 then (false, gs)
  else
  let K := M847f.Stage3.findTileWidth (tileChkW j0 dNext) maxK
  let ab := tileAffineBoundsUp j0 K x0.1 x0.2
    mob1.H_hi mob1.M_int mob1.L_lo mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56
  let p2 := pos2Up gs.r; let p3 := pos3Up gs.r; let p4 := pos4Up gs.r; let p5 := pos5Up gs.r
  let p6 := pos6Up gs.r; let p7 := pos7Up gs.r; let p8 := pos8Up gs.r
  let (st2', raw2) := gs.st2.slice p2 2048
  let (st3', raw3) := gs.st3.slice p3 2048
  let (st4', raw4) := gs.st4.slice p4 2048
  let (st5', raw5) := gs.st5.slice p5 2048
  let (st6', raw6) := gs.st6.slice p6 512
  let (st7', raw7) := if hasK7 then gs.st7.slice p7 512 else (gs.st7, 0)
  let (st8', raw8) := if hasK8 then gs.st8.slice p8 512 else (gs.st8, 0)
  let isEven := j0 % 4 == 0
  let deltaOdd := tileDeltaOddUp gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7
  let deltaEven := tileDeltaEvenUp gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8
  let baseOdd := 840 * ((off + 1) * gctx.P1 + gctx.Q1) +
    280 * ((3 * off + 3) * gs.P3 + gs.Q3) +
    168 * ((5 * off + 5) * gs.P5 + gs.Q5) +
    120 * ((7 * off + 28) * gs.P7 + gs.Q7)
  let baseEven := (840 * off - 3) * gs.P2 + 420 * gs.Q2 +
    (840 * off - 3) * gs.P4 + 210 * gs.Q4 +
    (840 * off - 3) * gs.P6 + 140 * gs.Q6 +
    (840 * off - 3) * gs.P8 + 105 * gs.Q8
  if !tileCheckSwarUp gctx K ab.1 ab.2 baseOdd baseEven deltaOdd deltaEven then (false, gs)
  else
  (true, tileAdvanceStateUp pctx hasK7 hasK8 isEven K gs p2 p3 p4 p5 p6 p7 p8
    raw2 raw3 raw4 raw5 raw6 raw7 raw8 st2' st3' st4' st5' st6' st7' st8' mob1)

def walkTilesLoopUp (pctx : ProfileCtx) (gctx : GridCtx) (hasK7 hasK8 : Bool)
    (limit : ℕ) : ℕ → GridStateUp → Bool × GridStateUp
  | 0, gs => (decide (limit ≤ gs.r), gs)
  | fuel + 1, gs =>
      if limit ≤ gs.r then (true, gs)
      else
        let (ok, gs1) := checkTileUp pctx gctx hasK7 hasK8 limit gs
        if ok then walkTilesLoopUp pctx gctx hasK7 hasK8 limit fuel gs1 else (false, gs)

def psiGridIneqUp (r : ℕ) : Prop :=
  Chebyshev.psi (M847f.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) ≤
    (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ) +
      (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ) /
        ((10080 : ℝ) * Real.log (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ))

private theorem short_840M_upper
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

set_option maxHeartbeats 800000 in
private theorem psi_grid_ineq_up_from_swar
    {j0 K u X0_lo X0_hi : ℕ} {mob : MobState} {A_tile B_tile : ℤ} {oddS evenS : ℕ}
    (hj0_lo : jMin + 2 ≤ j0) (_hju_hi : j0 + 2 * u ≤ jMax)
    (hK1 : 1 ≤ K) (hKmax : K ≤ 1024) (hu : u < K)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)))
    (hX_hi : Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hmob : mob.Valid roughMu)
    (hD_le : mob.D ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B)
    (hD_zero : ∀ d, mob.D < d → d ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B → roughMu d = 0)
    (hnode_le_max : M847f.MonotonicityBridge.node (j0 + 2 * u) < (Dmax + 1) * B)
    (hprev_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u - 2))
    (hAB : (A_tile, B_tile) = tileAffineBoundsUp j0 K X0_lo X0_hi
      mob.H_hi mob.M_int mob.L_lo mob.A_int mob.AL_lo (M847f.Wheel17.wheelCount wheel (B : ℝ))
      (34 * M847f.RoundedLog.log2Lo56))
    (hshort : (840 * M : ℝ) * (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (M847f.MonotonicityBridge.node (j0 + 2 * u) + 1),
          Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) ≤ (oddS : ℝ) - (evenS : ℝ))
    (hswar : (oddS : ℝ) - (evenS : ℝ) ≤ (A_tile : ℝ) + (B_tile : ℝ) * (u : ℝ)) :
    Chebyshev.psi (M847f.MonotonicityBridge.node (j0 + 2 * u) : ℝ) ≤
      (M847f.MonotonicityBridge.node (j0 + 2 * u - 2) : ℝ) +
        (M847f.MonotonicityBridge.node (j0 + 2 * u - 2) : ℝ) /
          ((10080 : ℝ) * Real.log (M847f.MonotonicityBridge.node (j0 + 2 * u - 2) : ℝ)) := by
  let x := M847f.MonotonicityBridge.node (j0 + 2 * u)
  let xPrev := M847f.MonotonicityBridge.node (j0 + 2 * u - 2)
  have hprev_le_x : xPrev ≤ x := M847f.MonotonicityBridge.node_mono (by omega)
  have hnode_ge_B : B ≤ x := le_trans hprev_ge_B hprev_le_x
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide) hnode_ge_B
  have hprev_gt1 : 1 < xPrev := lt_of_lt_of_le (by decide) hprev_ge_B
  have hx_div : x / B ≤ Dmax := by
    have hlt : x / B < Dmax + 1 := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr hnode_le_max
    omega
  have hx_lt_53 : x < 53 ^ 9 := lt_trans hnode_le_max (by decide)
  have hx_lt_B2 : x < (B + 1) * (B + 1) := lt_trans hnode_le_max (by decide)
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
  have hmc := mobius_const_of_zero hD_le hD_zero
  have hprev_ge : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ)) - 1 ≤ (xPrev : ℝ) := by
    have h1 : Real.exp ((((j0 + 2 * u - 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) - 1 < (xPrev : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : 2 ≤ j0 + 2 * u := by dsimp [jMin] at hj0_lo; omega
    have heq : (((j0 + 2 * u - 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
        ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ) := by
      rw [Nat.cast_sub hge2]; push_cast; ring
    rw [heq] at h1; exact h1.le
  have hprev_le : (xPrev : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (xPrev : ℝ) ≤ (x : ℝ) := by exact_mod_cast hprev_le_x
    have h2 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * u : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rw [add_div] at h2; exact h1.trans h2
  have hcur_le : (x : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * u : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rwa [add_div] at h1
  have hlogB_div : ((34 * M847f.RoundedLog.log2Lo56 : ℕ) : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := by
    rw [div_le_iff₀ (by norm_num [Q56])]; linarith [logB_bounds56.1]
  obtain ⟨-, hHlo, hHhi, hM_v, hLlo, _, hA_v, hAL_v⟩ := hmob
  have hH_nn : 0 ≤ H_real roughMu mob.D := le_trans (by positivity) hHlo
  have haff := tileAffineBoundsUp_spec
    (j0 := j0) (K := K) (X0_lo := X0_lo) (X0_hi := X0_hi)
    (H_hi := mob.H_hi) (M_int := mob.M_int) (L_lo := mob.L_lo) (A_int := mob.A_int) (AL_lo := mob.AL_lo)
    (wcB := M847f.Wheel17.wheelCount wheel (B : ℝ)) (logBLo56 := 34 * M847f.RoundedLog.log2Lo56)
    (H_r := H_real roughMu mob.D) (M_r := M_real roughMu mob.D) (L_r := L_real roughMu mob.D)
    (A_r := A_real roughMu mob.D) (AL_r := AL_real roughMu mob.D)
    (by dsimp [M, jMin] at *; omega) hK1 hKmax hX_lo hX_hi hH_nn hHhi hM_v hLlo hA_v hAL_v hlogB_div
    u hu hcur_le hx_pos hprev_gt1 hprev_ge hprev_le
  dsimp only at haff; rw [← hAB] at haff
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hcomb : (840 * M : ℝ) * Chebyshev.psi (x : ℝ) ≤
      (840 * M : ℝ) * ((xPrev : ℝ) + (xPrev : ℝ) / ((10080 : ℝ) * Real.log (xPrev : ℝ))) := by
    rw [hmc.1, hmc.2.1, hmc.2.2.1, hmc.2.2.2.1, hmc.2.2.2.2] at hlarge
    have hlarge' : ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n ≤
        alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu mob.D
        + alpha47 * (B : ℝ) * M_real roughMu mob.D
        - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu mob.D
        + err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu mob.D - AL_real roughMu mob.D) := by
      have hwc : M847f.LargeGrouped.wheelCount wheel (B : ℝ) = M847f.Wheel17.wheelCount wheel (B : ℝ) := rfl
      rw [hwc] at hlarge
      have hsum_d : (∑ n ∈ range (x + 1), M847f.LargeGrouped.D (M847f.LargeGrouped.rough wheel (ArithmeticFunction.moebius : M847f.LargeGrouped.AF) *
          M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough wheel (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B) n) =
        ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n :=
        Finset.sum_congr rfl (fun n _ => lg_D_large_eq wheel B n)
      rwa [hsum_d] at hlarge
    have hpsi_le : Chebyshev.psi (x : ℝ) ≤
        (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
        (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu mob.D
          + alpha47 * (B : ℝ) * M_real roughMu mob.D
          - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu mob.D
          + err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu mob.D - AL_real roughMu mob.D)) +
        15 * Real.log (x : ℝ) := by
      linarith [hpsi_split, hsmooth, hrough_eq, hlarge']
    have hmul := mul_le_mul_of_nonneg_left hpsi_le hMpos.le
    linarith [hmul, hshort, hswar, haff]
  exact le_of_mul_le_mul_left hcomb hMpos

private def oddStepFnUp (hasK7 isEven : Bool) (p3 p5 p7 v : ℕ) : ℕ :=
  let f3d := fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)
  let f5d := fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)
  let fv7 := if hasK7 then fvCoarse isEven (gk 7) p7 v else 0
  let c7b := if hasK7 then (if isEven then 120 * (7 * off + 28 + 4 * p7) else 120 * (7 * off + 28 + (4 * p7 - 2))) else 0
  (280 * (3 * off + 3 + p3)) * f3d + 280 * fk 3 (p3 + 2 * v + 1) +
    (168 * (5 * off + 5 + p5)) * f5d + 168 * fk 5 (p5 + 2 * v + 1) +
    c7b * fv7 + v * (560 * f3d + 336 * f5d + 240 * fv7)

private def evenStepFnUp (hasK8 isEven : Bool) (p2 p4 p6 p8 v : ℕ) : ℕ :=
  let f2d := fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)
  let f4d := fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)
  let fv6 := fvCoarse isEven (gk 6) p6 v
  let fv8 := if hasK8 then fvCoarse isEven (gk 8) p8 v else 0
  let c6b := if isEven then (840 * off - 3) + 140 * (4 * p6) else (840 * off - 3) + 140 * (4 * p6 - 2)
  let c8b := if hasK8 then (if isEven then (840 * off - 3) + 105 * (4 * p8) else (840 * off - 3) + 105 * (4 * p8 - 2)) else 0
  ((840 * off - 3) + 420 * p2) * f2d + 420 * fk 2 (p2 + 2 * v + 1) +
    ((840 * off - 3) + 210 * p4) * f4d + 210 * fk 4 (p4 + 2 * v + 1) +
    c6b * fv6 + c8b * fv8 + v * (840 * f2d + 420 * f4d + 280 * fv6 + 210 * fv8)

private theorem tileDeltaOddUp_spec {bd : BaseData} {gctx : GridCtx}
    (hgctx : gctx.Valid bd) {hasK7 isEven : Bool} {p3 p5 p7 raw3 raw5 raw7 : ℕ}
    (hp3_le : p3 < 2 ^ 29) (hp5_le : p5 < 2 ^ 29) (hp7_le : p7 < 2 ^ 26)
    (h3lt : ∀ i < 2048, fk 3 (p3 + i) < 2 ^ 24)
    (h3lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw3) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)))
    (h3hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw3) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1)))
    (h5lt : ∀ i < 2048, fk 5 (p5 + i) < 2 ^ 24)
    (h5lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw5) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)))
    (h5hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw5) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1)))
    (h7lt : hasK7 = true → ∀ i < 512, gk 7 (p7 + i) < 2 ^ 24)
    (h7w : hasK7 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 7) p7)) :
    tileDeltaOddUp gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), oddStepFnUp hasK7 isEven p3 p5 p7 v) ∧
    ∀ u < 1024, (∑ v ∈ range (u + 1), oddStepFnUp hasK7 isEven p3 p5 p7 v) < 2 ^ 94 := by
  obtain ⟨hgb96, hgcap96, -, -, -, hm24, hsmF, hsmC,
    hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9, -, -, -, -, -⟩ := hgctx
  have hfv7_lt : ∀ v < 1024, (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 24 := fun v hv => by
    cases hasK7 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      simp only [↓reduceIte]; dsimp only [fvCoarse]
      split_ifs <;> first | exact h7lt rfl (v / 2) (by omega) | decide
  have hf3d_lt : ∀ v < 1024, fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h3lt (2 * v) (by omega); have b := h3lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hf5d_lt : ∀ v < 1024, fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h5lt (2 * v) (by omega); have b := h5lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hoddLin_lt : ∀ v < 1024,
      560 * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) +
      336 * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) +
      240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 40 := fun v hv => by
    have a := hf3d_lt v hv; have b := hf5d_lt v hv; have c := hfv7_lt v hv; omega
  have hoddStep_lt : ∀ v < 1024, oddStepFnUp hasK7 isEven p3 p5 p7 v < 2 ^ 72 := fun v hv => by
    have a3 := hf3d_lt v hv; have b3 := h3lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b3
    have a5 := hf5d_lt v hv; have b5 := h5lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b5
    have a7 := hfv7_lt v hv; have hl := hoddLin_lt v hv
    have hoff_le : off < 2 ^ 26 := by decide
    have hc3 : 280 * (3 * off + 3 + p3) < 2 ^ 39 := by omega
    have hc5 : 168 * (5 * off + 5 + p5) < 2 ^ 39 := by omega
    have hc7 : (if hasK7 then (if isEven then 120 * (7 * off + 28 + 4 * p7) else 120 * (7 * off + 28 + (4 * p7 - 2))) else 0) < 2 ^ 39 := by
      split_ifs <;> omega
    have h1 : (280 * (3 * off + 3 + p3)) * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc3 a3) (by decide)
    have h2 : (168 * (5 * off + 5 + p5)) * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc5 a5) (by decide)
    have h3 : (if hasK7 then (if isEven then 120 * (7 * off + 28 + 4 * p7) else 120 * (7 * off + 28 + (4 * p7 - 2))) else 0) *
        (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc7 a7) (by decide)
    have h4 : v * (560 * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) +
        336 * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) + 240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0)) < 2 ^ 50 :=
      lt_of_lt_of_le (nat_mul_lt hv hl) (by decide)
    dsimp only [oddStepFnUp]; omega
  have hv7_eq : (if hasK7 = true then (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
      if isEven = true then w else w <<< 96) else 0) =
      word (2 ^ 96) 1024 (fun v => if hasK7 = true then fvCoarse isEven (gk 7) p7 v else 0) := by
    cases hasK7 with
    | false => simp [word]
    | true => simp only [↓reduceIte]; exact h7w rfl
  unfold tileDeltaOddUp; dsimp only
  rw [hsmF, hsmC, hm24, hgb96, hgcap96,
      hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
      h3lo, h3hi, h5lo, h5hi]
  dsimp only at hv7_eq; rw [hv7_eq]
  have hstep : ((280 * (3 * off + 3 + p3)) *
        (word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1))) +
      280 * word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1)) +
      (168 * (5 * off + 5 + p5)) *
        (word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1))) +
      168 * word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1)) +
      (if hasK7 then (if isEven then 120 * (7 * off + 28 + 4 * p7) else 120 * (7 * off + 28 + (4 * p7 - 2))) else 0) *
        word (2 ^ 96) 1024 (fun v => if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) +
      M847f.Spread96.mulIndex10 (M847f.Spread96.bitMask10 0) (M847f.Spread96.bitMask10 1) (M847f.Spread96.bitMask10 2)
        (M847f.Spread96.bitMask10 3) (M847f.Spread96.bitMask10 4) (M847f.Spread96.bitMask10 5) (M847f.Spread96.bitMask10 6)
        (M847f.Spread96.bitMask10 7) (M847f.Spread96.bitMask10 8) (M847f.Spread96.bitMask10 9)
        (560 * (word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1))) +
         336 * (word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1))) +
         240 * word (2 ^ 96) 1024 (fun v => if hasK7 then fvCoarse isEven (gk 7) p7 v else 0))) =
      word (2 ^ 96) 1024 (oddStepFnUp hasK7 isEven p3 p5 p7) := by
    simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
    rw [M847f.Spread96.mulIndex10_spec _ hoddLin_lt, M847f.Stage1.word_add]; rfl
  rw [hstep]
  exact prefixes96_of_lt94 (oddStepFnUp hasK7 isEven p3 p5 p7) hoddStep_lt

private theorem tileDeltaEvenUp_spec {bd : BaseData} {gctx : GridCtx}
    (hgctx : gctx.Valid bd) {hasK8 isEven : Bool} {p2 p4 p6 p8 raw2 raw4 raw6 raw8 : ℕ}
    (hp2_le : p2 < 2 ^ 29) (hp4_le : p4 < 2 ^ 29) (hp6_le : p6 < 2 ^ 26) (hp8_le : p8 < 2 ^ 25)
    (h2lt : ∀ i < 2048, fk 2 (p2 + i) < 2 ^ 24)
    (h2lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw2) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)))
    (h2hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw2) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1)))
    (h4lt : ∀ i < 2048, fk 4 (p4 + i) < 2 ^ 24)
    (h4lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw4) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)))
    (h4hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw4) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1)))
    (h6lt : ∀ i < 512, gk 6 (p6 + i) < 2 ^ 24)
    (h6w : (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw6;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6))
    (h8lt : hasK8 = true → ∀ i < 512, gk 8 (p8 + i) < 2 ^ 24)
    (h8w : hasK8 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 8) p8)) :
    tileDeltaEvenUp gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), evenStepFnUp hasK8 isEven p2 p4 p6 p8 v) ∧
    ∀ u < 1024, (∑ v ∈ range (u + 1), evenStepFnUp hasK8 isEven p2 p4 p6 p8 v) < 2 ^ 94 := by
  obtain ⟨hgb96, hgcap96, -, -, -, hm24, hsmF, hsmC,
    hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9, -, -, -, -, -⟩ := hgctx
  have hfv6_lt : ∀ v < 1024, fvCoarse isEven (gk 6) p6 v < 2 ^ 24 := fun v hv => by
    dsimp only [fvCoarse]; split_ifs; exact h6lt (v / 2) (by omega); decide; exact h6lt (v / 2) (by omega); decide
  have hfv8_lt : ∀ v < 1024, (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 24 := fun v hv => by
    cases hasK8 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      simp only [↓reduceIte]; dsimp only [fvCoarse]
      split_ifs <;> first | exact h8lt rfl (v / 2) (by omega) | decide
  have hf2d_lt : ∀ v < 1024, fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h2lt (2 * v) (by omega); have b := h2lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hf4d_lt : ∀ v < 1024, fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h4lt (2 * v) (by omega); have b := h4lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hevenLin_lt : ∀ v < 1024,
      840 * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) +
      420 * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) +
      280 * fvCoarse isEven (gk 6) p6 v +
      210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 40 := fun v hv => by
    have a := hf2d_lt v hv; have b := hf4d_lt v hv; have c := hfv6_lt v hv; have d := hfv8_lt v hv; omega
  have hevenStep_lt : ∀ v < 1024, evenStepFnUp hasK8 isEven p2 p4 p6 p8 v < 2 ^ 72 := fun v hv => by
    have a2 := hf2d_lt v hv; have b2 := h2lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b2
    have a4 := hf4d_lt v hv; have b4 := h4lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b4
    have a6 := hfv6_lt v hv; have a8 := hfv8_lt v hv; have hl := hevenLin_lt v hv
    have hoff_le : off < 2 ^ 26 := by decide
    have hc2 : (840 * off - 3) + 420 * p2 < 2 ^ 39 := by omega
    have hc4 : (840 * off - 3) + 210 * p4 < 2 ^ 39 := by omega
    have hc6 : (if isEven then (840 * off - 3) + 140 * (4 * p6) else (840 * off - 3) + 140 * (4 * p6 - 2)) < 2 ^ 39 := by
      split_ifs <;> omega
    have hc8 : (if hasK8 then (if isEven then (840 * off - 3) + 105 * (4 * p8) else (840 * off - 3) + 105 * (4 * p8 - 2)) else 0) < 2 ^ 39 := by
      split_ifs <;> omega
    have h1 : ((840 * off - 3) + 420 * p2) * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc2 a2) (by decide)
    have h2 : ((840 * off - 3) + 210 * p4) * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc4 a4) (by decide)
    have h3 : (if isEven then (840 * off - 3) + 140 * (4 * p6) else (840 * off - 3) + 140 * (4 * p6 - 2)) *
        fvCoarse isEven (gk 6) p6 v < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc6 a6) (by decide)
    have h4 : (if hasK8 then (if isEven then (840 * off - 3) + 105 * (4 * p8) else (840 * off - 3) + 105 * (4 * p8 - 2)) else 0) *
        (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc8 a8) (by decide)
    have h5 : v * (840 * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) +
        420 * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) +
        280 * fvCoarse isEven (gk 6) p6 v +
        210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0)) < 2 ^ 50 :=
      lt_of_lt_of_le (nat_mul_lt hv hl) (by decide)
    dsimp only [evenStepFnUp]; omega
  have hv8_eq : (if hasK8 = true then (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
      if isEven = true then w else w <<< 96) else 0) =
      word (2 ^ 96) 1024 (fun v => if hasK8 = true then fvCoarse isEven (gk 8) p8 v else 0) := by
    cases hasK8 with
    | false => simp [word]
    | true => simp only [↓reduceIte]; exact h8w rfl
  unfold tileDeltaEvenUp; dsimp only
  rw [hsmF, hsmC, hm24, hgb96, hgcap96,
      hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
      h2lo, h2hi, h4lo, h4hi]
  dsimp only at h6w hv8_eq; rw [h6w, hv8_eq]
  have hstep : (((840 * off - 3) + 420 * p2) *
        (word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1))) +
      420 * word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1)) +
      ((840 * off - 3) + 210 * p4) *
        (word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1))) +
      210 * word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1)) +
      (if isEven then (840 * off - 3) + 140 * (4 * p6) else (840 * off - 3) + 140 * (4 * p6 - 2)) *
        word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6) +
      (if hasK8 then (if isEven then (840 * off - 3) + 105 * (4 * p8) else (840 * off - 3) + 105 * (4 * p8 - 2)) else 0) *
        word (2 ^ 96) 1024 (fun v => if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) +
      M847f.Spread96.mulIndex10 (M847f.Spread96.bitMask10 0) (M847f.Spread96.bitMask10 1) (M847f.Spread96.bitMask10 2)
        (M847f.Spread96.bitMask10 3) (M847f.Spread96.bitMask10 4) (M847f.Spread96.bitMask10 5) (M847f.Spread96.bitMask10 6)
        (M847f.Spread96.bitMask10 7) (M847f.Spread96.bitMask10 8) (M847f.Spread96.bitMask10 9)
        (840 * (word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1))) +
         420 * (word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1))) +
         280 * word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6) +
         210 * word (2 ^ 96) 1024 (fun v => if hasK8 then fvCoarse isEven (gk 8) p8 v else 0))) =
      word (2 ^ 96) 1024 (evenStepFnUp hasK8 isEven p2 p4 p6 p8) := by
    simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
    rw [M847f.Spread96.mulIndex10_spec _ hevenLin_lt, M847f.Stage1.word_add]; rfl
  rw [hstep]
  exact prefixes96_of_lt94 (evenStepFnUp hasK8 isEven p2 p4 p6 p8) hevenStep_lt

private theorem tileCheckSwarUp_spec {bd : BaseData} {gctx : GridCtx} (hgctx : gctx.Valid bd)
    {K baseOdd baseEven deltaOdd deltaEven : ℕ} {A_tile B_tile : ℤ} {dOdd dEven : ℕ → ℕ}
    (hK1024 : K ≤ 1024)
    (hdOdd : deltaOdd = word (2 ^ 96) 1024 dOdd) (hOddLt : ∀ u < 1024, dOdd u < 2 ^ 94)
    (hdEven : deltaEven = word (2 ^ 96) 1024 dEven) (hEvenLt : ∀ u < 1024, dEven u < 2 ^ 94)
    (hok : tileCheckSwarUp gctx K A_tile B_tile baseOdd baseEven deltaOdd deltaEven = true) :
    ∀ u < K, ((baseOdd + dOdd u : ℕ) : ℝ) - ((baseEven + dEven u : ℕ) : ℝ) ≤
      (A_tile : ℝ) + (B_tile : ℝ) * (u : ℝ) := by
  obtain ⟨-, -, hgones96, hgguard96, hgidx96, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hgctx
  unfold tileCheckSwarUp at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨hCneg, hCpos⟩, hswar⟩ := hok
  rw [hdOdd, hdEven, hgones96, hgguard96, hgidx96] at hswar
  have h := M847f.Stage3.swar_tile_ineq
    (fun f0 g0 hf0 hg0 hc => M847f.PackedRank.all_le 95 1024 (2 ^ 96) rfl f0 g0 hf0 hg0 hc)
    (baseOdd := baseOdd) (baseEven := baseEven) (A_tile := A_tile) (B_tile := B_tile)
    (deltaOdd := dOdd) (deltaEven := dEven)
    hK1024 hOddLt hEvenLt hCneg hCpos hswar
  intro u hu
  have hu' := h u hu; push_cast at hu' ⊢; linarith

private theorem pos6Up_adv_eq (r K : ℕ) :
    pos6Up (r + K) = pos6Up r + (if ((jMin + 2 * r + 2) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  have hpar : (jMin + 2 * r + 2) % 4 = 0 ∨ (jMin + 2 * r + 2) % 4 = 2 := by dsimp [jMin]; omega
  rcases hpar with h0 | h2
  · have hb : ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h0]
    rw [ite_eq_left hb]; dsimp [pos6Up, jMin, off, r0, R] at h0 ⊢; omega
  · have hb : ¬ ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h2]
    rw [ite_eq_right hb]; dsimp [pos6Up, jMin, off, r0, R] at h2 ⊢; omega

private theorem pos7Up_eq_zero {r : ℕ} (hr : r ≤ rK7Up) : pos7Up r = 0 := by
  unfold pos7Up; rw [ite_eq_right (by dsimp [rK7Up, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos7Up_eq_pos {r : ℕ} (hr : rK7Up + 1 ≤ r) :
    pos7Up r = ((jMin + 2 * r) - 7 * off) / 4 + 1 := by
  unfold pos7Up; rw [ite_eq_left (by dsimp [rK7Up, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos7Up_adv_eq (r K : ℕ) (hge : rK7Up ≤ r) :
    pos7Up (r + K) = pos7Up r + (if ((jMin + 2 * r + 2) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  by_cases hr0 : r = rK7Up
  · subst hr0
    have hb : ((jMin + 2 * rK7Up + 2) % 4 == 0) = true := by decide
    rw [ite_eq_left hb, pos7Up_eq_zero le_rfl]
    by_cases hK : K = 0
    · subst hK; simp [pos7Up_eq_zero le_rfl]
    · rw [pos7Up_eq_pos (by omega)]; dsimp [rK7Up, jMin, off, r0, R]; omega
  · rw [pos7Up_eq_pos (by omega), pos7Up_eq_pos (by omega)]
    have hpar : (jMin + 2 * r + 2) % 4 = 0 ∨ (jMin + 2 * r + 2) % 4 = 2 := by dsimp [jMin]; omega
    rcases hpar with h0 | h2
    · have hb : ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h0]
      rw [ite_eq_left hb]; dsimp [rK7Up, jMin, off, r0, R] at hge h0 hr0 ⊢; omega
    · have hb : ¬ ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h2]
      rw [ite_eq_right hb]; dsimp [rK7Up, jMin, off, r0, R] at hge h2 hr0 ⊢; omega

private theorem pos8Up_eq_zero {r : ℕ} (hr : r ≤ rK8Up) : pos8Up r = 0 := by
  unfold pos8Up; rw [ite_eq_right (by dsimp [rK8Up, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos8Up_eq_pos {r : ℕ} (hr : rK8Up + 1 ≤ r) :
    pos8Up r = ((jMin + 2 * r) - 8 * off - 32) / 4 + 1 := by
  unfold pos8Up; rw [ite_eq_left (by dsimp [rK8Up, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos8Up_adv_eq (r K : ℕ) (hge : rK8Up ≤ r) :
    pos8Up (r + K) = pos8Up r + (if ((jMin + 2 * r + 2) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  by_cases hr0 : r = rK8Up
  · subst hr0
    have hb : ((jMin + 2 * rK8Up + 2) % 4 == 0) = true := by decide
    rw [ite_eq_left hb, pos8Up_eq_zero le_rfl]
    by_cases hK : K = 0
    · subst hK; simp [pos8Up_eq_zero le_rfl]
    · rw [pos8Up_eq_pos (by omega)]; dsimp [rK8Up, jMin, off, r0, R]; omega
  · rw [pos8Up_eq_pos (by omega), pos8Up_eq_pos (by omega)]
    have hpar : (jMin + 2 * r + 2) % 4 = 0 ∨ (jMin + 2 * r + 2) % 4 = 2 := by dsimp [jMin]; omega
    rcases hpar with h0 | h2
    · have hb : ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h0]
      rw [ite_eq_left hb]; dsimp [rK8Up, jMin, off, r0, R] at hge h0 hr0 ⊢; omega
    · have hb : ¬ ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h2]
      rw [ite_eq_right hb]; dsimp [rK8Up, jMin, off, r0, R] at hge h2 hr0 ⊢; omega

private theorem tileAdvanceStateUp_valid {pctx : ProfileCtx} (hp : pctx.Valid)
    {hasK7 hasK8 : Bool} {limit K : ℕ} {gs : GridStateUp}
    {raw2 raw3 raw4 raw5 raw6 raw7 raw8 : ℕ}
    {st2' st3' st4' st5' st6' st7' st8' : Stream24} {mob1 : MobState}
    (hlim : limit ≤ nGrid - 1) (hgs : gs.Valid) (hK : K ≤ 1024) (hKr : gs.r + K ≤ limit)
    (hk7_cond : (hasK7 = false → limit ≤ rK7Up) ∧ (hasK7 = true → rK7Up ≤ gs.r))
    (hk8_cond : (hasK8 = false → limit ≤ rK8Up) ∧ (hasK8 = true → rK8Up ≤ gs.r))
    (h2v : st2'.Valid (fk 2)) (h2b : st2'.baseIdx ≤ pos2Up gs.r) (h2bb : st2'.blockBins = 65536)
    (h2tot : st2'.baseIdx + st2'.blocks.length * st2'.blockBins = st2End)
    (h2raw : raw2 = word (2 ^ 24) 2048 (fun i => fk 2 (pos2Up gs.r + i)))
    (h2lt : ∀ i < 2048, fk 2 (pos2Up gs.r + i) < 2 ^ 24)
    (h3v : st3'.Valid (fk 3)) (h3b : st3'.baseIdx ≤ pos3Up gs.r) (h3bb : st3'.blockBins = 65536)
    (h3tot : st3'.baseIdx + st3'.blocks.length * st3'.blockBins = st3End)
    (h3raw : raw3 = word (2 ^ 24) 2048 (fun i => fk 3 (pos3Up gs.r + i)))
    (h3lt : ∀ i < 2048, fk 3 (pos3Up gs.r + i) < 2 ^ 24)
    (h4v : st4'.Valid (fk 4)) (h4b : st4'.baseIdx ≤ pos4Up gs.r) (h4bb : st4'.blockBins = 65536)
    (h4tot : st4'.baseIdx + st4'.blocks.length * st4'.blockBins = st4End)
    (h4raw : raw4 = word (2 ^ 24) 2048 (fun i => fk 4 (pos4Up gs.r + i)))
    (h4lt : ∀ i < 2048, fk 4 (pos4Up gs.r + i) < 2 ^ 24)
    (h5v : st5'.Valid (fk 5)) (h5b : st5'.baseIdx ≤ pos5Up gs.r) (h5bb : st5'.blockBins = 65536)
    (h5tot : st5'.baseIdx + st5'.blocks.length * st5'.blockBins = st5End)
    (h5raw : raw5 = word (2 ^ 24) 2048 (fun i => fk 5 (pos5Up gs.r + i)))
    (h5lt : ∀ i < 2048, fk 5 (pos5Up gs.r + i) < 2 ^ 24)
    (h6v : st6'.Valid (gk 6)) (h6b : st6'.baseIdx ≤ pos6Up gs.r) (h6bb : st6'.blockBins = 16384)
    (h6tot : st6'.baseIdx + st6'.blocks.length * st6'.blockBins = st6End)
    (h6raw : raw6 = word (2 ^ 24) 512 (fun i => gk 6 (pos6Up gs.r + i)))
    (h6lt : ∀ i < 512, gk 6 (pos6Up gs.r + i) < 2 ^ 24)
    (h7v : st7'.Valid (gk 7)) (h7b : st7'.baseIdx ≤ pos7Up gs.r) (h7bb : st7'.blockBins = 16384)
    (h7tot : st7'.baseIdx + st7'.blocks.length * st7'.blockBins = st7End)
    (h7raw : hasK7 = true → raw7 = word (2 ^ 24) 512 (fun i => gk 7 (pos7Up gs.r + i)))
    (h7lt : hasK7 = true → ∀ i < 512, gk 7 (pos7Up gs.r + i) < 2 ^ 24)
    (h8v : st8'.Valid (gk 8)) (h8b : st8'.baseIdx ≤ pos8Up gs.r) (h8bb : st8'.blockBins = 16384)
    (h8tot : st8'.baseIdx + st8'.blocks.length * st8'.blockBins = st8End)
    (h8raw : hasK8 = true → raw8 = word (2 ^ 24) 512 (fun i => gk 8 (pos8Up gs.r + i)))
    (h8lt : hasK8 = true → ∀ i < 512, gk 8 (pos8Up gs.r + i) < 2 ^ 24)
    (hmob1 : mob1.Valid roughMu) :
    (tileAdvanceStateUp pctx hasK7 hasK8 ((jMin + 2 * gs.r + 2) % 4 == 0) K gs
      (pos2Up gs.r) (pos3Up gs.r) (pos4Up gs.r) (pos5Up gs.r)
      (pos6Up gs.r) (pos7Up gs.r) (pos8Up gs.r)
      raw2 raw3 raw4 raw5 raw6 raw7 raw8 st2' st3' st4' st5' st6' st7' st8' mob1).Valid := by
  obtain ⟨_, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8, -⟩ := hgs
  let isEven : Bool := (jMin + 2 * gs.r + 2) % 4 == 0
  let nC := if isEven then (K + 1) / 2 else K / 2
  have hnC_le : nC ≤ 512 := by dsimp [nC]; split_ifs <;> omega
  have hu2 := pqLeaf24_update_fine hp hK h2raw h2lt
  have hu3 := pqLeaf24_update_fine hp hK h3raw h3lt
  have hu4 := pqLeaf24_update_fine hp hK h4raw h4lt
  have hu5 := pqLeaf24_update_fine hp hK h5raw h5lt
  have hu6 := pqLeaf24_update_coarse hp hnC_le h6raw h6lt
  have hp2_adv : pos2Up gs.r + 2 * K = pos2Up (gs.r + K) := by dsimp [pos2Up, jMin, off, r0, R]; omega
  have hp3_adv : pos3Up gs.r + 2 * K = pos3Up (gs.r + K) := by dsimp [pos3Up, jMin, off, r0, R]; omega
  have hp4_adv : pos4Up gs.r + 2 * K = pos4Up (gs.r + K) := by dsimp [pos4Up, jMin, off, r0, R]; omega
  have hp5_adv : pos5Up gs.r + 2 * K = pos5Up (gs.r + K) := by dsimp [pos5Up, jMin, off, r0, R]; omega
  have hp6_adv : pos6Up gs.r + nC = pos6Up (gs.r + K) := (pos6Up_adv_eq gs.r K).symm
  have hP7Q7_adv :
      (let (dp7, dq7) := if hasK7 then pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw7 % ((1 : ℕ) <<< (24 * nC))) else (0, 0)
       gs.P7 + dp7 = ∑ i ∈ range (pos7Up (gs.r + K)), gk 7 i ∧
       gs.Q7 + 4 * (dq7 + pos7Up gs.r * dp7) = ∑ i ∈ range (pos7Up (gs.r + K)), (4 * i) * gk 7 i) ∧
      pos7Up gs.r ≤ pos7Up (gs.r + K) := by
    cases hasK7 with
    | false =>
      have hle := hk7_cond.1 rfl
      have hz0 : pos7Up gs.r = 0 := pos7Up_eq_zero (by omega)
      have hz1 : pos7Up (gs.r + K) = 0 := pos7Up_eq_zero (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero, hz0, hz1, Finset.range_zero, Finset.sum_empty] at hP7 hQ7 ⊢
      exact ⟨⟨hP7, hQ7⟩, le_rfl⟩
    | true =>
      have hge := hk7_cond.2 rfl
      have hp7_adv : pos7Up gs.r + nC = pos7Up (gs.r + K) := (pos7Up_adv_eq gs.r K hge).symm
      have hu7 := pqLeaf24_update_coarse hp hnC_le (h7raw rfl) (h7lt rfl)
      simp only [↓reduceIte]
      rw [← hP7, ← hQ7, hp7_adv] at hu7
      exact ⟨hu7, by omega⟩
  have hP8Q8_adv :
      (let (dp8, dq8) := if hasK8 then pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw8 % ((1 : ℕ) <<< (24 * nC))) else (0, 0)
       gs.P8 + dp8 = ∑ i ∈ range (pos8Up (gs.r + K)), gk 8 i ∧
       gs.Q8 + 4 * (dq8 + pos8Up gs.r * dp8) = ∑ i ∈ range (pos8Up (gs.r + K)), (4 * i) * gk 8 i) ∧
      pos8Up gs.r ≤ pos8Up (gs.r + K) := by
    cases hasK8 with
    | false =>
      have hle := hk8_cond.1 rfl
      have hz0 : pos8Up gs.r = 0 := pos8Up_eq_zero (by omega)
      have hz1 : pos8Up (gs.r + K) = 0 := pos8Up_eq_zero (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hP8, hQ8, hz0, hz1, Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.mul_zero, le_rfl, and_self]
    | true =>
      have hge := hk8_cond.2 rfl
      have hu8 := pqLeaf24_update_coarse hp hnC_le (h8raw rfl) (h8lt rfl)
      have hp8_adv : pos8Up gs.r + nC = pos8Up (gs.r + K) := (pos8Up_adv_eq gs.r K hge).symm
      simp only [↓reduceIte]
      exact ⟨⟨by rw [hP8, ← hp8_adv]; exact hu8.1, by rw [hQ8, ← hp8_adv]; exact hu8.2⟩, by omega⟩
  unfold GridStateUp.Valid tileAdvanceStateUp; dsimp only
  refine ⟨by omega,
    by rw [hP2, ← hp2_adv]; exact hu2.1, by rw [hQ2, ← hp2_adv]; exact hu2.2,
    by rw [hP3, ← hp3_adv]; exact hu3.1, by rw [hQ3, ← hp3_adv]; exact hu3.2,
    by rw [hP4, ← hp4_adv]; exact hu4.1, by rw [hQ4, ← hp4_adv]; exact hu4.2,
    by rw [hP5, ← hp5_adv]; exact hu5.1, by rw [hQ5, ← hp5_adv]; exact hu5.2,
    by rw [hP6, ← hp6_adv]; exact hu6.1, by rw [hQ6, ← hp6_adv]; exact hu6.2,
    hP7Q7_adv.1.1, hP7Q7_adv.1.2,
    hP8Q8_adv.1.1, hP8Q8_adv.1.2,
    h2v, le_trans h2b (by omega), h2bb, h2tot,
    h3v, le_trans h3b (by omega), h3bb, h3tot,
    h4v, le_trans h4b (by omega), h4bb, h4tot,
    h5v, le_trans h5b (by omega), h5bb, h5tot,
    h6v, le_trans h6b (by omega), h6bb, h6tot,
    h7v, le_trans h7b hP7Q7_adv.2, h7bb, h7tot,
    h8v, le_trans h8b hP8Q8_adv.2, h8bb, h8tot, hmob1⟩

private theorem oddStepFnUp_telescope {hasK7 : Bool} {r u P1 Q1 P3 Q3 P5 Q5 P7 Q7 : ℕ}
    (hk7_cond : (hasK7 = false → r + u < rK7Up) ∧ (hasK7 = true → rK7Up ≤ r))
    (hP3 : P3 = ∑ i ∈ range (pos3Up r), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (pos3Up r), i * fk 3 i)
    (hP5 : P5 = ∑ i ∈ range (pos5Up r), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (pos5Up r), i * fk 5 i)
    (hP7 : P7 = ∑ i ∈ range (pos7Up r), gk 7 i) (hQ7 : Q7 = ∑ i ∈ range (pos7Up r), (4 * i) * gk 7 i) :
    let j0 := jMin + 2 * r + 2
    let j := j0 + 2 * u
    (840 * ((off + 1) * P1 + Q1) + 280 * ((3 * off + 3) * P3 + Q3) +
      168 * ((5 * off + 5) * P5 + Q5) + 120 * ((7 * off + 28) * P7 + Q7)) +
      ∑ v ∈ range (u + 1), oddStepFnUp hasK7 (j0 % 4 == 0) (pos3Up r) (pos5Up r) (pos7Up r) v =
    840 * ((off + 1) * P1 + Q1) +
    280 * ((3 * off + 3) * (∑ i ∈ range (j - 3 * off + 1), fk 3 i) + ∑ i ∈ range (j - 3 * off + 1), i * fk 3 i) +
    168 * ((5 * off + 5) * (∑ i ∈ range (j - 5 * off + 1), fk 5 i) + ∑ i ∈ range (j - 5 * off + 1), i * fk 5 i) +
    120 * ((7 * off + 28) * (∑ i ∈ range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0), gk 7 i) +
      ∑ i ∈ range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0), (4 * i) * gk 7 i) := by
  intro j0 j
  have hp3 : j - 3 * off + 1 = pos3Up r + 2 * (u + 1) := by dsimp [j, j0, pos3Up, jMin, off, r0, R]; omega
  have hp5 : j - 5 * off + 1 = pos5Up r + 2 * (u + 1) := by dsimp [j, j0, pos5Up, jMin, off, r0, R]; omega
  have hp7 : (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0) = pos7Up (r + (u + 1)) := by
    unfold pos7Up; simp only [show jMin + 2 * (r + (u + 1)) = j by dsimp [j, j0]; ring]
  have hfine (f : ℕ → ℕ) (p : ℕ) := sum_range_two_mul_pair f p u
  have hc7 :
      120 * ((7 * off + 28) * P7 + Q7) +
      ∑ v ∈ range (u + 1),
        ((if hasK7 then (if (j0 % 4 == 0) = true then 120 * (7 * off + 28 + 4 * pos7Up r)
          else 120 * (7 * off + 28 + (4 * pos7Up r - 2))) else 0) *
            (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v else 0) +
         v * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v else 0))) =
      120 * ((7 * off + 28) * (∑ i ∈ range (pos7Up (r + (u + 1))), gk 7 i) +
        ∑ i ∈ range (pos7Up (r + (u + 1))), (4 * i) * gk 7 i) := by
    cases hasK7 with
    | false =>
      have hlt := hk7_cond.1 rfl
      have hz0 : pos7Up r = 0 := pos7Up_eq_zero (by omega)
      have hz1 : pos7Up (r + (u + 1)) = 0 := pos7Up_eq_zero (by omega)
      simp [hP7, hQ7, hz0, hz1]
    | true =>
      have hge := hk7_cond.2 rfl
      simp only [↓reduceIte]
      have hcoarse7 :
          ∑ v ∈ range (u + 1),
            ((if (j0 % 4 == 0) = true then 120 * (7 * off + 28 + 4 * pos7Up r)
              else 120 * (7 * off + 28 + (4 * pos7Up r - 2))) * fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v +
             v * (240 * fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v)) =
          120 * ((7 * off + 28) * (∑ i ∈ range (pos7Up (r + (u + 1)) - pos7Up r), gk 7 (pos7Up r + i)) +
            ∑ i ∈ range (pos7Up (r + (u + 1)) - pos7Up r), (4 * (pos7Up r + i)) * gk 7 (pos7Up r + i)) := by
        have hpos_odd : (j0 % 4 == 0) = false → 1 ≤ pos7Up r := fun hodd => by
          have hnot0 : j0 % 4 ≠ 0 := by simpa using hodd
          have hne : r ≠ rK7Up := by intro heq; subst heq; exact hnot0 (by decide)
          rw [pos7Up_eq_pos (by omega)]; omega
        clear j hp3 hp5 hp7 hk7_cond hfine
        induction u with
        | zero =>
          have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
          rcases hpar with h0 | h2
          · have hb : (j0 % 4 == 0) = true := by simp [h0]
            have hd : pos7Up (r + 1) - pos7Up r = 1 := by
              have := pos7Up_adv_eq r 1 hge; rw [show jMin + 2 * r + 2 = j0 from rfl, hb] at this; dsimp at this; omega
            rw [hd]; simp [fvCoarse, hb]; ring
          · have hb : (j0 % 4 == 0) = false := by simp [h2]
            have hd : pos7Up (r + 1) - pos7Up r = 0 := by
              have := pos7Up_adv_eq r 1 hge; rw [show jMin + 2 * r + 2 = j0 from rfl, hb] at this; dsimp at this; omega
            rw [hd]; simp [fvCoarse, hb]
        | succ u ih =>
          rw [Finset.sum_range_succ, ih]
          have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
          rcases hpar with h0 | h2
          · have hb : (j0 % 4 == 0) = true := by simp [h0]
            have ha1 := pos7Up_adv_eq r (u + 1) hge; have ha2 := pos7Up_adv_eq r (u + 2) hge
            rw [show jMin + 2 * r + 2 = j0 from rfl, hb] at ha1 ha2; dsimp at ha1 ha2
            by_cases hev : (u + 1) % 2 = 0
            · have hd : pos7Up (r + (u + 2)) - pos7Up r = (pos7Up (r + (u + 1)) - pos7Up r) + 1 := by omega
              have hq : pos7Up (r + (u + 1)) - pos7Up r = (u + 1) / 2 := by omega
              rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
              simp only [fvCoarse, hb, ↓reduceIte, hev]
              have hdiv2 : 2 * ((u + 1) / 2) = u + 1 := by omega
              have hlin : (u + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) =
                  120 * (4 * ((u + 1) / 2)) * gk 7 (pos7Up r + (u + 1) / 2) := by
                calc (u + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2))
                    = (2 * ((u + 1) / 2)) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) := by rw [hdiv2]
                  _ = 120 * (4 * ((u + 1) / 2)) * gk 7 (pos7Up r + (u + 1) / 2) := by ring
              linarith
            · have hd : pos7Up (r + (u + 2)) - pos7Up r = pos7Up (r + (u + 1)) - pos7Up r := by omega
              rw [hd]; simp [fvCoarse, hb, hev]
          · have hb : (j0 % 4 == 0) = false := by simp [h2]
            have hpos7 := hpos_odd hb
            have ha1 := pos7Up_adv_eq r (u + 1) hge; have ha2 := pos7Up_adv_eq r (u + 2) hge
            rw [show jMin + 2 * r + 2 = j0 from rfl, hb] at ha1 ha2; dsimp at ha1 ha2
            by_cases hodd : (u + 1) % 2 = 1
            · have hd : pos7Up (r + (u + 2)) - pos7Up r = (pos7Up (r + (u + 1)) - pos7Up r) + 1 := by omega
              have hq : pos7Up (r + (u + 1)) - pos7Up r = (u + 1) / 2 := by omega
              rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
              simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
              have hdiv2 : u + 1 = 2 * ((u + 1) / 2) + 1 := by omega
              have hsub : 4 * pos7Up r - 2 + 2 = 4 * pos7Up r := by omega
              have hstep : 120 * (7 * off + 28 + (4 * pos7Up r - 2)) * gk 7 (pos7Up r + (u + 1) / 2) +
                  (u + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) =
                  120 * ((7 * off + 28) * gk 7 (pos7Up r + (u + 1) / 2) +
                    4 * (pos7Up r + (u + 1) / 2) * gk 7 (pos7Up r + (u + 1) / 2)) := by
                have hmul2 : (u + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) =
                    (2 * ((u + 1) / 2) + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) := congrArg (· * _) hdiv2
                rw [hmul2]
                have : (7 * off + 28 + (4 * pos7Up r - 2)) + 2 = 7 * off + 28 + 4 * pos7Up r := by omega
                calc 120 * (7 * off + 28 + (4 * pos7Up r - 2)) * gk 7 (pos7Up r + (u + 1) / 2) +
                        (2 * ((u + 1) / 2) + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2))
                    = 120 * ((7 * off + 28 + (4 * pos7Up r - 2)) + 2 + 4 * ((u + 1) / 2)) *
                        gk 7 (pos7Up r + (u + 1) / 2) := by ring
                  _ = 120 * ((7 * off + 28 + 4 * pos7Up r) + 4 * ((u + 1) / 2)) *
                        gk 7 (pos7Up r + (u + 1) / 2) := by rw [this]
                  _ = 120 * ((7 * off + 28) * gk 7 (pos7Up r + (u + 1) / 2) +
                        4 * (pos7Up r + (u + 1) / 2) * gk 7 (pos7Up r + (u + 1) / 2)) := by ring
              linarith
            · have hd : pos7Up (r + (u + 2)) - pos7Up r = pos7Up (r + (u + 1)) - pos7Up r := by omega
              rw [hd]; simp [fvCoarse, hb, hodd]
      have h7ge : pos7Up r ≤ pos7Up (r + (u + 1)) := by have := pos7Up_adv_eq r (u + 1) hge; omega
      have h7eq : pos7Up (r + (u + 1)) = pos7Up r + (pos7Up (r + (u + 1)) - pos7Up r) := by omega
      have h7q : ∑ i ∈ range (pos7Up r + (pos7Up (r + (u + 1)) - pos7Up r)), (4 * i) * gk 7 i =
          (∑ i ∈ range (pos7Up r), (4 * i) * gk 7 i) +
          ∑ i ∈ range (pos7Up (r + (u + 1)) - pos7Up r), (4 * (pos7Up r + i)) * gk 7 (pos7Up r + i) :=
        Finset.sum_range_add (fun i => (4 * i) * gk 7 i) _ _
      rw [hcoarse7, hP7, hQ7]; conv_rhs => rw [h7eq]
      rw [Finset.sum_range_add, h7q]; ring
  have hsum_split :
      ∑ v ∈ range (u + 1), oddStepFnUp hasK7 (j0 % 4 == 0) (pos3Up r) (pos5Up r) (pos7Up r) v =
      (280 * (3 * off + 3) * (∑ v ∈ range (u + 1), (fk 3 (pos3Up r + 2 * v) + fk 3 (pos3Up r + 2 * v + 1))) +
       280 * (∑ v ∈ range (u + 1), ((pos3Up r + 2 * v) * fk 3 (pos3Up r + 2 * v) +
         (pos3Up r + 2 * v + 1) * fk 3 (pos3Up r + 2 * v + 1)))) +
      (168 * (5 * off + 5) * (∑ v ∈ range (u + 1), (fk 5 (pos5Up r + 2 * v) + fk 5 (pos5Up r + 2 * v + 1))) +
       168 * (∑ v ∈ range (u + 1), ((pos5Up r + 2 * v) * fk 5 (pos5Up r + 2 * v) +
         (pos5Up r + 2 * v + 1) * fk 5 (pos5Up r + 2 * v + 1)))) +
      ∑ v ∈ range (u + 1),
        ((if hasK7 then (if (j0 % 4 == 0) = true then 120 * (7 * off + 28 + 4 * pos7Up r)
          else 120 * (7 * off + 28 + (4 * pos7Up r - 2))) else 0) *
            (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v else 0) +
         v * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v else 0))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; unfold oddStepFnUp; dsimp only; ring
  rw [hsum_split, ← (hfine (fk 3) (pos3Up r)).1, ← (hfine (fk 3) (pos3Up r)).2,
      ← (hfine (fk 5) (pos5Up r)).1, ← (hfine (fk 5) (pos5Up r)).2, hp3, hp5, hp7]
  have h35 : (280 * ((3 * off + 3) * P3 + Q3) + 168 * ((5 * off + 5) * P5 + Q5)) +
      ((280 * (3 * off + 3) * ∑ i ∈ range (2 * (u + 1)), fk 3 (pos3Up r + i) +
        280 * ∑ i ∈ range (2 * (u + 1)), (pos3Up r + i) * fk 3 (pos3Up r + i)) +
       (168 * (5 * off + 5) * ∑ i ∈ range (2 * (u + 1)), fk 5 (pos5Up r + i) +
        168 * ∑ i ∈ range (2 * (u + 1)), (pos5Up r + i) * fk 5 (pos5Up r + i))) =
      280 * ((3 * off + 3) * (∑ i ∈ range (pos3Up r + 2 * (u + 1)), fk 3 i) +
        ∑ i ∈ range (pos3Up r + 2 * (u + 1)), i * fk 3 i) +
      168 * ((5 * off + 5) * (∑ i ∈ range (pos5Up r + 2 * (u + 1)), fk 5 i) +
        ∑ i ∈ range (pos5Up r + 2 * (u + 1)), i * fk 5 i) := by
    rw [hP3, hQ3, hP5, hQ5, Finset.sum_range_add (fk 3), Finset.sum_range_add (fk 5),
        sum_shift_mul (fk 3), sum_shift_mul (fk 5)]; ring
  linarith [h35, hc7]

private theorem evenStepFnUp_telescope {hasK8 : Bool} {r u P2 Q2 P4 Q4 P6 Q6 P8 Q8 : ℕ}
    (hk8_cond : (hasK8 = false → r + u < rK8Up) ∧ (hasK8 = true → rK8Up ≤ r))
    (hP2 : P2 = ∑ i ∈ range (pos2Up r), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (pos2Up r), i * fk 2 i)
    (hP4 : P4 = ∑ i ∈ range (pos4Up r), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (pos4Up r), i * fk 4 i)
    (hP6 : P6 = ∑ i ∈ range (pos6Up r), gk 6 i) (hQ6 : Q6 = ∑ i ∈ range (pos6Up r), (4 * i) * gk 6 i)
    (hP8 : P8 = ∑ i ∈ range (pos8Up r), gk 8 i) (hQ8 : Q8 = ∑ i ∈ range (pos8Up r), (4 * i) * gk 8 i) :
    let j0 := jMin + 2 * r + 2
    let j := j0 + 2 * u
    ((840 * off - 3) * P2 + 420 * Q2 + (840 * off - 3) * P4 + 210 * Q4 +
      (840 * off - 3) * P6 + 140 * Q6 + (840 * off - 3) * P8 + 105 * Q8) +
      ∑ v ∈ range (u + 1), evenStepFnUp hasK8 (j0 % 4 == 0) (pos2Up r) (pos4Up r) (pos6Up r) (pos8Up r) v =
    (840 * off - 3) * (∑ i ∈ range (j - 2 * off - 1), fk 2 i) + 420 * (∑ i ∈ range (j - 2 * off - 1), i * fk 2 i) +
    (840 * off - 3) * (∑ i ∈ range (j - 4 * off - 3), fk 4 i) + 210 * (∑ i ∈ range (j - 4 * off - 3), i * fk 4 i) +
    (840 * off - 3) * (∑ i ∈ range ((j - 6 * off - 24) / 4 + 1), gk 6 i) +
      140 * (∑ i ∈ range ((j - 6 * off - 24) / 4 + 1), (4 * i) * gk 6 i) +
    (840 * off - 3) * (∑ i ∈ range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0), gk 8 i) +
      105 * (∑ i ∈ range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0), (4 * i) * gk 8 i) := by
  intro j0 j
  have hp2 : j - 2 * off - 1 = pos2Up r + 2 * (u + 1) := by dsimp [j, j0, pos2Up, jMin, off, r0, R]; omega
  have hp4 : j - 4 * off - 3 = pos4Up r + 2 * (u + 1) := by dsimp [j, j0, pos4Up, jMin, off, r0, R]; omega
  have hp6 : (j - 6 * off - 24) / 4 + 1 = pos6Up (r + (u + 1)) := by dsimp [j, j0, pos6Up, jMin, off, r0, R]; omega
  have hp8 : (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0) = pos8Up (r + (u + 1)) := by
    unfold pos8Up; simp only [show jMin + 2 * (r + (u + 1)) = j by dsimp [j, j0]; ring]
  have hfine (f : ℕ → ℕ) (p : ℕ) := sum_range_two_mul_pair f p u
  have hcoarse_low (g : ℕ → ℕ) (posFn : ℕ → ℕ) (c : ℕ)
      (hadv : ∀ K, posFn (r + K) = posFn r + (if (j0 % 4 == 0) = true then (K + 1) / 2 else K / 2))
      (hpos_odd : (j0 % 4 == 0) = false → 1 ≤ posFn r) :
      ∑ v ∈ range (u + 1),
        ((if (j0 % 4 == 0) = true then (840 * off - 3) + c * (4 * posFn r)
          else (840 * off - 3) + c * (4 * posFn r - 2)) * fvCoarse (j0 % 4 == 0) g (posFn r) v +
         v * ((2 * c) * fvCoarse (j0 % 4 == 0) g (posFn r) v)) =
      (840 * off - 3) * (∑ i ∈ range (posFn (r + (u + 1)) - posFn r), g (posFn r + i)) +
      c * (∑ i ∈ range (posFn (r + (u + 1)) - posFn r), (4 * (posFn r + i)) * g (posFn r + i)) := by
    clear j hp2 hp4 hp6 hp8 hk8_cond hfine
    induction u with
    | zero =>
      have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
      rcases hpar with h0 | h2
      · have hb : (j0 % 4 == 0) = true := by simp [h0]
        have hd : posFn (r + 1) - posFn r = 1 := by have := hadv 1; rw [hb] at this; dsimp at this; omega
        rw [hd]; simp [fvCoarse, hb]; ring
      · have hb : (j0 % 4 == 0) = false := by simp [h2]
        have hd : posFn (r + 1) - posFn r = 0 := by have := hadv 1; rw [hb] at this; dsimp at this; omega
        rw [hd]; simp [fvCoarse, hb]
    | succ u ih =>
      rw [Finset.sum_range_succ, ih]
      have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
      rcases hpar with h0 | h2
      · have hb : (j0 % 4 == 0) = true := by simp [h0]
        have ha1 := hadv (u + 1); have ha2 := hadv (u + 2)
        rw [hb] at ha1 ha2; dsimp at ha1 ha2
        by_cases hev : (u + 1) % 2 = 0
        · have hd : posFn (r + (u + 2)) - posFn r = (posFn (r + (u + 1)) - posFn r) + 1 := by omega
          have hq : posFn (r + (u + 1)) - posFn r = (u + 1) / 2 := by omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
          simp only [fvCoarse, hb, ↓reduceIte, hev]
          have hdiv2 : 2 * ((u + 1) / 2) = u + 1 := by omega
          have hlin : (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
              c * (4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by
            calc (u + 1) * (2 * c * g (posFn r + (u + 1) / 2))
                = (2 * ((u + 1) / 2)) * (2 * c * g (posFn r + (u + 1) / 2)) := by rw [hdiv2]
              _ = c * (4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by ring
          linarith
        · have hd : posFn (r + (u + 2)) - posFn r = posFn (r + (u + 1)) - posFn r := by omega
          rw [hd]; simp [fvCoarse, hb, hev]
      · have hb : (j0 % 4 == 0) = false := by simp [h2]
        have hp1 := hpos_odd hb
        have ha1 := hadv (u + 1); have ha2 := hadv (u + 2)
        rw [hb] at ha1 ha2; dsimp at ha1 ha2
        by_cases hodd : (u + 1) % 2 = 1
        · have hd : posFn (r + (u + 2)) - posFn r = (posFn (r + (u + 1)) - posFn r) + 1 := by omega
          have hq : posFn (r + (u + 1)) - posFn r = (u + 1) / 2 := by omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
          simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
          have hdiv2 : u + 1 = 2 * ((u + 1) / 2) + 1 := by omega
          have hsub : 4 * posFn r - 2 + 2 = 4 * posFn r := by omega
          have hstep : ((840 * off - 3) + c * (4 * posFn r - 2)) * g (posFn r + (u + 1) / 2) +
              (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
              (840 * off - 3) * g (posFn r + (u + 1) / 2) +
              c * (4 * (posFn r + (u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by
            have hmul2 : (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
                (2 * ((u + 1) / 2) + 1) * (2 * c * g (posFn r + (u + 1) / 2)) := congrArg (· * _) hdiv2
            rw [hmul2]
            calc ((840 * off - 3) + c * (4 * posFn r - 2)) * g (posFn r + (u + 1) / 2) +
                    (2 * ((u + 1) / 2) + 1) * (2 * c * g (posFn r + (u + 1) / 2))
                = (840 * off - 3) * g (posFn r + (u + 1) / 2) +
                    c * ((4 * posFn r - 2 + 2) + 4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by ring
              _ = (840 * off - 3) * g (posFn r + (u + 1) / 2) +
                    c * (4 * (posFn r + (u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by rw [hsub]; ring
          linarith
        · have hd : posFn (r + (u + 2)) - posFn r = posFn (r + (u + 1)) - posFn r := by omega
          rw [hd]; simp [fvCoarse, hb, hodd]
  have hc6 := hcoarse_low (gk 6) pos6Up 140 (fun K => pos6Up_adv_eq r K) (fun _ => by dsimp [pos6Up, jMin, off, r0, R]; omega)
  have hc8 :
      ((840 * off - 3) * P8 + 105 * Q8) +
      ∑ v ∈ range (u + 1),
        ((if hasK8 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 105 * (4 * pos8Up r)
          else (840 * off - 3) + 105 * (4 * pos8Up r - 2)) else 0) *
            (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Up r) v else 0) +
         v * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Up r) v else 0))) =
      (840 * off - 3) * (∑ i ∈ range (pos8Up (r + (u + 1))), gk 8 i) +
      105 * (∑ i ∈ range (pos8Up (r + (u + 1))), (4 * i) * gk 8 i) := by
    cases hasK8 with
    | false =>
      have hlt := hk8_cond.1 rfl
      have hz0 : pos8Up r = 0 := pos8Up_eq_zero (by omega)
      have hz1 : pos8Up (r + (u + 1)) = 0 := pos8Up_eq_zero (by omega)
      simp [hP8, hQ8, hz0, hz1]
    | true =>
      have hge := hk8_cond.2 rfl
      simp only [↓reduceIte]
      have h8 := hcoarse_low (gk 8) pos8Up 105 (fun K => pos8Up_adv_eq r K hge) (fun hodd => by
        have hnot0 : j0 % 4 ≠ 0 := by simpa using hodd
        have hne : r ≠ rK8Up := by
          intro heq; subst heq; exact hnot0 (by decide)
        rw [pos8Up_eq_pos (by omega)]; omega)
      have h8ge : pos8Up r ≤ pos8Up (r + (u + 1)) := by have := pos8Up_adv_eq r (u + 1) hge; omega
      have h8eq : pos8Up (r + (u + 1)) = pos8Up r + (pos8Up (r + (u + 1)) - pos8Up r) := by omega
      have h8q : ∑ i ∈ range (pos8Up r + (pos8Up (r + (u + 1)) - pos8Up r)), (4 * i) * gk 8 i =
          (∑ i ∈ range (pos8Up r), (4 * i) * gk 8 i) +
          ∑ i ∈ range (pos8Up (r + (u + 1)) - pos8Up r), (4 * (pos8Up r + i)) * gk 8 (pos8Up r + i) :=
        Finset.sum_range_add (fun i => (4 * i) * gk 8 i) _ _
      rw [h8, hP8, hQ8]; conv_rhs => rw [h8eq]
      rw [Finset.sum_range_add, h8q]; ring
  have hsum_split :
      ∑ v ∈ range (u + 1), evenStepFnUp hasK8 (j0 % 4 == 0) (pos2Up r) (pos4Up r) (pos6Up r) (pos8Up r) v =
      ((840 * off - 3) * (∑ v ∈ range (u + 1), (fk 2 (pos2Up r + 2 * v) + fk 2 (pos2Up r + 2 * v + 1))) +
       420 * (∑ v ∈ range (u + 1), ((pos2Up r + 2 * v) * fk 2 (pos2Up r + 2 * v) +
         (pos2Up r + 2 * v + 1) * fk 2 (pos2Up r + 2 * v + 1)))) +
      ((840 * off - 3) * (∑ v ∈ range (u + 1), (fk 4 (pos4Up r + 2 * v) + fk 4 (pos4Up r + 2 * v + 1))) +
       210 * (∑ v ∈ range (u + 1), ((pos4Up r + 2 * v) * fk 4 (pos4Up r + 2 * v) +
         (pos4Up r + 2 * v + 1) * fk 4 (pos4Up r + 2 * v + 1)))) +
      (∑ v ∈ range (u + 1),
        ((if (j0 % 4 == 0) = true then (840 * off - 3) + 140 * (4 * pos6Up r)
          else (840 * off - 3) + 140 * (4 * pos6Up r - 2)) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Up r) v +
         v * ((2 * 140) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Up r) v))) +
      (∑ v ∈ range (u + 1),
        ((if hasK8 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 105 * (4 * pos8Up r)
          else (840 * off - 3) + 105 * (4 * pos8Up r - 2)) else 0) *
            (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Up r) v else 0) +
         v * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Up r) v else 0)))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; unfold evenStepFnUp; dsimp only; ring
  have h6ge : pos6Up r ≤ pos6Up (r + (u + 1)) := by have := pos6Up_adv_eq r (u + 1); omega
  have h6eq : pos6Up (r + (u + 1)) = pos6Up r + (pos6Up (r + (u + 1)) - pos6Up r) := by omega
  have h6q : ∑ i ∈ range (pos6Up r + (pos6Up (r + (u + 1)) - pos6Up r)), (4 * i) * gk 6 i =
      (∑ i ∈ range (pos6Up r), (4 * i) * gk 6 i) +
      ∑ i ∈ range (pos6Up (r + (u + 1)) - pos6Up r), (4 * (pos6Up r + i)) * gk 6 (pos6Up r + i) :=
    Finset.sum_range_add (fun i => (4 * i) * gk 6 i) _ _
  rw [hsum_split, hc6, ← (hfine (fk 2) (pos2Up r)).1, ← (hfine (fk 2) (pos2Up r)).2,
      ← (hfine (fk 4) (pos4Up r)).1, ← (hfine (fk 4) (pos4Up r)).2,
      hp2, hp4, hp6, hp8]
  have h24 : ((840 * off - 3) * P2 + 420 * Q2 + (840 * off - 3) * P4 + 210 * Q4 +
        (840 * off - 3) * P6 + 140 * Q6) +
      (((840 * off - 3) * ∑ i ∈ range (2 * (u + 1)), fk 2 (pos2Up r + i) +
        420 * ∑ i ∈ range (2 * (u + 1)), (pos2Up r + i) * fk 2 (pos2Up r + i)) +
       ((840 * off - 3) * ∑ i ∈ range (2 * (u + 1)), fk 4 (pos4Up r + i) +
        210 * ∑ i ∈ range (2 * (u + 1)), (pos4Up r + i) * fk 4 (pos4Up r + i)) +
       ((840 * off - 3) * ∑ i ∈ range (pos6Up (r + (u + 1)) - pos6Up r), gk 6 (pos6Up r + i) +
        140 * ∑ i ∈ range (pos6Up (r + (u + 1)) - pos6Up r), (4 * (pos6Up r + i)) * gk 6 (pos6Up r + i))) =
      (840 * off - 3) * (∑ i ∈ range (pos2Up r + 2 * (u + 1)), fk 2 i) +
        420 * (∑ i ∈ range (pos2Up r + 2 * (u + 1)), i * fk 2 i) +
      (840 * off - 3) * (∑ i ∈ range (pos4Up r + 2 * (u + 1)), fk 4 i) +
        210 * (∑ i ∈ range (pos4Up r + 2 * (u + 1)), i * fk 4 i) +
      (840 * off - 3) * (∑ i ∈ range (pos6Up (r + (u + 1))), gk 6 i) +
        140 * (∑ i ∈ range (pos6Up (r + (u + 1))), (4 * i) * gk 6 i) := by
    rw [hP2, hQ2, hP4, hQ4, hP6, hQ6]
    conv_rhs => rw [h6eq]
    rw [Finset.sum_range_add (fk 2), Finset.sum_range_add (fk 4), Finset.sum_range_add (gk 6),
        sum_shift_mul (fk 2), sum_shift_mul (fk 4), h6q]; ring
  linarith [h24, hc8]

set_option maxHeartbeats 800000 in
theorem checkTileUp_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {limit : ℕ} (hlim_le : limit ≤ nGrid - 1)
    {gs gs' : GridStateUp} (hgs : gs.Valid) (hlt : gs.r < limit)
    (hk7_cond : (hasK7 = false → limit ≤ rK7Up) ∧ (hasK7 = true → rK7Up ≤ gs.r))
    (hk8_cond : (hasK8 = false → limit ≤ rK8Up) ∧ (hasK8 = true → rK8Up ≤ gs.r))
    (hok : checkTileUp pctx gctx hasK7 hasK8 limit gs = (true, gs')) :
    gs'.Valid ∧ gs.r < gs'.r ∧ gs'.r ≤ limit ∧
    ∀ r, gs.r ≤ r → r < gs'.r → psiGridIneqUp r := by
  have hbd_c := hbd; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbdP1, hbdQ1, hbdWcB⟩ := hbd_c
  have hgctx_c := hgctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hglogLo, hglogHi, hgP1, hgQ1, hgwcB⟩ := hgctx_c
  have hgs_c := hgs
  obtain ⟨hrN, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8,
    hst2, hb2, hbb2, htot2, hst3, hb3, hbb3, htot3, hst4, hb4, hbb4, htot4, hst5, hb5, hbb5, htot5,
    hst6, hb6, hbb6, htot6, hst7, hb7, hbb7, htot7, hst8, hb8, hbb8, htot8, hmob⟩ := hgs_c
  unfold checkTileUp at hok; dsimp only at hok
  let j0 := jMin + 2 * gs.r + 2
  let maxK := min 1024 (limit - gs.r)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo := x0.1 / B
  cases hmob_step : advanceMob roughMu M847f.RoundedLog.logNatBounds56
      gctx.logBLo56 gctx.logBHi56 dLo gs.mob with
  | mk okMob mob1 =>
  rw [hmob_step] at hok; dsimp only at hok
  cases okMob with | false => simp at hok | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hmob1 := advanceMob_sound
    (by rw [hglogLo]; exact logB_bounds56.1) (by rw [hglogHi]; exact logB_bounds56.2)
    (fun n hn => M847f.RoundedLog.logNatBounds56_spec hn) hmob hmob_step
  let dNext := nextNonZeroMuLoop roughMu 1000 (dLo + 1)
  cases hchk1 : tileChkW j0 dNext 1 with
  | false => rw [hchk1] at hok; simp at hok
  | true =>
  rw [hchk1] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  let K := M847f.Stage3.findTileWidth (tileChkW j0 dNext) maxK
  have hK_spec := M847f.Stage3.findTileWidth_spec (tileChkW j0 dNext) (maxK := maxK) (by dsimp [maxK]; omega) hchk1
  obtain ⟨hK1, hK_le_max, hK_chk⟩ := hK_spec
  have hK1024 : K ≤ 1024 := le_trans hK_le_max (Nat.min_le_left _ _)
  have hKr_le : gs.r + K ≤ limit := by have := le_trans hK_le_max (Nat.min_le_right _ _); omega
  have hp2_bd : pos2Up gs.r + 2048 ≤ st2End := by dsimp [pos2Up, st2End, st2Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp3_bd : pos3Up gs.r + 2048 ≤ st3End := by dsimp [pos3Up, st3End, st3Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp4_bd : pos4Up gs.r + 2048 ≤ st4End := by dsimp [pos4Up, st4End, st4Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp5_bd : pos5Up gs.r + 2048 ≤ st5End := by dsimp [pos5Up, st5End, st5Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp6_bd : pos6Up gs.r + 512 ≤ st6End := by dsimp [pos6Up, st6End, st6Base, jMin, jMax, off, r0, R, Lc, nGrid] at hrN ⊢; omega
  have hp7_bd : pos7Up gs.r + 512 ≤ st7End := by
    by_cases h7 : gs.r ≤ rK7Up
    · rw [pos7Up_eq_zero h7]; decide
    · rw [pos7Up_eq_pos (by omega)]; dsimp [st7End, st7Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_bd : pos8Up gs.r + 512 ≤ st8End := by
    by_cases h8 : gs.r ≤ rK8Up
    · rw [pos8Up_eq_zero h8]; decide
    · rw [pos8Up_eq_pos (by omega)]; dsimp [st8End, st8Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  cases hsl2 : gs.st2.slice (pos2Up gs.r) 2048 with | mk st2' raw2 =>
  cases hsl3 : gs.st3.slice (pos3Up gs.r) 2048 with | mk st3' raw3 =>
  cases hsl4 : gs.st4.slice (pos4Up gs.r) 2048 with | mk st4' raw4 =>
  cases hsl5 : gs.st5.slice (pos5Up gs.r) 2048 with | mk st5' raw5 =>
  cases hsl6 : gs.st6.slice (pos6Up gs.r) 512 with | mk st6' raw6 =>
  cases hsl7 : (if hasK7 then gs.st7.slice (pos7Up gs.r) 512 else (gs.st7, 0)) with | mk st7' raw7 =>
  cases hsl8 : (if hasK8 then gs.st8.slice (pos8Up gs.r) 512 else (gs.st8, 0)) with | mk st8' raw8 =>
  rw [hsl2, hsl3, hsl4, hsl5, hsl6, hsl7, hsl8] at hok; dsimp only at hok
  have hswar_ok : tileCheckSwarUp gctx K
      (tileAffineBoundsUp j0 K x0.1 x0.2 mob1.H_hi mob1.M_int mob1.L_lo mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56).1
      (tileAffineBoundsUp j0 K x0.1 x0.2 mob1.H_hi mob1.M_int mob1.L_lo mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56).2
      (840 * ((off + 1) * gctx.P1 + gctx.Q1) + 280 * ((3 * off + 3) * gs.P3 + gs.Q3) +
        168 * ((5 * off + 5) * gs.P5 + gs.Q5) + 120 * ((7 * off + 28) * gs.P7 + gs.Q7))
      ((840 * off - 3) * gs.P2 + 420 * gs.Q2 + (840 * off - 3) * gs.P4 + 210 * gs.Q4 +
        (840 * off - 3) * gs.P6 + 140 * gs.Q6 + (840 * off - 3) * gs.P8 + 105 * gs.Q8)
      (tileDeltaOddUp gctx hasK7 (j0 % 4 == 0) (pos3Up gs.r) (pos5Up gs.r) (pos7Up gs.r) raw3 raw5 raw7)
      (tileDeltaEvenUp gctx hasK8 (j0 % 4 == 0) (pos2Up gs.r) (pos4Up gs.r) (pos6Up gs.r) (pos8Up gs.r) raw2 raw4 raw6 raw8) = true :=
    if_not_false_eq_true (congrArg Prod.fst hok)
  rw [hswar_ok] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hok
  subst hok
  have s2 := slice_2048_lo_hi_24 hst2 hb2 hbb2 (by omega) hsl2; dsimp only at s2
  obtain ⟨h2v, h2b, h2bb, h2tot, h2raw, h2lt, h2lo, h2hi⟩ := s2
  have s3 := slice_2048_lo_hi_24 hst3 hb3 hbb3 (by omega) hsl3; dsimp only at s3
  obtain ⟨h3v, h3b, h3bb, h3tot, h3raw, h3lt, h3lo, h3hi⟩ := s3
  have s4 := slice_2048_lo_hi_24 hst4 hb4 hbb4 (by omega) hsl4; dsimp only at s4
  obtain ⟨h4v, h4b, h4bb, h4tot, h4raw, h4lt, h4lo, h4hi⟩ := s4
  have s5 := slice_2048_lo_hi_24 hst5 hb5 hbb5 (by omega) hsl5; dsimp only at s5
  obtain ⟨h5v, h5b, h5bb, h5tot, h5raw, h5lt, h5lo, h5hi⟩ := s5
  let isEven : Bool := j0 % 4 == 0
  have s6 := slice_512_coarse_24 isEven hst6 hb6 hbb6 (by omega) hsl6; dsimp only at s6
  obtain ⟨h6v, h6b, h6bb, h6tot, h6raw, h6lt, h6w⟩ := s6
  have s7_all : st7'.Valid (gk 7) ∧ st7'.baseIdx ≤ pos7Up gs.r ∧ st7'.blockBins = 16384 ∧
      st7'.baseIdx + st7'.blocks.length * st7'.blockBins = st7End ∧
      (hasK7 = true → raw7 = word (2 ^ 24) 512 (fun i => gk 7 (pos7Up gs.r + i))) ∧
      (hasK7 = true → ∀ i < 512, gk 7 (pos7Up gs.r + i) < 2 ^ 24) ∧
      (hasK7 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 7) (pos7Up gs.r))) := by
    cases hasK7 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsl7
      obtain ⟨rfl, rfl⟩ := hsl7
      exact ⟨hst7, hb7, hbb7, htot7, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl7
      have s7 := slice_512_coarse_24 isEven hst7 hb7 hbb7 (by omega) hsl7; dsimp only at s7
      exact ⟨s7.1, s7.2.1, s7.2.2.1, by rw [s7.2.2.2.1, htot7], fun _ => s7.2.2.2.2.1, fun _ => s7.2.2.2.2.2.1, fun _ => s7.2.2.2.2.2.2⟩
  obtain ⟨h7v, h7b, h7bb, h7tot, h7raw, h7lt, h7w⟩ := s7_all
  have s8_all : st8'.Valid (gk 8) ∧ st8'.baseIdx ≤ pos8Up gs.r ∧ st8'.blockBins = 16384 ∧
      st8'.baseIdx + st8'.blocks.length * st8'.blockBins = st8End ∧
      (hasK8 = true → raw8 = word (2 ^ 24) 512 (fun i => gk 8 (pos8Up gs.r + i))) ∧
      (hasK8 = true → ∀ i < 512, gk 8 (pos8Up gs.r + i) < 2 ^ 24) ∧
      (hasK8 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 8) (pos8Up gs.r))) := by
    cases hasK8 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsl8
      obtain ⟨rfl, rfl⟩ := hsl8
      exact ⟨hst8, hb8, hbb8, htot8, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl8
      have s8 := slice_512_coarse_24 isEven hst8 hb8 hbb8 (by omega) hsl8; dsimp only at s8
      exact ⟨s8.1, s8.2.1, s8.2.2.1, by rw [s8.2.2.2.1, htot8], fun _ => s8.2.2.2.2.1, fun _ => s8.2.2.2.2.2.1, fun _ => s8.2.2.2.2.2.2⟩
  obtain ⟨h8v, h8b, h8bb, h8tot, h8raw, h8lt, h8w⟩ := s8_all
  have hp2_le : pos2Up gs.r < 2 ^ 29 := by dsimp [pos2Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp3_le : pos3Up gs.r < 2 ^ 29 := by dsimp [pos3Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp4_le : pos4Up gs.r < 2 ^ 29 := by dsimp [pos4Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp5_le : pos5Up gs.r < 2 ^ 29 := by dsimp [pos5Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp6_le : pos6Up gs.r < 2 ^ 26 := by dsimp [pos6Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp7_le : pos7Up gs.r < 2 ^ 26 := by
    by_cases h7 : gs.r ≤ rK7Up
    · rw [pos7Up_eq_zero h7]; decide
    · rw [pos7Up_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_le : pos8Up gs.r < 2 ^ 25 := by
    by_cases h8 : gs.r ≤ rK8Up
    · rw [pos8Up_eq_zero h8]; decide
    · rw [pos8Up_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hdOdd := tileDeltaOddUp_spec hgctx hp3_le hp5_le hp7_le h3lt h3lo h3hi h5lt h5lo h5hi h7lt h7w
  have hdEven := tileDeltaEvenUp_spec hgctx hp2_le hp4_le hp6_le hp8_le h2lt h2lo h2hi h4lt h4lo h4hi h6lt h6w h8lt h8w
  have hswar_all := tileCheckSwarUp_spec hgctx hK1024 hdOdd.1 hdOdd.2 hdEven.1 hdEven.2 hswar_ok
  refine ⟨?_, by change gs.r < gs.r + K; omega, by change gs.r + K ≤ limit; exact hKr_le, ?_⟩
  · exact tileAdvanceStateUp_valid hp hlim_le hgs hK1024 hKr_le hk7_cond hk8_cond
      h2v h2b h2bb (by rw [h2tot, htot2]) h2raw h2lt
      h3v h3b h3bb (by rw [h3tot, htot3]) h3raw h3lt
      h4v h4b h4bb (by rw [h4tot, htot4]) h4raw h4lt
      h5v h5b h5bb (by rw [h5tot, htot5]) h5raw h5lt
      h6v h6b h6bb (by rw [h6tot, htot6]) h6raw h6lt
      h7v h7b h7bb h7tot h7raw h7lt
      h8v h8b h8bb h8tot h8raw h8lt hmob1.1
  · intro r hr_lo hr_hi
    change r < gs.r + K at hr_hi
    let u := r - gs.r
    have hu : u < K := by dsimp [u]; omega
    have hj_eq : jMin + 2 * r + 2 = j0 + 2 * u := by dsimp [j0, u]; omega
    have hj_prev_eq : jMin + 2 * r = j0 + 2 * u - 2 := by dsimp [j0, u]; omega
    unfold psiGridIneqUp; rw [hj_eq, hj_prev_eq]
    have hju_le_max : j0 + 2 * u ≤ jMax := by dsimp [j0, jMax, jMin, nGrid] at hrN hlim_le hKr_le hu ⊢; omega
    have hj0_ge : jMin + 2 ≤ j0 := by dsimp [j0]; omega
    have hj0_divR : j0 / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hrN ⊢; omega
    have hjend_divR : (j0 + 2 * (K - 1)) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hlim_le hKr_le hK1 ⊢; omega
    have hx0_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
      (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') hj0_divR
    have hx0_nd := expHalf_node_bounds hj0_divR
    have hxend_nd := expHalf_node_bounds hjend_divR
    have hnode_ge_x0 : x0.1 ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) :=
      le_trans hx0_nd.1 (M847f.MonotonicityBridge.node_mono (by omega))
    have hnode_le_end : M847f.MonotonicityBridge.node (j0 + 2 * u) ≤
        (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))).2 :=
      le_trans (M847f.MonotonicityBridge.node_mono (by omega)) hxend_nd.2
    have hprev_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u - 2) :=
      le_trans hmin_br (le_trans (expHalf_node_bounds (by decide)).1 (M847f.MonotonicityBridge.node_mono (by omega)))
    have hnode_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) :=
      le_trans hprev_ge_B (M847f.MonotonicityBridge.node_mono (by omega))
    have hnode_lt_max : M847f.MonotonicityBridge.node (j0 + 2 * u) < (Dmax + 1) * B :=
      lt_of_le_of_lt (le_trans (M847f.MonotonicityBridge.node_mono (by omega)) (expHalf_node_bounds (by decide)).2) hmax_br
    have hD_le : mob1.D ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B := by
      rw [hmob1.2]; exact Nat.div_le_div_right hnode_ge_x0
    have hD_zero : ∀ d, mob1.D < d → d ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B → roughMu d = 0 := by
      intro d hd1 hd2
      have hspec_next := nextNonZeroMuLoop_spec roughMu 1000 (dLo + 1)
      have hchk_lt : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))).2 < dNext * B := by
        simpa [tileChkW, decide_eq_true_eq] using hK_chk
      have hlt_dNext : M847f.MonotonicityBridge.node (j0 + 2 * u) / B < dNext :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (lt_of_le_of_lt hnode_le_end hchk_lt)
      rw [hmob1.2] at hd1
      exact hspec_next.2 d (by omega) (by omega)
    have hodd_tel := oddStepFnUp_telescope (hasK7 := hasK7) (u := u) (P1 := bd.P1) (Q1 := bd.Q1)
      ⟨fun h => by have := hk7_cond.1 h; omega, hk7_cond.2⟩ hP3 hQ3 hP5 hQ5 hP7 hQ7
    have heven_tel := evenStepFnUp_telescope (hasK8 := hasK8) (u := u)
      ⟨fun h => by have := hk8_cond.1 h; omega, hk8_cond.2⟩ hP2 hQ2 hP4 hQ4 hP6 hQ6 hP8 hQ8
    have hswar_u := hswar_all u hu
    rw [hgP1, hgQ1] at hswar_u
    rw [hodd_tel, heven_tel] at hswar_u
    have hshort_u := short_840M_upper (j := j0 + 2 * u) (by omega) (by omega)
      (lt_of_lt_of_le (by decide) hnode_ge_B)
      bd.P1 bd.Q1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hbdP1 hbdQ1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    dsimp only at hshort_u
    exact psi_grid_ineq_up_from_swar (j0 := j0) (K := K) (u := u) (X0_lo := x0.1) (X0_hi := x0.2)
      (mob := mob1) hj0_ge hju_le_max hK1 hK1024 hu hx0_br.1 hx0_br.2
      hmob1.1 hD_le hD_zero hnode_lt_max hprev_ge_B
      (by rw [hgwcB, hbdWcB, hglogLo]) hshort_u hswar_u

theorem walkTilesLoopUp_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {limit : ℕ} (hlim_le : limit ≤ nGrid - 1)
    (hk7_lim : hasK7 = false → limit ≤ rK7Up)
    (hk8_lim : hasK8 = false → limit ≤ rK8Up) :
    ∀ (fuel : ℕ) (gs gsEnd : GridStateUp),
      gs.Valid → gs.r ≤ limit → (hasK7 = true → rK7Up ≤ gs.r) → (hasK8 = true → rK8Up ≤ gs.r) →
      walkTilesLoopUp pctx gctx hasK7 hasK8 limit fuel gs = (true, gsEnd) →
      gsEnd.Valid ∧ gsEnd.r = limit ∧ ∀ r, gs.r ≤ r → r < limit → psiGridIneqUp r := by
  intro fuel
  induction fuel with
  | zero =>
    intro gs gsEnd hgs hstart _ _ hok
    simp only [walkTilesLoopUp, Prod.mk.injEq, decide_eq_true_eq] at hok
    obtain ⟨hge, rfl⟩ := hok
    exact ⟨hgs, by omega, fun r hr1 hr2 => by omega⟩
  | succ fuel ih =>
    intro gs gsEnd hgs hstart hk7_ge hk8_ge hok
    unfold walkTilesLoopUp at hok
    by_cases hdone : limit ≤ gs.r
    · rw [ite_eq_left hdone] at hok
      simp only [Prod.mk.injEq, true_and] at hok; subst hok
      exact ⟨hgs, by omega, fun r hr1 hr2 => by omega⟩
    · rw [ite_eq_right hdone] at hok
      cases htile : checkTileUp pctx gctx hasK7 hasK8 limit gs with
      | mk ok1 gs1 =>
        rw [htile] at hok; dsimp only at hok
        cases ok1 with
        | false => simp at hok
        | true =>
          simp only [↓reduceIte] at hok
          have ht := checkTileUp_sound hbd hp hgctx hmin_br hmax_br hlim_le hgs (by omega) ⟨hk7_lim, hk7_ge⟩ ⟨hk8_lim, hk8_ge⟩ htile
          have hrest := ih gs1 gsEnd ht.1 ht.2.2.1 (fun h => le_trans (hk7_ge h) ht.2.1.le) (fun h => le_trans (hk8_ge h) ht.2.1.le) hok
          refine ⟨hrest.1, hrest.2.1, fun r hr1 hr2 => ?_⟩
          by_cases hlt1 : r < gs1.r
          · exact ht.2.2.2 r hr1 hlt1
          · exact hrest.2.2 r (by omega) hr2

structure GridCheckpointUp where
  r : ℕ
  P2 : ℕ
  Q2 : ℕ
  P3 : ℕ
  Q3 : ℕ
  P4 : ℕ
  Q4 : ℕ
  P5 : ℕ
  Q5 : ℕ
  P6 : ℕ
  Q6 : ℕ
  P7 : ℕ
  Q7 : ℕ
  P8 : ℕ
  Q8 : ℕ
  mob : MobState

def GridCheckpointUp.Valid (cp : GridCheckpointUp) : Prop :=
  cp.r ≤ nGrid - 1 ∧
  cp.P2 = ∑ i ∈ range (pos2Up cp.r), fk 2 i ∧ cp.Q2 = ∑ i ∈ range (pos2Up cp.r), i * fk 2 i ∧
  cp.P3 = ∑ i ∈ range (pos3Up cp.r), fk 3 i ∧ cp.Q3 = ∑ i ∈ range (pos3Up cp.r), i * fk 3 i ∧
  cp.P4 = ∑ i ∈ range (pos4Up cp.r), fk 4 i ∧ cp.Q4 = ∑ i ∈ range (pos4Up cp.r), i * fk 4 i ∧
  cp.P5 = ∑ i ∈ range (pos5Up cp.r), fk 5 i ∧ cp.Q5 = ∑ i ∈ range (pos5Up cp.r), i * fk 5 i ∧
  cp.P6 = ∑ i ∈ range (pos6Up cp.r), gk 6 i ∧ cp.Q6 = ∑ i ∈ range (pos6Up cp.r), (4 * i) * gk 6 i ∧
  cp.P7 = ∑ i ∈ range (pos7Up cp.r), gk 7 i ∧ cp.Q7 = ∑ i ∈ range (pos7Up cp.r), (4 * i) * gk 7 i ∧
  cp.P8 = ∑ i ∈ range (pos8Up cp.r), gk 8 i ∧ cp.Q8 = ∑ i ∈ range (pos8Up cp.r), (4 * i) * gk 8 i ∧
  cp.mob.Valid roughMu

def toCheckpointUp (gs : GridStateUp) : GridCheckpointUp :=
  ⟨gs.r, gs.P2, gs.Q2, gs.P3, gs.Q3, gs.P4, gs.Q4, gs.P5, gs.Q5,
    gs.P6, gs.Q6, gs.P7, gs.Q7, gs.P8, gs.Q8, gs.mob⟩

def resumeGridStateUp (pd : PowerData) (cp : GridCheckpointUp) : GridStateUp :=
  ⟨cp.r, cp.P2, cp.Q2, cp.P3, cp.Q3, cp.P4, cp.Q4, cp.P5, cp.Q5,
    cp.P6, cp.Q6, cp.P7, cp.Q7, cp.P8, cp.Q8,
    pd.st2.advance (pos2Up cp.r), pd.st3.advance (pos3Up cp.r),
    pd.st4.advance (pos4Up cp.r), pd.st5.advance (pos5Up cp.r),
    pd.st6.advance (pos6Up cp.r), pd.st7.advance (pos7Up cp.r),
    pd.st8.advance (pos8Up cp.r), cp.mob⟩

def initCpUp (pd : PowerData) : GridCheckpointUp :=
  ⟨0, pd.P2Up, pd.Q2Up, pd.P3Up, pd.Q3Up, pd.P4Up, pd.Q4Up, pd.P5Up, pd.Q5Up,
    pd.P6Up, pd.Q6Up, 0, 0, 0, 0, MobState.init⟩

theorem initCpUp_valid {pd : PowerData} (hpd : pd.Valid) : (initCpUp pd).Valid := by
  obtain ⟨hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, -⟩ := hpd
  have hz7 : pos7Up 0 = 0 := by decide
  have hz8 : pos8Up 0 = 0 := by decide
  unfold GridCheckpointUp.Valid initCpUp; dsimp only
  exact ⟨by decide, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6,
    by simp [hz7], by simp [hz7], by simp [hz8], by simp [hz8], MobState.init_valid roughMu⟩

theorem toCheckpointUp_valid {gs : GridStateUp} (h : gs.Valid) : (toCheckpointUp gs).Valid := by
  obtain ⟨a1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := h
  exact ⟨a1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, hm⟩

theorem resumeGridStateUp_valid {pd : PowerData} (hpd : pd.Valid)
    {cp : GridCheckpointUp} (hcp : cp.Valid) : (resumeGridStateUp pd cp).Valid := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    s2, b2, bb2, l2, s3, b3, bb3, l3, s4, b4, bb4, l4, s5, b5, bb5, l5,
    s6, b6, bb6, l6, s7, b7, bb7, l7, s8, b8, bb8, l8⟩ := hpd
  obtain ⟨hrN, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8, hmob⟩ := hcp
  have hp2_ge : pd.st2.baseIdx ≤ pos2Up cp.r := by rw [b2]; dsimp [st2Base, pos2Up, jMin, off, r0, R, L]; omega
  have hp3_ge : pd.st3.baseIdx ≤ pos3Up cp.r := by rw [b3]; dsimp [st3Base, pos3Up, jMin, off, r0, R, L]; omega
  have hp4_ge : pd.st4.baseIdx ≤ pos4Up cp.r := by rw [b4]; dsimp [st4Base, pos4Up, jMin, off, r0, R, L]; omega
  have hp5_ge : pd.st5.baseIdx ≤ pos5Up cp.r := by rw [b5]; dsimp [st5Base, pos5Up, jMin, off, r0, R, L]; omega
  have hp6_ge : pd.st6.baseIdx ≤ pos6Up cp.r := by rw [b6]; dsimp [st6Base, pos6Up, jMin, off, r0, R, Lc]; omega
  have hp7_ge : pd.st7.baseIdx ≤ pos7Up cp.r := by rw [b7]; dsimp [st7Base]; omega
  have hp8_ge : pd.st8.baseIdx ≤ pos8Up cp.r := by rw [b8]; dsimp [st8Base]; omega
  have a2 := pd.st2.advance_spec s2 hp2_ge
  have a3 := pd.st3.advance_spec s3 hp3_ge
  have a4 := pd.st4.advance_spec s4 hp4_ge
  have a5 := pd.st5.advance_spec s5 hp5_ge
  have a6 := pd.st6.advance_spec s6 hp6_ge
  have a7 := pd.st7.advance_spec s7 hp7_ge
  have a8 := pd.st8.advance_spec s8 hp8_ge
  unfold GridStateUp.Valid resumeGridStateUp; dsimp only
  exact ⟨hrN, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8,
    a2.1, a2.2.2.2.1, by rw [a2.2.1, bb2], by rw [a2.2.2.1, b2, bb2, l2]; rfl,
    a3.1, a3.2.2.2.1, by rw [a3.2.1, bb3], by rw [a3.2.2.1, b3, bb3, l3]; rfl,
    a4.1, a4.2.2.2.1, by rw [a4.2.1, bb4], by rw [a4.2.2.1, b4, bb4, l4]; rfl,
    a5.1, a5.2.2.2.1, by rw [a5.2.1, bb5], by rw [a5.2.2.1, b5, bb5, l5]; rfl,
    a6.1, a6.2.2.2.1, by rw [a6.2.1, bb6], by rw [a6.2.2.1, b6, bb6, l6]; rfl,
    a7.1, a7.2.2.2.1, by rw [a7.2.1, bb7], by rw [a7.2.2.1, b7, bb7, l7]; rfl,
    a8.1, a8.2.2.2.1, by rw [a8.2.1, bb8], by rw [a8.2.2.1, b8, bb8, l8]; rfl, hmob⟩

def walkStepUp (pctx : ProfileCtx) (gctx : GridCtx) (pd : PowerData)
    (hasK7 hasK8 : Bool) (lim fuel : ℕ) (cp0 : GridCheckpointUp) : Bool × GridCheckpointUp :=
  let res := walkTilesLoopUp pctx gctx hasK7 hasK8 lim fuel (resumeGridStateUp pd cp0)
  (res.1, toCheckpointUp res.2)

theorem walkStepUp_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    {pd : PowerData} (hpd : pd.Valid)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {lim fuel : ℕ} (hlim_le : lim ≤ nGrid - 1)
    {cp0 : GridCheckpointUp} (hcp0 : cp0.Valid) (hstart : cp0.r ≤ lim)
    (hk7_lim : hasK7 = false → lim ≤ rK7Up) (hk7_ge : hasK7 = true → rK7Up ≤ cp0.r)
    (hk8_lim : hasK8 = false → lim ≤ rK8Up) (hk8_ge : hasK8 = true → rK8Up ≤ cp0.r)
    {v : Bool × GridCheckpointUp}
    (hv : v = walkStepUp pctx gctx pd hasK7 hasK8 lim fuel cp0)
    (hok : v.1 = true) :
    v.2.Valid ∧ v.2.r = lim ∧ ∀ r, cp0.r ≤ r → r < lim → psiGridIneqUp r := by
  rw [hv] at hok ⊢
  unfold walkStepUp at hok ⊢; dsimp only at hok ⊢
  have hloop : walkTilesLoopUp pctx gctx hasK7 hasK8 lim fuel (resumeGridStateUp pd cp0) =
      (true, (walkTilesLoopUp pctx gctx hasK7 hasK8 lim fuel (resumeGridStateUp pd cp0)).2) :=
    Prod.ext hok rfl
  have hres := walkTilesLoopUp_sound hbd hp hgctx hmin_br hmax_br hlim_le hk7_lim hk8_lim fuel _ _
    (resumeGridStateUp_valid hpd hcp0) hstart hk7_ge hk8_ge hloop
  exact ⟨toCheckpointUp_valid hres.1, hres.2.1, hres.2.2⟩

-- ============================================================================
-- PART B: LOWER BOUND 32-BIT SWAR WALK (x - x / (10080 * log x) <= psi(x))
-- ============================================================================

structure GridStateLo where
  r : ℕ
  P2 : ℕ
  Q2 : ℕ
  P3 : ℕ
  Q3 : ℕ
  P4 : ℕ
  Q4 : ℕ
  P5 : ℕ
  Q5 : ℕ
  P6 : ℕ
  Q6 : ℕ
  P7 : ℕ
  Q7 : ℕ
  P8 : ℕ
  Q8 : ℕ
  st2 : Stream24
  st3 : Stream24
  st4 : Stream24
  st5 : Stream24
  st6 : Stream24
  st7 : Stream24
  st8 : Stream24
  mob : MobState

def GridStateLo.Valid (gs : GridStateLo) : Prop :=
  gs.r ≤ nGrid - 1 ∧
  gs.P2 = ∑ i ∈ range (pos2Lo gs.r), fk 2 i ∧ gs.Q2 = ∑ i ∈ range (pos2Lo gs.r), i * fk 2 i ∧
  gs.P3 = ∑ i ∈ range (pos3Lo gs.r), fk 3 i ∧ gs.Q3 = ∑ i ∈ range (pos3Lo gs.r), i * fk 3 i ∧
  gs.P4 = ∑ i ∈ range (pos4Lo gs.r), fk 4 i ∧ gs.Q4 = ∑ i ∈ range (pos4Lo gs.r), i * fk 4 i ∧
  gs.P5 = ∑ i ∈ range (pos5Lo gs.r), fk 5 i ∧ gs.Q5 = ∑ i ∈ range (pos5Lo gs.r), i * fk 5 i ∧
  gs.P6 = ∑ i ∈ range (pos6Lo gs.r), gk 6 i ∧ gs.Q6 = ∑ i ∈ range (pos6Lo gs.r), (4 * i) * gk 6 i ∧
  gs.P7 = ∑ i ∈ range (pos7Lo gs.r), gk 7 i ∧ gs.Q7 = ∑ i ∈ range (pos7Lo gs.r), (4 * i) * gk 7 i ∧
  gs.P8 = ∑ i ∈ range (pos8Lo gs.r), gk 8 i ∧ gs.Q8 = ∑ i ∈ range (pos8Lo gs.r), (4 * i) * gk 8 i ∧
  gs.st2.Valid (fk 2) ∧ gs.st2.baseIdx ≤ pos2Lo gs.r ∧ gs.st2.blockBins = 65536 ∧
    gs.st2.baseIdx + gs.st2.blocks.length * gs.st2.blockBins = st2End ∧
  gs.st3.Valid (fk 3) ∧ gs.st3.baseIdx ≤ pos3Lo gs.r ∧ gs.st3.blockBins = 65536 ∧
    gs.st3.baseIdx + gs.st3.blocks.length * gs.st3.blockBins = st3End ∧
  gs.st4.Valid (fk 4) ∧ gs.st4.baseIdx ≤ pos4Lo gs.r ∧ gs.st4.blockBins = 65536 ∧
    gs.st4.baseIdx + gs.st4.blocks.length * gs.st4.blockBins = st4End ∧
  gs.st5.Valid (fk 5) ∧ gs.st5.baseIdx ≤ pos5Lo gs.r ∧ gs.st5.blockBins = 65536 ∧
    gs.st5.baseIdx + gs.st5.blocks.length * gs.st5.blockBins = st5End ∧
  gs.st6.Valid (gk 6) ∧ gs.st6.baseIdx ≤ pos6Lo gs.r ∧ gs.st6.blockBins = 16384 ∧
    gs.st6.baseIdx + gs.st6.blocks.length * gs.st6.blockBins = st6End ∧
  gs.st7.Valid (gk 7) ∧ gs.st7.baseIdx ≤ pos7Lo gs.r ∧ gs.st7.blockBins = 16384 ∧
    gs.st7.baseIdx + gs.st7.blocks.length * gs.st7.blockBins = st7End ∧
  gs.st8.Valid (gk 8) ∧ gs.st8.baseIdx ≤ pos8Lo gs.r ∧ gs.st8.blockBins = 16384 ∧
    gs.st8.baseIdx + gs.st8.blocks.length * gs.st8.blockBins = st8End ∧
  gs.mob.Valid roughMu

-- Lower: odd k in {1,3,5,7} use lowWeight; even k in {2,4,6,8} use highWeight.
def tileDeltaOddLo (gctx : GridCtx) (hasK7 isEven : Bool) (p3 p5 p7 raw3 raw5 raw7 : ℕ) : ℕ :=
  let spF := M847f.Spread96.spreadLoop 48 96 9 gctx.sm48_96
  let spC := M847f.Spread96.spreadLoop 24 192 8 gctx.sm24_192
  let w3 := spF raw3; let lo3 := w3 &&& gctx.mask24_96; let hi3 := (w3 >>> 24) &&& gctx.mask24_96; let dP3 := lo3 + hi3
  let w5 := spF raw5; let lo5 := w5 &&& gctx.mask24_96; let hi5 := (w5 >>> 24) &&& gctx.mask24_96; let dP5 := lo5 + hi5
  let v7 := if hasK7 then (let w := spC raw7; if isEven then w else w <<< 96) else 0
  let mulI := M847f.Spread96.mulIndex10 gctx.bm0 gctx.bm1 gctx.bm2 gctx.bm3 gctx.bm4 gctx.bm5 gctx.bm6 gctx.bm7 gctx.bm8 gctx.bm9
  let c7b := if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0
  let oddLin := 560 * dP3 + 336 * dP5 + 240 * v7
  let oddConst := ((840 * off - 3) + 280 * p3) * dP3 + 280 * hi3 +
    ((840 * off - 3) + 168 * p5) * dP5 + 168 * hi5 + c7b * v7
  let oddStep := oddConst + mulI oddLin
  let oddTot := oddStep % gctx.b96
  (oddTot * gctx.cap96 - oddStep) / gctx.b96

def tileDeltaEvenLo (gctx : GridCtx) (hasK8 isEven : Bool) (p2 p4 p6 p8 raw2 raw4 raw6 raw8 : ℕ) : ℕ :=
  let spF := M847f.Spread96.spreadLoop 48 96 9 gctx.sm48_96
  let spC := M847f.Spread96.spreadLoop 24 192 8 gctx.sm24_192
  let w2 := spF raw2; let lo2 := w2 &&& gctx.mask24_96; let hi2 := (w2 >>> 24) &&& gctx.mask24_96; let dP2 := lo2 + hi2
  let w4 := spF raw4; let lo4 := w4 &&& gctx.mask24_96; let hi4 := (w4 >>> 24) &&& gctx.mask24_96; let dP4 := lo4 + hi4
  let v6 := let w := spC raw6; if isEven then w else w <<< 96
  let v8 := if hasK8 then (let w := spC raw8; if isEven then w else w <<< 96) else 0
  let mulI := M847f.Spread96.mulIndex10 gctx.bm0 gctx.bm1 gctx.bm2 gctx.bm3 gctx.bm4 gctx.bm5 gctx.bm6 gctx.bm7 gctx.bm8 gctx.bm9
  let c6b := if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))
  let c8b := if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0
  let evenLin := 840 * dP2 + 420 * dP4 + 280 * v6 + 210 * v8
  let evenConst := (420 * (2 * off + 2 + p2)) * dP2 + 420 * hi2 +
    (210 * (4 * off + 4 + p4)) * dP4 + 210 * hi4 + c6b * v6 + c8b * v8
  let evenStep := evenConst + mulI evenLin
  let evenTot := evenStep % gctx.b96
  (evenTot * gctx.cap96 - evenStep) / gctx.b96

def tileCheckSwarLo (gctx : GridCtx) (K : ℕ) (A_tile B_tile : ℤ)
    (baseOdd baseEven deltaOdd deltaEven : ℕ) : Bool :=
  let C0 : ℤ := -A_tile + (baseOdd : ℤ) - (baseEven : ℤ)
  let C_pos := C0.toNat; let C_neg := (-C0).toNat
  let B_pos := (-B_tile).toNat; let B_neg := B_tile.toNat
  let lhs := (deltaEven + C_neg * gctx.ones96 + B_neg * gctx.idx96) % ((1 : ℕ) <<< (96 * K))
  let rhs := deltaOdd + C_pos * gctx.ones96 + B_pos * gctx.idx96
  decide (C_neg + 1024 * B_neg < 2 ^ 94) &&
    decide (C_pos + 1024 * B_pos < 2 ^ 94) &&
    (((gctx.guard96 + rhs - lhs) &&& gctx.guard96) == gctx.guard96)

def tileAdvanceStateLo (pctx : ProfileCtx) (hasK7 hasK8 isEven : Bool) (K : ℕ) (gs : GridStateLo)
    (p2 p3 p4 p5 p6 p7 p8 raw2 raw3 raw4 raw5 raw6 raw7 raw8 : ℕ)
    (st2' st3' st4' st5' st6' st7' st8' : Stream24) (mob1 : MobState) : GridStateLo :=
  let pqL := pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096
  let nF := 2 * K
  let maskF := (1 : ℕ) <<< (24 * nF)
  let nC := if isEven then (K + 1) / 2 else K / 2
  let maskC := (1 : ℕ) <<< (24 * nC)
  let (dp2, dq2) := pqL (raw2 % maskF)
  let (dp3, dq3) := pqL (raw3 % maskF)
  let (dp4, dq4) := pqL (raw4 % maskF)
  let (dp5, dq5) := pqL (raw5 % maskF)
  let (dp6, dq6) := pqL (raw6 % maskC)
  let (dp7, dq7) := if hasK7 then pqL (raw7 % maskC) else (0, 0)
  let (dp8, dq8) := if hasK8 then pqL (raw8 % maskC) else (0, 0)
  ⟨gs.r + K,
    gs.P2 + dp2, gs.Q2 + dq2 + p2 * dp2,
    gs.P3 + dp3, gs.Q3 + dq3 + p3 * dp3,
    gs.P4 + dp4, gs.Q4 + dq4 + p4 * dp4,
    gs.P5 + dp5, gs.Q5 + dq5 + p5 * dp5,
    gs.P6 + dp6, gs.Q6 + 4 * (dq6 + p6 * dp6),
    gs.P7 + dp7, gs.Q7 + 4 * (dq7 + p7 * dp7),
    gs.P8 + dp8, gs.Q8 + 4 * (dq8 + p8 * dp8),
    st2', st3', st4', st5', st6', st7', st8', mob1⟩

def checkTileLo (pctx : ProfileCtx) (gctx : GridCtx) (hasK7 hasK8 : Bool)
    (limit : ℕ) (gs : GridStateLo) : Bool × GridStateLo :=
  let j0 := jMin + 2 * gs.r
  let maxK := min 1024 (limit - gs.r)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo := x0.1 / B
  let (okMob, mob1) := advanceMob roughMu M847f.RoundedLog.logNatBounds56
    gctx.logBLo56 gctx.logBHi56 dLo gs.mob
  if !okMob then (false, gs)
  else if !decide (mob1.H_lo ≤ 2 * Q56) then (false, gs)
  else
  let dNext := nextNonZeroMuLoop roughMu 1000 (dLo + 1)
  if !tileChkW j0 dNext 1 then (false, gs)
  else
  let K := M847f.Stage3.findTileWidth (tileChkW j0 dNext) maxK
  let ab := tileAffineBoundsLo j0 K x0.1 x0.2
    mob1.H_lo mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56
  let p2 := pos2Lo gs.r; let p3 := pos3Lo gs.r; let p4 := pos4Lo gs.r; let p5 := pos5Lo gs.r
  let p6 := pos6Lo gs.r; let p7 := pos7Lo gs.r; let p8 := pos8Lo gs.r
  let (st2', raw2) := gs.st2.slice p2 2048
  let (st3', raw3) := gs.st3.slice p3 2048
  let (st4', raw4) := gs.st4.slice p4 2048
  let (st5', raw5) := gs.st5.slice p5 2048
  let (st6', raw6) := gs.st6.slice p6 512
  let (st7', raw7) := if hasK7 then gs.st7.slice p7 512 else (gs.st7, 0)
  let (st8', raw8) := if hasK8 then gs.st8.slice p8 512 else (gs.st8, 0)
  let isEven := j0 % 4 == 0
  let deltaOdd := tileDeltaOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7
  let deltaEven := tileDeltaEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8
  let baseOdd := (840 * off - 3) * gctx.P1 + 840 * gctx.Q1 +
    (840 * off - 3) * gs.P3 + 280 * gs.Q3 +
    (840 * off - 3) * gs.P5 + 168 * gs.Q5 +
    (840 * off - 3) * gs.P7 + 120 * gs.Q7
  let baseEven := 420 * ((2 * off + 2) * gs.P2 + gs.Q2) +
    210 * ((4 * off + 4) * gs.P4 + gs.Q4) +
    140 * ((6 * off + 24) * gs.P6 + gs.Q6) +
    105 * ((8 * off + 32) * gs.P8 + gs.Q8)
  if !tileCheckSwarLo gctx K ab.1 ab.2 baseOdd baseEven deltaOdd deltaEven then (false, gs)
  else
  (true, tileAdvanceStateLo pctx hasK7 hasK8 isEven K gs p2 p3 p4 p5 p6 p7 p8
    raw2 raw3 raw4 raw5 raw6 raw7 raw8 st2' st3' st4' st5' st6' st7' st8' mob1)

def walkTilesLoopLo (pctx : ProfileCtx) (gctx : GridCtx) (hasK7 hasK8 : Bool)
    (limit : ℕ) : ℕ → GridStateLo → Bool × GridStateLo
  | 0, gs => (decide (limit ≤ gs.r), gs)
  | fuel + 1, gs =>
      if limit ≤ gs.r then (true, gs)
      else
        let (ok, gs1) := checkTileLo pctx gctx hasK7 hasK8 limit gs
        if ok then walkTilesLoopLo pctx gctx hasK7 hasK8 limit fuel gs1 else (false, gs)

def psiGridIneqLo (r : ℕ) : Prop :=
  (M847f.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) -
    (M847f.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) /
      ((10080 : ℝ) * Real.log (M847f.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ)) ≤
  Chebyshev.psi (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ)

private theorem short_840M_lower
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

set_option maxHeartbeats 800000 in
private theorem psi_grid_ineq_lo_from_swar
    {j0 K u X0_lo X0_hi : ℕ} {mob : MobState} {A_tile B_tile : ℤ} {oddS evenS : ℕ}
    (hj0_lo : jMin ≤ j0) (hju_hi : j0 + 2 * u ≤ jMax - 2)
    (hK1 : 1 ≤ K) (hKmax : K ≤ 1024) (hu : u < K)
    (hH_ub : mob.H_lo ≤ 2 * Q56)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)))
    (hX_hi : Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hmob : mob.Valid roughMu)
    (hD_le : mob.D ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B)
    (hD_zero : ∀ d, mob.D < d → d ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B → roughMu d = 0)
    (hnode_le_max : M847f.MonotonicityBridge.node (j0 + 2 * u) < (Dmax + 1) * B)
    (hnode_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u))
    (hAB : (A_tile, B_tile) = tileAffineBoundsLo j0 K X0_lo X0_hi
      mob.H_lo mob.M_int mob.L_hi mob.A_int mob.AL_lo (M847f.Wheel17.wheelCount wheel (B : ℝ))
      (34 * M847f.RoundedLog.log2Lo56))
    (hshort : (oddS : ℝ) - (evenS : ℝ) ≤
        (840 * M : ℝ) * (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          ∑ n ∈ range (M847f.MonotonicityBridge.node (j0 + 2 * u) + 1),
            Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n))
    (hswar : (A_tile : ℝ) + (B_tile : ℝ) * (u : ℝ) ≤ (oddS : ℝ) - (evenS : ℝ)) :
    (M847f.MonotonicityBridge.node (j0 + 2 * u + 2) : ℝ) -
      (M847f.MonotonicityBridge.node (j0 + 2 * u + 2) : ℝ) /
        ((10080 : ℝ) * Real.log (M847f.MonotonicityBridge.node (j0 + 2 * u + 2) : ℝ)) ≤
    Chebyshev.psi (M847f.MonotonicityBridge.node (j0 + 2 * u) : ℝ) := by
  let x := M847f.MonotonicityBridge.node (j0 + 2 * u)
  let xNext := M847f.MonotonicityBridge.node (j0 + 2 * u + 2)
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide) hnode_ge_B
  have hnext_ge : x ≤ xNext := M847f.MonotonicityBridge.node_mono (by omega)
  have hnext_gt1 : 1 < xNext := lt_of_lt_of_le (by decide) (le_trans hnode_ge_B hnext_ge)
  have hx_div : x / B ≤ Dmax := by
    have hlt : x / B < Dmax + 1 := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr hnode_le_max
    omega
  have hx_lt_53 : x < 53 ^ 9 := lt_trans hnode_le_max (by decide)
  have hx_lt_B2 : x < (B + 1) * (B + 1) := lt_trans hnode_le_max (by decide)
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
  have hmc := mobius_const_of_zero hD_le hD_zero
  have hcur_ge : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) - 1 ≤ (x : ℝ) := by
    have h1 : Real.exp ((((j0 + 2 * u : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) - 1 < (x : ℝ) := Nat.sub_one_lt_floor _
    rw [add_div] at h1; exact h1.le
  have hcur_le : (x : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * u : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rwa [add_div] at h1
  have hnext_le : (xNext : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ)) := by
    have h1 : (xNext : ℝ) ≤ Real.exp ((((j0 + 2 * u + 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    have heq : (((j0 + 2 * u + 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
        ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ) := by push_cast; ring
    rwa [heq] at h1
  have hlog_cur_ge := (M847f.MonotonicityBridge.node_log_bounds (j := j0 + 2 * u) (by dsimp [jMin] at *; omega)).1
  have hlogB_div : ((34 * M847f.RoundedLog.log2Lo56 : ℕ) : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := by
    rw [div_le_iff₀ (by norm_num [Q56])]; linarith [logB_bounds56.1]
  have hH_ubR : (mob.H_lo : ℝ) / (Q56 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by norm_num [Q56])]
    have : (mob.H_lo : ℝ) ≤ ((2 * Q56 : ℕ) : ℝ) := by exact_mod_cast hH_ub
    push_cast at this; linarith
  obtain ⟨-, hHlo, _, hM_v, _, hLhi, hA_v, hAL_v⟩ := hmob
  have haff := tileAffineBoundsLo_spec
    (j0 := j0) (K := K) (X0_lo := X0_lo) (X0_hi := X0_hi)
    (H_lo := mob.H_lo) (M_int := mob.M_int) (L_hi := mob.L_hi) (A_int := mob.A_int) (AL_lo := mob.AL_lo)
    (wcB := M847f.Wheel17.wheelCount wheel (B : ℝ)) (logBLo56 := 34 * M847f.RoundedLog.log2Lo56)
    (H_r := H_real roughMu mob.D) (M_r := M_real roughMu mob.D) (L_r := L_real roughMu mob.D)
    (A_r := A_real roughMu mob.D) (AL_r := AL_real roughMu mob.D)
    (by dsimp [M, jMin] at *; omega) (by dsimp [jMax] at *; omega) hK1 hKmax hX_lo hX_hi
    hHlo hH_ubR hM_v hLhi hA_v hAL_v hlogB_div
    u hu hcur_ge hcur_le hx_pos hlog_cur_ge hnext_gt1 hnext_le
  dsimp only at haff; rw [← hAB] at haff
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hcomb : (840 * M : ℝ) * ((xNext : ℝ) - (xNext : ℝ) / ((10080 : ℝ) * Real.log (xNext : ℝ))) ≤
      (840 * M : ℝ) * Chebyshev.psi (x : ℝ) := by
    rw [hmc.1, hmc.2.1, hmc.2.2.1, hmc.2.2.2.1, hmc.2.2.2.2] at hlarge
    have hlarge' : alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu mob.D
        + alpha47 * (B : ℝ) * M_real roughMu mob.D
        - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu mob.D
        - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu mob.D - AL_real roughMu mob.D) ≤
        ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n := by
      have hwc : M847f.LargeGrouped.wheelCount wheel (B : ℝ) = M847f.Wheel17.wheelCount wheel (B : ℝ) := rfl
      rw [hwc] at hlarge
      have hsum_d : (∑ n ∈ range (x + 1), M847f.LargeGrouped.D (M847f.LargeGrouped.rough wheel (ArithmeticFunction.moebius : M847f.LargeGrouped.AF) *
          M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough wheel (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B) n) =
        ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n :=
        Finset.sum_congr rfl (fun n _ => lg_D_large_eq wheel B n)
      rwa [hsum_d] at hlarge
    have hpsi_ge :
        (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
        (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu mob.D
          + alpha47 * (B : ℝ) * M_real roughMu mob.D
          - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu mob.D
          - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu mob.D - AL_real roughMu mob.D)) ≤
        Chebyshev.psi (x : ℝ) := by
      linarith [hpsi_split, hsmooth_nn, hrough_eq, hlarge']
    have hmul := mul_le_mul_of_nonneg_left hpsi_ge hMpos.le
    linarith [hmul, hshort, hswar, haff]
  exact le_of_mul_le_mul_left hcomb hMpos

private def oddStepFnLo (hasK7 isEven : Bool) (p3 p5 p7 v : ℕ) : ℕ :=
  let f3d := fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)
  let f5d := fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)
  let fv7 := if hasK7 then fvCoarse isEven (gk 7) p7 v else 0
  let c7b := if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0
  ((840 * off - 3) + 280 * p3) * f3d + 280 * fk 3 (p3 + 2 * v + 1) +
    ((840 * off - 3) + 168 * p5) * f5d + 168 * fk 5 (p5 + 2 * v + 1) +
    c7b * fv7 + v * (560 * f3d + 336 * f5d + 240 * fv7)

private def evenStepFnLo (hasK8 isEven : Bool) (p2 p4 p6 p8 v : ℕ) : ℕ :=
  let f2d := fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)
  let f4d := fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)
  let fv6 := fvCoarse isEven (gk 6) p6 v
  let fv8 := if hasK8 then fvCoarse isEven (gk 8) p8 v else 0
  let c6b := if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))
  let c8b := if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0
  (420 * (2 * off + 2 + p2)) * f2d + 420 * fk 2 (p2 + 2 * v + 1) +
    (210 * (4 * off + 4 + p4)) * f4d + 210 * fk 4 (p4 + 2 * v + 1) +
    c6b * fv6 + c8b * fv8 + v * (840 * f2d + 420 * f4d + 280 * fv6 + 210 * fv8)

private theorem tileDeltaOddLo_spec {bd : BaseData} {gctx : GridCtx}
    (hgctx : gctx.Valid bd) {hasK7 isEven : Bool} {p3 p5 p7 raw3 raw5 raw7 : ℕ}
    (hp3_le : p3 < 2 ^ 29) (hp5_le : p5 < 2 ^ 29) (hp7_le : p7 < 2 ^ 26)
    (h3lt : ∀ i < 2048, fk 3 (p3 + i) < 2 ^ 24)
    (h3lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw3) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)))
    (h3hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw3) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1)))
    (h5lt : ∀ i < 2048, fk 5 (p5 + i) < 2 ^ 24)
    (h5lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw5) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)))
    (h5hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw5) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1)))
    (h7lt : hasK7 = true → ∀ i < 512, gk 7 (p7 + i) < 2 ^ 24)
    (h7w : hasK7 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 7) p7)) :
    tileDeltaOddLo gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven p3 p5 p7 v) ∧
    ∀ u < 1024, (∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven p3 p5 p7 v) < 2 ^ 94 := by
  obtain ⟨hgb96, hgcap96, -, -, -, hm24, hsmF, hsmC,
    hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9, -, -, -, -, -⟩ := hgctx
  have hfv7_lt : ∀ v < 1024, (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 24 := fun v hv => by
    cases hasK7 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      simp only [↓reduceIte]; dsimp only [fvCoarse]
      split_ifs <;> first | exact h7lt rfl (v / 2) (by omega) | decide
  have hf3d_lt : ∀ v < 1024, fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h3lt (2 * v) (by omega); have b := h3lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hf5d_lt : ∀ v < 1024, fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h5lt (2 * v) (by omega); have b := h5lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hoddLin_lt : ∀ v < 1024,
      560 * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) +
      336 * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) +
      240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 40 := fun v hv => by
    have a := hf3d_lt v hv; have b := hf5d_lt v hv; have c := hfv7_lt v hv; omega
  have hoddStep_lt : ∀ v < 1024, oddStepFnLo hasK7 isEven p3 p5 p7 v < 2 ^ 72 := fun v hv => by
    have a3 := hf3d_lt v hv; have b3 := h3lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b3
    have a5 := hf5d_lt v hv; have b5 := h5lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b5
    have a7 := hfv7_lt v hv; have hl := hoddLin_lt v hv
    have hoff_le : off < 2 ^ 26 := by decide
    have hc3 : (840 * off - 3) + 280 * p3 < 2 ^ 39 := by omega
    have hc5 : (840 * off - 3) + 168 * p5 < 2 ^ 39 := by omega
    have hc7 : (if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0) < 2 ^ 39 := by
      split_ifs <;> omega
    have h1 : ((840 * off - 3) + 280 * p3) * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc3 a3) (by decide)
    have h2 : ((840 * off - 3) + 168 * p5) * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc5 a5) (by decide)
    have h3 : (if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0) *
        (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc7 a7) (by decide)
    have h4 : v * (560 * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) +
        336 * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) + 240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0)) < 2 ^ 50 :=
      lt_of_lt_of_le (nat_mul_lt hv hl) (by decide)
    dsimp only [oddStepFnLo]; omega
  have hv7_eq : (if hasK7 = true then (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
      if isEven = true then w else w <<< 96) else 0) =
      word (2 ^ 96) 1024 (fun v => if hasK7 = true then fvCoarse isEven (gk 7) p7 v else 0) := by
    cases hasK7 with
    | false => simp [word]
    | true => simp only [↓reduceIte]; exact h7w rfl
  unfold tileDeltaOddLo; dsimp only
  rw [hsmF, hsmC, hm24, hgb96, hgcap96,
      hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
      h3lo, h3hi, h5lo, h5hi]
  dsimp only at hv7_eq; rw [hv7_eq]
  have hstep : (((840 * off - 3) + 280 * p3) *
        (word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1))) +
      280 * word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1)) +
      ((840 * off - 3) + 168 * p5) *
        (word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1))) +
      168 * word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1)) +
      (if hasK7 then (if isEven then (840 * off - 3) + 120 * (4 * p7) else (840 * off - 3) + 120 * (4 * p7 - 2)) else 0) *
        word (2 ^ 96) 1024 (fun v => if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) +
      M847f.Spread96.mulIndex10 (M847f.Spread96.bitMask10 0) (M847f.Spread96.bitMask10 1) (M847f.Spread96.bitMask10 2)
        (M847f.Spread96.bitMask10 3) (M847f.Spread96.bitMask10 4) (M847f.Spread96.bitMask10 5) (M847f.Spread96.bitMask10 6)
        (M847f.Spread96.bitMask10 7) (M847f.Spread96.bitMask10 8) (M847f.Spread96.bitMask10 9)
        (560 * (word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1))) +
         336 * (word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1))) +
         240 * word (2 ^ 96) 1024 (fun v => if hasK7 then fvCoarse isEven (gk 7) p7 v else 0))) =
      word (2 ^ 96) 1024 (oddStepFnLo hasK7 isEven p3 p5 p7) := by
    simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
    rw [M847f.Spread96.mulIndex10_spec _ hoddLin_lt, M847f.Stage1.word_add]; rfl
  rw [hstep]
  exact prefixes96_of_lt94 (oddStepFnLo hasK7 isEven p3 p5 p7) hoddStep_lt

private theorem tileDeltaEvenLo_spec {bd : BaseData} {gctx : GridCtx}
    (hgctx : gctx.Valid bd) {hasK8 isEven : Bool} {p2 p4 p6 p8 raw2 raw4 raw6 raw8 : ℕ}
    (hp2_le : p2 < 2 ^ 29) (hp4_le : p4 < 2 ^ 29) (hp6_le : p6 < 2 ^ 26) (hp8_le : p8 < 2 ^ 25)
    (h2lt : ∀ i < 2048, fk 2 (p2 + i) < 2 ^ 24)
    (h2lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw2) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)))
    (h2hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw2) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1)))
    (h4lt : ∀ i < 2048, fk 4 (p4 + i) < 2 ^ 24)
    (h4lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw4) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)))
    (h4hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw4) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1)))
    (h6lt : ∀ i < 512, gk 6 (p6 + i) < 2 ^ 24)
    (h6w : (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw6;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6))
    (h8lt : hasK8 = true → ∀ i < 512, gk 8 (p8 + i) < 2 ^ 24)
    (h8w : hasK8 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 8) p8)) :
    tileDeltaEvenLo gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven p2 p4 p6 p8 v) ∧
    ∀ u < 1024, (∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven p2 p4 p6 p8 v) < 2 ^ 94 := by
  obtain ⟨hgb96, hgcap96, -, -, -, hm24, hsmF, hsmC,
    hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9, -, -, -, -, -⟩ := hgctx
  have hfv6_lt : ∀ v < 1024, fvCoarse isEven (gk 6) p6 v < 2 ^ 24 := fun v hv => by
    dsimp only [fvCoarse]; split_ifs; exact h6lt (v / 2) (by omega); decide; exact h6lt (v / 2) (by omega); decide
  have hfv8_lt : ∀ v < 1024, (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 24 := fun v hv => by
    cases hasK8 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      simp only [↓reduceIte]; dsimp only [fvCoarse]
      split_ifs <;> first | exact h8lt rfl (v / 2) (by omega) | decide
  have hf2d_lt : ∀ v < 1024, fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h2lt (2 * v) (by omega); have b := h2lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hf4d_lt : ∀ v < 1024, fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h4lt (2 * v) (by omega); have b := h4lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hevenLin_lt : ∀ v < 1024,
      840 * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) +
      420 * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) +
      280 * fvCoarse isEven (gk 6) p6 v +
      210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 40 := fun v hv => by
    have a := hf2d_lt v hv; have b := hf4d_lt v hv; have c := hfv6_lt v hv; have d := hfv8_lt v hv; omega
  have hevenStep_lt : ∀ v < 1024, evenStepFnLo hasK8 isEven p2 p4 p6 p8 v < 2 ^ 72 := fun v hv => by
    have a2 := hf2d_lt v hv; have b2 := h2lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b2
    have a4 := hf4d_lt v hv; have b4 := h4lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b4
    have a6 := hfv6_lt v hv; have a8 := hfv8_lt v hv; have hl := hevenLin_lt v hv
    have hoff_le : off < 2 ^ 26 := by decide
    have hc2 : 420 * (2 * off + 2 + p2) < 2 ^ 39 := by omega
    have hc4 : 210 * (4 * off + 4 + p4) < 2 ^ 39 := by omega
    have hc6 : (if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))) < 2 ^ 39 := by
      split_ifs <;> omega
    have hc8 : (if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0) < 2 ^ 39 := by
      split_ifs <;> omega
    have h1 : (420 * (2 * off + 2 + p2)) * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc2 a2) (by decide)
    have h2 : (210 * (4 * off + 4 + p4)) * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc4 a4) (by decide)
    have h3 : (if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))) *
        fvCoarse isEven (gk 6) p6 v < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc6 a6) (by decide)
    have h4 : (if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0) *
        (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc8 a8) (by decide)
    have h5 : v * (840 * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) +
        420 * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) +
        280 * fvCoarse isEven (gk 6) p6 v +
        210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0)) < 2 ^ 50 :=
      lt_of_lt_of_le (nat_mul_lt hv hl) (by decide)
    dsimp only [evenStepFnLo]; omega
  have hv8_eq : (if hasK8 = true then (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
      if isEven = true then w else w <<< 96) else 0) =
      word (2 ^ 96) 1024 (fun v => if hasK8 = true then fvCoarse isEven (gk 8) p8 v else 0) := by
    cases hasK8 with
    | false => simp [word]
    | true => simp only [↓reduceIte]; exact h8w rfl
  unfold tileDeltaEvenLo; dsimp only
  rw [hsmF, hsmC, hm24, hgb96, hgcap96,
      hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
      h2lo, h2hi, h4lo, h4hi]
  dsimp only at h6w hv8_eq; rw [h6w, hv8_eq]
  have hstep : ((420 * (2 * off + 2 + p2)) *
        (word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1))) +
      420 * word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1)) +
      (210 * (4 * off + 4 + p4)) *
        (word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1))) +
      210 * word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1)) +
      (if isEven then 140 * (6 * off + 24 + 4 * p6) else 140 * (6 * off + 24 + (4 * p6 - 2))) *
        word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6) +
      (if hasK8 then (if isEven then 105 * (8 * off + 32 + 4 * p8) else 105 * (8 * off + 32 + (4 * p8 - 2))) else 0) *
        word (2 ^ 96) 1024 (fun v => if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) +
      M847f.Spread96.mulIndex10 (M847f.Spread96.bitMask10 0) (M847f.Spread96.bitMask10 1) (M847f.Spread96.bitMask10 2)
        (M847f.Spread96.bitMask10 3) (M847f.Spread96.bitMask10 4) (M847f.Spread96.bitMask10 5) (M847f.Spread96.bitMask10 6)
        (M847f.Spread96.bitMask10 7) (M847f.Spread96.bitMask10 8) (M847f.Spread96.bitMask10 9)
        (840 * (word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1))) +
         420 * (word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1))) +
         280 * word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6) +
         210 * word (2 ^ 96) 1024 (fun v => if hasK8 then fvCoarse isEven (gk 8) p8 v else 0))) =
      word (2 ^ 96) 1024 (evenStepFnLo hasK8 isEven p2 p4 p6 p8) := by
    simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
    rw [M847f.Spread96.mulIndex10_spec _ hevenLin_lt, M847f.Stage1.word_add]; rfl
  rw [hstep]
  exact prefixes96_of_lt94 (evenStepFnLo hasK8 isEven p2 p4 p6 p8) hevenStep_lt

private theorem tileCheckSwarLo_spec {bd : BaseData} {gctx : GridCtx} (hgctx : gctx.Valid bd)
    {K baseOdd baseEven deltaOdd deltaEven : ℕ} {A_tile B_tile : ℤ} {dOdd dEven : ℕ → ℕ}
    (hK1024 : K ≤ 1024)
    (hdOdd : deltaOdd = word (2 ^ 96) 1024 dOdd) (hOddLt : ∀ u < 1024, dOdd u < 2 ^ 94)
    (hdEven : deltaEven = word (2 ^ 96) 1024 dEven) (hEvenLt : ∀ u < 1024, dEven u < 2 ^ 94)
    (hok : tileCheckSwarLo gctx K A_tile B_tile baseOdd baseEven deltaOdd deltaEven = true) :
    ∀ u < K, (A_tile : ℝ) + (B_tile : ℝ) * (u : ℝ) ≤
      ((baseOdd + dOdd u : ℕ) : ℝ) - ((baseEven + dEven u : ℕ) : ℝ) := by
  obtain ⟨-, -, hgones96, hgguard96, hgidx96, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hgctx
  unfold tileCheckSwarLo at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨hCneg, hCpos⟩, hswar⟩ := hok
  rw [hdOdd, hdEven, hgones96, hgguard96, hgidx96] at hswar
  have h := M847f.Stage3.swar_tile_ineq
    (fun f0 g0 hf0 hg0 hc => M847f.PackedRank.all_le 95 1024 (2 ^ 96) rfl f0 g0 hf0 hg0 hc)
    (baseOdd := baseEven) (baseEven := baseOdd) (A_tile := -A_tile) (B_tile := -B_tile)
    (deltaOdd := dEven) (deltaEven := dOdd)
    hK1024 hEvenLt hOddLt (by simpa [neg_neg] using hCneg) (by simpa [neg_neg] using hCpos)
    (by simpa [neg_neg] using hswar)
  intro u hu
  have hu' := h u hu; push_cast at hu' ⊢; linarith

private theorem pos6Lo_adv_eq (r K : ℕ) :
    pos6Lo (r + K) = pos6Lo r + (if ((jMin + 2 * r) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  have hpar : (jMin + 2 * r) % 4 = 0 ∨ (jMin + 2 * r) % 4 = 2 := by dsimp [jMin]; omega
  rcases hpar with h0 | h2
  · have hb : ((jMin + 2 * r) % 4 == 0) = true := by simp [h0]
    rw [ite_eq_left hb]; dsimp [pos6Lo, jMin, off, r0, R] at h0 ⊢; omega
  · have hb : ¬ ((jMin + 2 * r) % 4 == 0) = true := by simp [h2]
    rw [ite_eq_right hb]; dsimp [pos6Lo, jMin, off, r0, R] at h2 ⊢; omega

private theorem pos7Lo_eq_zero {r : ℕ} (hr : r ≤ rK7Lo) : pos7Lo r = 0 := by
  unfold pos7Lo; rw [ite_eq_right (by dsimp [rK7Lo, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos7Lo_eq_pos {r : ℕ} (hr : rK7Lo + 1 ≤ r) :
    pos7Lo r = ((jMin + 2 * r - 2) - 7 * off - 28) / 4 + 1 := by
  unfold pos7Lo; rw [ite_eq_left (by dsimp [rK7Lo, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos7Lo_adv_eq (r K : ℕ) (hge : rK7Lo ≤ r) :
    pos7Lo (r + K) = pos7Lo r + (if ((jMin + 2 * r) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  by_cases hr0 : r = rK7Lo
  · subst hr0
    have hb : ((jMin + 2 * rK7Lo) % 4 == 0) = true := by decide
    rw [ite_eq_left hb, pos7Lo_eq_zero le_rfl]
    by_cases hK : K = 0
    · subst hK; simp [pos7Lo_eq_zero le_rfl]
    · rw [pos7Lo_eq_pos (by omega)]; dsimp [rK7Lo, jMin, off, r0, R]; omega
  · rw [pos7Lo_eq_pos (by omega), pos7Lo_eq_pos (by omega)]
    have hpar : (jMin + 2 * r) % 4 = 0 ∨ (jMin + 2 * r) % 4 = 2 := by dsimp [jMin]; omega
    rcases hpar with h0 | h2
    · have hb : ((jMin + 2 * r) % 4 == 0) = true := by simp [h0]
      rw [ite_eq_left hb]; dsimp [rK7Lo, jMin, off, r0, R] at hge h0 hr0 ⊢; omega
    · have hb : ¬ ((jMin + 2 * r) % 4 == 0) = true := by simp [h2]
      rw [ite_eq_right hb]; dsimp [rK7Lo, jMin, off, r0, R] at hge h2 hr0 ⊢; omega

private theorem pos8Lo_eq_zero {r : ℕ} (hr : r ≤ rK8Lo) : pos8Lo r = 0 := by
  unfold pos8Lo; rw [ite_eq_right (by dsimp [rK8Lo, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos8Lo_eq_pos {r : ℕ} (hr : rK8Lo + 1 ≤ r) :
    pos8Lo r = ((jMin + 2 * r - 2) - 8 * off) / 4 + 1 := by
  unfold pos8Lo; rw [ite_eq_left (by dsimp [rK8Lo, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos8Lo_adv_eq (r K : ℕ) (hge : rK8Lo ≤ r) :
    pos8Lo (r + K) = pos8Lo r + (if ((jMin + 2 * r) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  by_cases hr0 : r = rK8Lo
  · subst hr0
    have hb : ((jMin + 2 * rK8Lo) % 4 == 0) = true := by decide
    rw [ite_eq_left hb, pos8Lo_eq_zero le_rfl]
    by_cases hK : K = 0
    · subst hK; simp [pos8Lo_eq_zero le_rfl]
    · rw [pos8Lo_eq_pos (by omega)]; dsimp [rK8Lo, jMin, off, r0, R]; omega
  · rw [pos8Lo_eq_pos (by omega), pos8Lo_eq_pos (by omega)]
    have hpar : (jMin + 2 * r) % 4 = 0 ∨ (jMin + 2 * r) % 4 = 2 := by dsimp [jMin]; omega
    rcases hpar with h0 | h2
    · have hb : ((jMin + 2 * r) % 4 == 0) = true := by simp [h0]
      rw [ite_eq_left hb]; dsimp [rK8Lo, jMin, off, r0, R] at hge h0 hr0 ⊢; omega
    · have hb : ¬ ((jMin + 2 * r) % 4 == 0) = true := by simp [h2]
      rw [ite_eq_right hb]; dsimp [rK8Lo, jMin, off, r0, R] at hge h2 hr0 ⊢; omega

private theorem tileAdvanceStateLo_valid {pctx : ProfileCtx} (hp : pctx.Valid)
    {hasK7 hasK8 : Bool} {limit K : ℕ} {gs : GridStateLo}
    {raw2 raw3 raw4 raw5 raw6 raw7 raw8 : ℕ}
    {st2' st3' st4' st5' st6' st7' st8' : Stream24} {mob1 : MobState}
    (hlim : limit ≤ nGrid - 1) (hgs : gs.Valid) (hK : K ≤ 1024) (hKr : gs.r + K ≤ limit)
    (hk7_cond : (hasK7 = false → limit ≤ rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ gs.r))
    (hk8_cond : (hasK8 = false → limit ≤ rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ gs.r))
    (h2v : st2'.Valid (fk 2)) (h2b : st2'.baseIdx ≤ pos2Lo gs.r) (h2bb : st2'.blockBins = 65536)
    (h2tot : st2'.baseIdx + st2'.blocks.length * st2'.blockBins = st2End)
    (h2raw : raw2 = word (2 ^ 24) 2048 (fun i => fk 2 (pos2Lo gs.r + i)))
    (h2lt : ∀ i < 2048, fk 2 (pos2Lo gs.r + i) < 2 ^ 24)
    (h3v : st3'.Valid (fk 3)) (h3b : st3'.baseIdx ≤ pos3Lo gs.r) (h3bb : st3'.blockBins = 65536)
    (h3tot : st3'.baseIdx + st3'.blocks.length * st3'.blockBins = st3End)
    (h3raw : raw3 = word (2 ^ 24) 2048 (fun i => fk 3 (pos3Lo gs.r + i)))
    (h3lt : ∀ i < 2048, fk 3 (pos3Lo gs.r + i) < 2 ^ 24)
    (h4v : st4'.Valid (fk 4)) (h4b : st4'.baseIdx ≤ pos4Lo gs.r) (h4bb : st4'.blockBins = 65536)
    (h4tot : st4'.baseIdx + st4'.blocks.length * st4'.blockBins = st4End)
    (h4raw : raw4 = word (2 ^ 24) 2048 (fun i => fk 4 (pos4Lo gs.r + i)))
    (h4lt : ∀ i < 2048, fk 4 (pos4Lo gs.r + i) < 2 ^ 24)
    (h5v : st5'.Valid (fk 5)) (h5b : st5'.baseIdx ≤ pos5Lo gs.r) (h5bb : st5'.blockBins = 65536)
    (h5tot : st5'.baseIdx + st5'.blocks.length * st5'.blockBins = st5End)
    (h5raw : raw5 = word (2 ^ 24) 2048 (fun i => fk 5 (pos5Lo gs.r + i)))
    (h5lt : ∀ i < 2048, fk 5 (pos5Lo gs.r + i) < 2 ^ 24)
    (h6v : st6'.Valid (gk 6)) (h6b : st6'.baseIdx ≤ pos6Lo gs.r) (h6bb : st6'.blockBins = 16384)
    (h6tot : st6'.baseIdx + st6'.blocks.length * st6'.blockBins = st6End)
    (h6raw : raw6 = word (2 ^ 24) 512 (fun i => gk 6 (pos6Lo gs.r + i)))
    (h6lt : ∀ i < 512, gk 6 (pos6Lo gs.r + i) < 2 ^ 24)
    (h7v : st7'.Valid (gk 7)) (h7b : st7'.baseIdx ≤ pos7Lo gs.r) (h7bb : st7'.blockBins = 16384)
    (h7tot : st7'.baseIdx + st7'.blocks.length * st7'.blockBins = st7End)
    (h7raw : hasK7 = true → raw7 = word (2 ^ 24) 512 (fun i => gk 7 (pos7Lo gs.r + i)))
    (h7lt : hasK7 = true → ∀ i < 512, gk 7 (pos7Lo gs.r + i) < 2 ^ 24)
    (h8v : st8'.Valid (gk 8)) (h8b : st8'.baseIdx ≤ pos8Lo gs.r) (h8bb : st8'.blockBins = 16384)
    (h8tot : st8'.baseIdx + st8'.blocks.length * st8'.blockBins = st8End)
    (h8raw : hasK8 = true → raw8 = word (2 ^ 24) 512 (fun i => gk 8 (pos8Lo gs.r + i)))
    (h8lt : hasK8 = true → ∀ i < 512, gk 8 (pos8Lo gs.r + i) < 2 ^ 24)
    (hmob1 : mob1.Valid roughMu) :
    (tileAdvanceStateLo pctx hasK7 hasK8 ((jMin + 2 * gs.r) % 4 == 0) K gs
      (pos2Lo gs.r) (pos3Lo gs.r) (pos4Lo gs.r) (pos5Lo gs.r)
      (pos6Lo gs.r) (pos7Lo gs.r) (pos8Lo gs.r)
      raw2 raw3 raw4 raw5 raw6 raw7 raw8 st2' st3' st4' st5' st6' st7' st8' mob1).Valid := by
  obtain ⟨_, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8, -⟩ := hgs
  let isEven : Bool := (jMin + 2 * gs.r) % 4 == 0
  let nC := if isEven then (K + 1) / 2 else K / 2
  have hnC_le : nC ≤ 512 := by dsimp [nC]; split_ifs <;> omega
  have hu2 := pqLeaf24_update_fine hp hK h2raw h2lt
  have hu3 := pqLeaf24_update_fine hp hK h3raw h3lt
  have hu4 := pqLeaf24_update_fine hp hK h4raw h4lt
  have hu5 := pqLeaf24_update_fine hp hK h5raw h5lt
  have hu6 := pqLeaf24_update_coarse hp hnC_le h6raw h6lt
  have hp2_adv : pos2Lo gs.r + 2 * K = pos2Lo (gs.r + K) := by dsimp [pos2Lo, jMin, off, r0, R]; omega
  have hp3_adv : pos3Lo gs.r + 2 * K = pos3Lo (gs.r + K) := by dsimp [pos3Lo, jMin, off, r0, R]; omega
  have hp4_adv : pos4Lo gs.r + 2 * K = pos4Lo (gs.r + K) := by dsimp [pos4Lo, jMin, off, r0, R]; omega
  have hp5_adv : pos5Lo gs.r + 2 * K = pos5Lo (gs.r + K) := by dsimp [pos5Lo, jMin, off, r0, R]; omega
  have hp6_adv : pos6Lo gs.r + nC = pos6Lo (gs.r + K) := (pos6Lo_adv_eq gs.r K).symm
  have hP7Q7_adv :
      (let (dp7, dq7) := if hasK7 then pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw7 % ((1 : ℕ) <<< (24 * nC))) else (0, 0)
       gs.P7 + dp7 = ∑ i ∈ range (pos7Lo (gs.r + K)), gk 7 i ∧
       gs.Q7 + 4 * (dq7 + pos7Lo gs.r * dp7) = ∑ i ∈ range (pos7Lo (gs.r + K)), (4 * i) * gk 7 i) ∧
      pos7Lo gs.r ≤ pos7Lo (gs.r + K) := by
    cases hasK7 with
    | false =>
      have hle := hk7_cond.1 rfl
      have hz0 : pos7Lo gs.r = 0 := pos7Lo_eq_zero (by omega)
      have hz1 : pos7Lo (gs.r + K) = 0 := pos7Lo_eq_zero (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero, hz0, hz1, Finset.range_zero, Finset.sum_empty] at hP7 hQ7 ⊢
      exact ⟨⟨hP7, hQ7⟩, le_rfl⟩
    | true =>
      have hge := hk7_cond.2 rfl
      have hp7_adv : pos7Lo gs.r + nC = pos7Lo (gs.r + K) := (pos7Lo_adv_eq gs.r K hge).symm
      have hu7 := pqLeaf24_update_coarse hp hnC_le (h7raw rfl) (h7lt rfl)
      simp only [↓reduceIte]
      rw [← hP7, ← hQ7, hp7_adv] at hu7
      exact ⟨hu7, by omega⟩
  have hP8Q8_adv :
      (let (dp8, dq8) := if hasK8 then pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw8 % ((1 : ℕ) <<< (24 * nC))) else (0, 0)
       gs.P8 + dp8 = ∑ i ∈ range (pos8Lo (gs.r + K)), gk 8 i ∧
       gs.Q8 + 4 * (dq8 + pos8Lo gs.r * dp8) = ∑ i ∈ range (pos8Lo (gs.r + K)), (4 * i) * gk 8 i) ∧
      pos8Lo gs.r ≤ pos8Lo (gs.r + K) := by
    cases hasK8 with
    | false =>
      have hle := hk8_cond.1 rfl
      have hz0 : pos8Lo gs.r = 0 := pos8Lo_eq_zero (by omega)
      have hz1 : pos8Lo (gs.r + K) = 0 := pos8Lo_eq_zero (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hP8, hQ8, hz0, hz1, Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.mul_zero, le_rfl, and_self]
    | true =>
      have hge := hk8_cond.2 rfl
      have hu8 := pqLeaf24_update_coarse hp hnC_le (h8raw rfl) (h8lt rfl)
      have hp8_adv : pos8Lo gs.r + nC = pos8Lo (gs.r + K) := (pos8Lo_adv_eq gs.r K hge).symm
      simp only [↓reduceIte]
      exact ⟨⟨by rw [hP8, ← hp8_adv]; exact hu8.1, by rw [hQ8, ← hp8_adv]; exact hu8.2⟩, by omega⟩
  unfold GridStateLo.Valid tileAdvanceStateLo; dsimp only
  refine ⟨by omega,
    by rw [hP2, ← hp2_adv]; exact hu2.1, by rw [hQ2, ← hp2_adv]; exact hu2.2,
    by rw [hP3, ← hp3_adv]; exact hu3.1, by rw [hQ3, ← hp3_adv]; exact hu3.2,
    by rw [hP4, ← hp4_adv]; exact hu4.1, by rw [hQ4, ← hp4_adv]; exact hu4.2,
    by rw [hP5, ← hp5_adv]; exact hu5.1, by rw [hQ5, ← hp5_adv]; exact hu5.2,
    by rw [hP6, ← hp6_adv]; exact hu6.1, by rw [hQ6, ← hp6_adv]; exact hu6.2,
    hP7Q7_adv.1.1, hP7Q7_adv.1.2,
    hP8Q8_adv.1.1, hP8Q8_adv.1.2,
    h2v, le_trans h2b (by omega), h2bb, h2tot,
    h3v, le_trans h3b (by omega), h3bb, h3tot,
    h4v, le_trans h4b (by omega), h4bb, h4tot,
    h5v, le_trans h5b (by omega), h5bb, h5tot,
    h6v, le_trans h6b (by omega), h6bb, h6tot,
    h7v, le_trans h7b hP7Q7_adv.2, h7bb, h7tot,
    h8v, le_trans h8b hP8Q8_adv.2, h8bb, h8tot, hmob1⟩

private theorem oddStepFnLo_telescope {hasK7 : Bool} {r u P1 Q1 P3 Q3 P5 Q5 P7 Q7 : ℕ}
    (hk7_cond : (hasK7 = false → r + u < rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ r))
    (hP3 : P3 = ∑ i ∈ range (pos3Lo r), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (pos3Lo r), i * fk 3 i)
    (hP5 : P5 = ∑ i ∈ range (pos5Lo r), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (pos5Lo r), i * fk 5 i)
    (hP7 : P7 = ∑ i ∈ range (pos7Lo r), gk 7 i) (hQ7 : Q7 = ∑ i ∈ range (pos7Lo r), (4 * i) * gk 7 i) :
    let j0 := jMin + 2 * r
    let j := j0 + 2 * u
    ((840 * off - 3) * P1 + 840 * Q1 + (840 * off - 3) * P3 + 280 * Q3 +
      (840 * off - 3) * P5 + 168 * Q5 + (840 * off - 3) * P7 + 120 * Q7) +
      ∑ v ∈ range (u + 1), oddStepFnLo hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) v =
    (840 * off - 3) * P1 + 840 * Q1 +
    (840 * off - 3) * (∑ i ∈ range (j - 3 * off - 2), fk 3 i) + 280 * (∑ i ∈ range (j - 3 * off - 2), i * fk 3 i) +
    (840 * off - 3) * (∑ i ∈ range (j - 5 * off - 4), fk 5 i) + 168 * (∑ i ∈ range (j - 5 * off - 4), i * fk 5 i) +
    (840 * off - 3) * (∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), gk 7 i) +
      120 * (∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), (4 * i) * gk 7 i) := by
  intro j0 j
  have hp3 : j - 3 * off - 2 = pos3Lo r + 2 * (u + 1) := by dsimp [j, j0, pos3Lo, jMin, off, r0, R]; omega
  have hp5 : j - 5 * off - 4 = pos5Lo r + 2 * (u + 1) := by dsimp [j, j0, pos5Lo, jMin, off, r0, R]; omega
  have hp7 : (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0) = pos7Lo (r + (u + 1)) := by
    unfold pos7Lo; simp only [show jMin + 2 * (r + (u + 1)) - 2 = j by dsimp [j, j0, jMin]; omega]
  have hfine (f : ℕ → ℕ) (p : ℕ) := sum_range_two_mul_pair f p u
  have hc7 :
      ((840 * off - 3) * P7 + 120 * Q7) +
      ∑ v ∈ range (u + 1),
        ((if hasK7 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 120 * (4 * pos7Lo r)
          else (840 * off - 3) + 120 * (4 * pos7Lo r - 2)) else 0) *
            (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v else 0) +
         v * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v else 0))) =
      (840 * off - 3) * (∑ i ∈ range (pos7Lo (r + (u + 1))), gk 7 i) +
      120 * (∑ i ∈ range (pos7Lo (r + (u + 1))), (4 * i) * gk 7 i) := by
    cases hasK7 with
    | false =>
      have hlt := hk7_cond.1 rfl
      have hz0 : pos7Lo r = 0 := pos7Lo_eq_zero (by omega)
      have hz1 : pos7Lo (r + (u + 1)) = 0 := pos7Lo_eq_zero (by omega)
      simp [hP7, hQ7, hz0, hz1]
    | true =>
      have hge := hk7_cond.2 rfl
      simp only [↓reduceIte]
      have hcoarse7 :
          ∑ v ∈ range (u + 1),
            ((if (j0 % 4 == 0) = true then (840 * off - 3) + 120 * (4 * pos7Lo r)
              else (840 * off - 3) + 120 * (4 * pos7Lo r - 2)) * fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v +
             v * (240 * fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v)) =
          (840 * off - 3) * (∑ i ∈ range (pos7Lo (r + (u + 1)) - pos7Lo r), gk 7 (pos7Lo r + i)) +
          120 * (∑ i ∈ range (pos7Lo (r + (u + 1)) - pos7Lo r), (4 * (pos7Lo r + i)) * gk 7 (pos7Lo r + i)) := by
        have hpos_odd : (j0 % 4 == 0) = false → 1 ≤ pos7Lo r := fun hodd => by
          have hnot0 : j0 % 4 ≠ 0 := by simpa using hodd
          have hne : r ≠ rK7Lo := by intro heq; subst heq; exact hnot0 (by decide)
          rw [pos7Lo_eq_pos (by omega)]; omega
        clear j hp3 hp5 hp7 hk7_cond hfine
        induction u with
        | zero =>
          have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
          rcases hpar with h0 | h2
          · have hb : (j0 % 4 == 0) = true := by simp [h0]
            have hd : pos7Lo (r + 1) - pos7Lo r = 1 := by
              have := pos7Lo_adv_eq r 1 hge; rw [show jMin + 2 * r = j0 from rfl, hb] at this; dsimp at this; omega
            rw [hd]; simp [fvCoarse, hb]; ring
          · have hb : (j0 % 4 == 0) = false := by simp [h2]
            have hd : pos7Lo (r + 1) - pos7Lo r = 0 := by
              have := pos7Lo_adv_eq r 1 hge; rw [show jMin + 2 * r = j0 from rfl, hb] at this; dsimp at this; omega
            rw [hd]; simp [fvCoarse, hb]
        | succ u ih =>
          rw [Finset.sum_range_succ, ih]
          have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
          rcases hpar with h0 | h2
          · have hb : (j0 % 4 == 0) = true := by simp [h0]
            have ha1 := pos7Lo_adv_eq r (u + 1) hge; have ha2 := pos7Lo_adv_eq r (u + 2) hge
            rw [show jMin + 2 * r = j0 from rfl, hb] at ha1 ha2; dsimp at ha1 ha2
            by_cases hev : (u + 1) % 2 = 0
            · have hd : pos7Lo (r + (u + 2)) - pos7Lo r = (pos7Lo (r + (u + 1)) - pos7Lo r) + 1 := by omega
              have hq : pos7Lo (r + (u + 1)) - pos7Lo r = (u + 1) / 2 := by omega
              rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
              simp only [fvCoarse, hb, ↓reduceIte, hev]
              have hdiv2 : 2 * ((u + 1) / 2) = u + 1 := by omega
              have hlin : (u + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) =
                  120 * (4 * ((u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by
                calc (u + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2))
                    = (2 * ((u + 1) / 2)) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) := by rw [hdiv2]
                  _ = 120 * (4 * ((u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by ring
              linarith
            · have hd : pos7Lo (r + (u + 2)) - pos7Lo r = pos7Lo (r + (u + 1)) - pos7Lo r := by omega
              rw [hd]; simp [fvCoarse, hb, hev]
          · have hb : (j0 % 4 == 0) = false := by simp [h2]
            have hpos7 := hpos_odd hb
            have ha1 := pos7Lo_adv_eq r (u + 1) hge; have ha2 := pos7Lo_adv_eq r (u + 2) hge
            rw [show jMin + 2 * r = j0 from rfl, hb] at ha1 ha2; dsimp at ha1 ha2
            by_cases hodd : (u + 1) % 2 = 1
            · have hd : pos7Lo (r + (u + 2)) - pos7Lo r = (pos7Lo (r + (u + 1)) - pos7Lo r) + 1 := by omega
              have hq : pos7Lo (r + (u + 1)) - pos7Lo r = (u + 1) / 2 := by omega
              rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
              simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
              have hdiv2 : u + 1 = 2 * ((u + 1) / 2) + 1 := by omega
              have hsub : 4 * pos7Lo r - 2 + 2 = 4 * pos7Lo r := by omega
              have hstep : ((840 * off - 3) + 120 * (4 * pos7Lo r - 2)) * gk 7 (pos7Lo r + (u + 1) / 2) +
                  (u + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) =
                  (840 * off - 3) * gk 7 (pos7Lo r + (u + 1) / 2) +
                  120 * (4 * (pos7Lo r + (u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by
                have hmul2 : (u + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) =
                    (2 * ((u + 1) / 2) + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) := congrArg (· * _) hdiv2
                rw [hmul2]
                calc ((840 * off - 3) + 120 * (4 * pos7Lo r - 2)) * gk 7 (pos7Lo r + (u + 1) / 2) +
                        (2 * ((u + 1) / 2) + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2))
                    = (840 * off - 3) * gk 7 (pos7Lo r + (u + 1) / 2) +
                        120 * ((4 * pos7Lo r - 2 + 2) + 4 * ((u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by ring
                  _ = (840 * off - 3) * gk 7 (pos7Lo r + (u + 1) / 2) +
                        120 * (4 * (pos7Lo r + (u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by rw [hsub]; ring
              linarith
            · have hd : pos7Lo (r + (u + 2)) - pos7Lo r = pos7Lo (r + (u + 1)) - pos7Lo r := by omega
              rw [hd]; simp [fvCoarse, hb, hodd]
      have h7ge : pos7Lo r ≤ pos7Lo (r + (u + 1)) := by have := pos7Lo_adv_eq r (u + 1) hge; omega
      have h7eq : pos7Lo (r + (u + 1)) = pos7Lo r + (pos7Lo (r + (u + 1)) - pos7Lo r) := by omega
      have h7q : ∑ i ∈ range (pos7Lo r + (pos7Lo (r + (u + 1)) - pos7Lo r)), (4 * i) * gk 7 i =
          (∑ i ∈ range (pos7Lo r), (4 * i) * gk 7 i) +
          ∑ i ∈ range (pos7Lo (r + (u + 1)) - pos7Lo r), (4 * (pos7Lo r + i)) * gk 7 (pos7Lo r + i) :=
        Finset.sum_range_add (fun i => (4 * i) * gk 7 i) _ _
      rw [hcoarse7, hP7, hQ7]; conv_rhs => rw [h7eq]
      rw [Finset.sum_range_add, h7q]; ring
  have hsum_split :
      ∑ v ∈ range (u + 1), oddStepFnLo hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) v =
      ((840 * off - 3) * (∑ v ∈ range (u + 1), (fk 3 (pos3Lo r + 2 * v) + fk 3 (pos3Lo r + 2 * v + 1))) +
       280 * (∑ v ∈ range (u + 1), ((pos3Lo r + 2 * v) * fk 3 (pos3Lo r + 2 * v) +
         (pos3Lo r + 2 * v + 1) * fk 3 (pos3Lo r + 2 * v + 1)))) +
      ((840 * off - 3) * (∑ v ∈ range (u + 1), (fk 5 (pos5Lo r + 2 * v) + fk 5 (pos5Lo r + 2 * v + 1))) +
       168 * (∑ v ∈ range (u + 1), ((pos5Lo r + 2 * v) * fk 5 (pos5Lo r + 2 * v) +
         (pos5Lo r + 2 * v + 1) * fk 5 (pos5Lo r + 2 * v + 1)))) +
      ∑ v ∈ range (u + 1),
        ((if hasK7 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 120 * (4 * pos7Lo r)
          else (840 * off - 3) + 120 * (4 * pos7Lo r - 2)) else 0) *
            (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v else 0) +
         v * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v else 0))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; unfold oddStepFnLo; dsimp only; ring
  rw [hsum_split, ← (hfine (fk 3) (pos3Lo r)).1, ← (hfine (fk 3) (pos3Lo r)).2,
      ← (hfine (fk 5) (pos5Lo r)).1, ← (hfine (fk 5) (pos5Lo r)).2, hp3, hp5, hp7]
  have h35 : ((840 * off - 3) * P3 + 280 * Q3 + (840 * off - 3) * P5 + 168 * Q5) +
      (((840 * off - 3) * ∑ i ∈ range (2 * (u + 1)), fk 3 (pos3Lo r + i) +
        280 * ∑ i ∈ range (2 * (u + 1)), (pos3Lo r + i) * fk 3 (pos3Lo r + i)) +
       ((840 * off - 3) * ∑ i ∈ range (2 * (u + 1)), fk 5 (pos5Lo r + i) +
        168 * ∑ i ∈ range (2 * (u + 1)), (pos5Lo r + i) * fk 5 (pos5Lo r + i))) =
      (840 * off - 3) * (∑ i ∈ range (pos3Lo r + 2 * (u + 1)), fk 3 i) +
        280 * (∑ i ∈ range (pos3Lo r + 2 * (u + 1)), i * fk 3 i) +
      (840 * off - 3) * (∑ i ∈ range (pos5Lo r + 2 * (u + 1)), fk 5 i) +
        168 * (∑ i ∈ range (pos5Lo r + 2 * (u + 1)), i * fk 5 i) := by
    rw [hP3, hQ3, hP5, hQ5, Finset.sum_range_add (fk 3), Finset.sum_range_add (fk 5),
        sum_shift_mul (fk 3), sum_shift_mul (fk 5)]; ring
  linarith [h35, hc7]

private theorem evenStepFnLo_telescope {hasK8 : Bool} {r u P2 Q2 P4 Q4 P6 Q6 P8 Q8 : ℕ}
    (hk8_cond : (hasK8 = false → r + u < rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ r))
    (hP2 : P2 = ∑ i ∈ range (pos2Lo r), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (pos2Lo r), i * fk 2 i)
    (hP4 : P4 = ∑ i ∈ range (pos4Lo r), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (pos4Lo r), i * fk 4 i)
    (hP6 : P6 = ∑ i ∈ range (pos6Lo r), gk 6 i) (hQ6 : Q6 = ∑ i ∈ range (pos6Lo r), (4 * i) * gk 6 i)
    (hP8 : P8 = ∑ i ∈ range (pos8Lo r), gk 8 i) (hQ8 : Q8 = ∑ i ∈ range (pos8Lo r), (4 * i) * gk 8 i) :
    let j0 := jMin + 2 * r
    let j := j0 + 2 * u
    (420 * ((2 * off + 2) * P2 + Q2) + 210 * ((4 * off + 4) * P4 + Q4) +
      140 * ((6 * off + 24) * P6 + Q6) + 105 * ((8 * off + 32) * P8 + Q8)) +
      ∑ v ∈ range (u + 1), evenStepFnLo hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) v =
    420 * ((2 * off + 2) * (∑ i ∈ range (j - 2 * off + 1), fk 2 i) + ∑ i ∈ range (j - 2 * off + 1), i * fk 2 i) +
    210 * ((4 * off + 4) * (∑ i ∈ range (j - 4 * off + 1), fk 4 i) + ∑ i ∈ range (j - 4 * off + 1), i * fk 4 i) +
    140 * ((6 * off + 24) * (∑ i ∈ range ((j - 6 * off) / 4 + 1), gk 6 i) +
      ∑ i ∈ range ((j - 6 * off) / 4 + 1), (4 * i) * gk 6 i) +
    105 * ((8 * off + 32) * (∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), gk 8 i) +
      ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), (4 * i) * gk 8 i) := by
  intro j0 j
  have hp2 : j - 2 * off + 1 = pos2Lo r + 2 * (u + 1) := by dsimp [j, j0, pos2Lo, jMin, off, r0, R]; omega
  have hp4 : j - 4 * off + 1 = pos4Lo r + 2 * (u + 1) := by dsimp [j, j0, pos4Lo, jMin, off, r0, R]; omega
  have hp6 : (j - 6 * off) / 4 + 1 = pos6Lo (r + (u + 1)) := by dsimp [j, j0, pos6Lo, jMin, off, r0, R]; omega
  have hp8 : (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0) = pos8Lo (r + (u + 1)) := by
    unfold pos8Lo; simp only [show jMin + 2 * (r + (u + 1)) - 2 = j by dsimp [j, j0]; omega]
  have hfine (f : ℕ → ℕ) (p : ℕ) := sum_range_two_mul_pair f p u
  have hcoarse_hi (g : ℕ → ℕ) (posFn : ℕ → ℕ) (c b0 : ℕ)
      (hadv : ∀ K, posFn (r + K) = posFn r + (if (j0 % 4 == 0) = true then (K + 1) / 2 else K / 2))
      (hpos_odd : (j0 % 4 == 0) = false → 1 ≤ posFn r) :
      ∑ v ∈ range (u + 1),
        ((if (j0 % 4 == 0) = true then c * (b0 + 4 * posFn r) else c * (b0 + (4 * posFn r - 2))) *
            fvCoarse (j0 % 4 == 0) g (posFn r) v +
         v * ((2 * c) * fvCoarse (j0 % 4 == 0) g (posFn r) v)) =
      c * (b0 * (∑ i ∈ range (posFn (r + (u + 1)) - posFn r), g (posFn r + i)) +
        ∑ i ∈ range (posFn (r + (u + 1)) - posFn r), (4 * (posFn r + i)) * g (posFn r + i)) := by
    clear j hp2 hp4 hp6 hp8 hk8_cond hfine
    induction u with
    | zero =>
      have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
      rcases hpar with h0 | h2
      · have hb : (j0 % 4 == 0) = true := by simp [h0]
        have hd : posFn (r + 1) - posFn r = 1 := by have := hadv 1; rw [hb] at this; dsimp at this; omega
        rw [hd]; simp [fvCoarse, hb]; ring
      · have hb : (j0 % 4 == 0) = false := by simp [h2]
        have hd : posFn (r + 1) - posFn r = 0 := by have := hadv 1; rw [hb] at this; dsimp at this; omega
        rw [hd]; simp [fvCoarse, hb]
    | succ u ih =>
      rw [Finset.sum_range_succ, ih]
      have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
      rcases hpar with h0 | h2
      · have hb : (j0 % 4 == 0) = true := by simp [h0]
        have ha1 := hadv (u + 1); have ha2 := hadv (u + 2)
        rw [hb] at ha1 ha2; dsimp at ha1 ha2
        by_cases hev : (u + 1) % 2 = 0
        · have hd : posFn (r + (u + 2)) - posFn r = (posFn (r + (u + 1)) - posFn r) + 1 := by omega
          have hq : posFn (r + (u + 1)) - posFn r = (u + 1) / 2 := by omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
          simp only [fvCoarse, hb, ↓reduceIte, hev]
          have hdiv2 : 2 * ((u + 1) / 2) = u + 1 := by omega
          have hlin : (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
              c * (4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by
            calc (u + 1) * (2 * c * g (posFn r + (u + 1) / 2))
                = (2 * ((u + 1) / 2)) * (2 * c * g (posFn r + (u + 1) / 2)) := by rw [hdiv2]
              _ = c * (4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by ring
          linarith
        · have hd : posFn (r + (u + 2)) - posFn r = posFn (r + (u + 1)) - posFn r := by omega
          rw [hd]; simp [fvCoarse, hb, hev]
      · have hb : (j0 % 4 == 0) = false := by simp [h2]
        have hp1 := hpos_odd hb
        have ha1 := hadv (u + 1); have ha2 := hadv (u + 2)
        rw [hb] at ha1 ha2; dsimp at ha1 ha2
        by_cases hodd : (u + 1) % 2 = 1
        · have hd : posFn (r + (u + 2)) - posFn r = (posFn (r + (u + 1)) - posFn r) + 1 := by omega
          have hq : posFn (r + (u + 1)) - posFn r = (u + 1) / 2 := by omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
          simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
          have hdiv2 : u + 1 = 2 * ((u + 1) / 2) + 1 := by omega
          have hsub : b0 + (4 * posFn r - 2) + 2 = b0 + 4 * posFn r := by omega
          have hstep : c * (b0 + (4 * posFn r - 2)) * g (posFn r + (u + 1) / 2) +
              (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
              c * (b0 * g (posFn r + (u + 1) / 2) + (4 * (posFn r + (u + 1) / 2)) * g (posFn r + (u + 1) / 2)) := by
            have hmul2 : (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
                (2 * ((u + 1) / 2) + 1) * (2 * c * g (posFn r + (u + 1) / 2)) := congrArg (· * _) hdiv2
            rw [hmul2]
            calc c * (b0 + (4 * posFn r - 2)) * g (posFn r + (u + 1) / 2) +
                    (2 * ((u + 1) / 2) + 1) * (2 * c * g (posFn r + (u + 1) / 2))
                = c * ((b0 + (4 * posFn r - 2) + 2) + 4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by ring
              _ = c * (b0 * g (posFn r + (u + 1) / 2) + (4 * (posFn r + (u + 1) / 2)) * g (posFn r + (u + 1) / 2)) := by
                    rw [hsub]; ring
          linarith
        · have hd : posFn (r + (u + 2)) - posFn r = posFn (r + (u + 1)) - posFn r := by omega
          rw [hd]; simp [fvCoarse, hb, hodd]
  have hc6 := hcoarse_hi (gk 6) pos6Lo 140 (6 * off + 24) (fun K => pos6Lo_adv_eq r K) (fun _ => by dsimp [pos6Lo, jMin, off, r0, R]; omega)
  have hc8 :
      105 * ((8 * off + 32) * P8 + Q8) +
      ∑ v ∈ range (u + 1),
        ((if hasK8 then (if (j0 % 4 == 0) = true then 105 * (8 * off + 32 + 4 * pos8Lo r)
          else 105 * (8 * off + 32 + (4 * pos8Lo r - 2))) else 0) *
            (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) v else 0) +
         v * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) v else 0))) =
      105 * ((8 * off + 32) * (∑ i ∈ range (pos8Lo (r + (u + 1))), gk 8 i) +
        ∑ i ∈ range (pos8Lo (r + (u + 1))), (4 * i) * gk 8 i) := by
    cases hasK8 with
    | false =>
      have hlt := hk8_cond.1 rfl
      have hz0 : pos8Lo r = 0 := pos8Lo_eq_zero (by omega)
      have hz1 : pos8Lo (r + (u + 1)) = 0 := pos8Lo_eq_zero (by omega)
      simp [hP8, hQ8, hz0, hz1]
    | true =>
      have hge := hk8_cond.2 rfl
      simp only [↓reduceIte]
      have h8 := hcoarse_hi (gk 8) pos8Lo 105 (8 * off + 32) (fun K => pos8Lo_adv_eq r K hge) (fun hodd => by
        have hnot0 : j0 % 4 ≠ 0 := by simpa using hodd
        have hne : r ≠ rK8Lo := by
          intro heq; subst heq; exact hnot0 (by decide)
        rw [pos8Lo_eq_pos (by omega)]; omega)
      have h8ge : pos8Lo r ≤ pos8Lo (r + (u + 1)) := by have := pos8Lo_adv_eq r (u + 1) hge; omega
      have h8eq : pos8Lo (r + (u + 1)) = pos8Lo r + (pos8Lo (r + (u + 1)) - pos8Lo r) := by omega
      have h8q : ∑ i ∈ range (pos8Lo r + (pos8Lo (r + (u + 1)) - pos8Lo r)), (4 * i) * gk 8 i =
          (∑ i ∈ range (pos8Lo r), (4 * i) * gk 8 i) +
          ∑ i ∈ range (pos8Lo (r + (u + 1)) - pos8Lo r), (4 * (pos8Lo r + i)) * gk 8 (pos8Lo r + i) :=
        Finset.sum_range_add (fun i => (4 * i) * gk 8 i) _ _
      rw [h8, hP8, hQ8]; conv_rhs => rw [h8eq]
      rw [Finset.sum_range_add, h8q]; ring
  have hsum_split :
      ∑ v ∈ range (u + 1), evenStepFnLo hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) v =
      (420 * (2 * off + 2) * (∑ v ∈ range (u + 1), (fk 2 (pos2Lo r + 2 * v) + fk 2 (pos2Lo r + 2 * v + 1))) +
       420 * (∑ v ∈ range (u + 1), ((pos2Lo r + 2 * v) * fk 2 (pos2Lo r + 2 * v) +
         (pos2Lo r + 2 * v + 1) * fk 2 (pos2Lo r + 2 * v + 1)))) +
      (210 * (4 * off + 4) * (∑ v ∈ range (u + 1), (fk 4 (pos4Lo r + 2 * v) + fk 4 (pos4Lo r + 2 * v + 1))) +
       210 * (∑ v ∈ range (u + 1), ((pos4Lo r + 2 * v) * fk 4 (pos4Lo r + 2 * v) +
         (pos4Lo r + 2 * v + 1) * fk 4 (pos4Lo r + 2 * v + 1)))) +
      (∑ v ∈ range (u + 1),
        ((if (j0 % 4 == 0) = true then 140 * (6 * off + 24 + 4 * pos6Lo r)
          else 140 * (6 * off + 24 + (4 * pos6Lo r - 2))) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Lo r) v +
         v * ((2 * 140) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Lo r) v))) +
      (∑ v ∈ range (u + 1),
        ((if hasK8 then (if (j0 % 4 == 0) = true then 105 * (8 * off + 32 + 4 * pos8Lo r)
          else 105 * (8 * off + 32 + (4 * pos8Lo r - 2))) else 0) *
            (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) v else 0) +
         v * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) v else 0)))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; unfold evenStepFnLo; dsimp only; ring
  have h6ge : pos6Lo r ≤ pos6Lo (r + (u + 1)) := by have := pos6Lo_adv_eq r (u + 1); omega
  have h6eq : pos6Lo (r + (u + 1)) = pos6Lo r + (pos6Lo (r + (u + 1)) - pos6Lo r) := by omega
  have h6q : ∑ i ∈ range (pos6Lo r + (pos6Lo (r + (u + 1)) - pos6Lo r)), (4 * i) * gk 6 i =
      (∑ i ∈ range (pos6Lo r), (4 * i) * gk 6 i) +
      ∑ i ∈ range (pos6Lo (r + (u + 1)) - pos6Lo r), (4 * (pos6Lo r + i)) * gk 6 (pos6Lo r + i) :=
    Finset.sum_range_add (fun i => (4 * i) * gk 6 i) _ _
  rw [hsum_split, hc6, ← (hfine (fk 2) (pos2Lo r)).1, ← (hfine (fk 2) (pos2Lo r)).2,
      ← (hfine (fk 4) (pos4Lo r)).1, ← (hfine (fk 4) (pos4Lo r)).2,
      hp2, hp4, hp6, hp8]
  have h24 : (420 * ((2 * off + 2) * P2 + Q2) + 210 * ((4 * off + 4) * P4 + Q4) +
        140 * ((6 * off + 24) * P6 + Q6)) +
      ((420 * (2 * off + 2) * ∑ i ∈ range (2 * (u + 1)), fk 2 (pos2Lo r + i) +
        420 * ∑ i ∈ range (2 * (u + 1)), (pos2Lo r + i) * fk 2 (pos2Lo r + i)) +
       (210 * (4 * off + 4) * ∑ i ∈ range (2 * (u + 1)), fk 4 (pos4Lo r + i) +
        210 * ∑ i ∈ range (2 * (u + 1)), (pos4Lo r + i) * fk 4 (pos4Lo r + i)) +
       140 * ((6 * off + 24) * ∑ i ∈ range (pos6Lo (r + (u + 1)) - pos6Lo r), gk 6 (pos6Lo r + i) +
        ∑ i ∈ range (pos6Lo (r + (u + 1)) - pos6Lo r), (4 * (pos6Lo r + i)) * gk 6 (pos6Lo r + i))) =
      420 * ((2 * off + 2) * (∑ i ∈ range (pos2Lo r + 2 * (u + 1)), fk 2 i) +
        ∑ i ∈ range (pos2Lo r + 2 * (u + 1)), i * fk 2 i) +
      210 * ((4 * off + 4) * (∑ i ∈ range (pos4Lo r + 2 * (u + 1)), fk 4 i) +
        ∑ i ∈ range (pos4Lo r + 2 * (u + 1)), i * fk 4 i) +
      140 * ((6 * off + 24) * (∑ i ∈ range (pos6Lo (r + (u + 1))), gk 6 i) +
        ∑ i ∈ range (pos6Lo (r + (u + 1))), (4 * i) * gk 6 i) := by
    rw [hP2, hQ2, hP4, hQ4, hP6, hQ6]
    conv_rhs => rw [h6eq]
    rw [Finset.sum_range_add (fk 2), Finset.sum_range_add (fk 4), Finset.sum_range_add (gk 6),
        sum_shift_mul (fk 2), sum_shift_mul (fk 4), h6q]; ring
  linarith [h24, hc8]

set_option maxHeartbeats 800000 in
theorem checkTileLo_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {limit : ℕ} (hlim_le : limit ≤ nGrid - 1)
    {gs gs' : GridStateLo} (hgs : gs.Valid) (hlt : gs.r < limit)
    (hk7_cond : (hasK7 = false → limit ≤ rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ gs.r))
    (hk8_cond : (hasK8 = false → limit ≤ rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ gs.r))
    (hok : checkTileLo pctx gctx hasK7 hasK8 limit gs = (true, gs')) :
    gs'.Valid ∧ gs.r < gs'.r ∧ gs'.r ≤ limit ∧
    ∀ r, gs.r ≤ r → r < gs'.r → psiGridIneqLo r := by
  have hbd_c := hbd; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbdP1, hbdQ1, hbdWcB⟩ := hbd_c
  have hgctx_c := hgctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hglogLo, hglogHi, hgP1, hgQ1, hgwcB⟩ := hgctx_c
  have hgs_c := hgs
  obtain ⟨hrN, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8,
    hst2, hb2, hbb2, htot2, hst3, hb3, hbb3, htot3, hst4, hb4, hbb4, htot4, hst5, hb5, hbb5, htot5,
    hst6, hb6, hbb6, htot6, hst7, hb7, hbb7, htot7, hst8, hb8, hbb8, htot8, hmob⟩ := hgs_c
  unfold checkTileLo at hok; dsimp only at hok
  let j0 := jMin + 2 * gs.r
  let maxK := min 1024 (limit - gs.r)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo := x0.1 / B
  cases hmob_step : advanceMob roughMu M847f.RoundedLog.logNatBounds56
      gctx.logBLo56 gctx.logBHi56 dLo gs.mob with
  | mk okMob mob1 =>
  rw [hmob_step] at hok; dsimp only at hok
  cases okMob with | false => simp at hok | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases hguard : decide (mob1.H_lo ≤ 2 * Q56) with
  | false => rw [hguard] at hok; simp at hok
  | true =>
  rw [hguard] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hH_ub : mob1.H_lo ≤ 2 * Q56 := by simpa [decide_eq_true_eq] using hguard
  have hmob1 := advanceMob_sound
    (by rw [hglogLo]; exact logB_bounds56.1) (by rw [hglogHi]; exact logB_bounds56.2)
    (fun n hn => M847f.RoundedLog.logNatBounds56_spec hn) hmob hmob_step
  let dNext := nextNonZeroMuLoop roughMu 1000 (dLo + 1)
  cases hchk1 : tileChkW j0 dNext 1 with
  | false => rw [hchk1] at hok; simp at hok
  | true =>
  rw [hchk1] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  let K := M847f.Stage3.findTileWidth (tileChkW j0 dNext) maxK
  have hK_spec := M847f.Stage3.findTileWidth_spec (tileChkW j0 dNext) (maxK := maxK) (by dsimp [maxK]; omega) hchk1
  obtain ⟨hK1, hK_le_max, hK_chk⟩ := hK_spec
  have hK1024 : K ≤ 1024 := le_trans hK_le_max (Nat.min_le_left _ _)
  have hKr_le : gs.r + K ≤ limit := by have := le_trans hK_le_max (Nat.min_le_right _ _); omega
  have hp2_bd : pos2Lo gs.r + 2048 ≤ st2End := by dsimp [pos2Lo, st2End, st2Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp3_bd : pos3Lo gs.r + 2048 ≤ st3End := by dsimp [pos3Lo, st3End, st3Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp4_bd : pos4Lo gs.r + 2048 ≤ st4End := by dsimp [pos4Lo, st4End, st4Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp5_bd : pos5Lo gs.r + 2048 ≤ st5End := by dsimp [pos5Lo, st5End, st5Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp6_bd : pos6Lo gs.r + 512 ≤ st6End := by dsimp [pos6Lo, st6End, st6Base, jMin, jMax, off, r0, R, Lc, nGrid] at hrN ⊢; omega
  have hp7_bd : pos7Lo gs.r + 512 ≤ st7End := by
    by_cases h7 : gs.r ≤ rK7Lo
    · rw [pos7Lo_eq_zero h7]; decide
    · rw [pos7Lo_eq_pos (by omega)]; dsimp [st7End, st7Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_bd : pos8Lo gs.r + 512 ≤ st8End := by
    by_cases h8 : gs.r ≤ rK8Lo
    · rw [pos8Lo_eq_zero h8]; decide
    · rw [pos8Lo_eq_pos (by omega)]; dsimp [st8End, st8Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  cases hsl2 : gs.st2.slice (pos2Lo gs.r) 2048 with | mk st2' raw2 =>
  cases hsl3 : gs.st3.slice (pos3Lo gs.r) 2048 with | mk st3' raw3 =>
  cases hsl4 : gs.st4.slice (pos4Lo gs.r) 2048 with | mk st4' raw4 =>
  cases hsl5 : gs.st5.slice (pos5Lo gs.r) 2048 with | mk st5' raw5 =>
  cases hsl6 : gs.st6.slice (pos6Lo gs.r) 512 with | mk st6' raw6 =>
  cases hsl7 : (if hasK7 then gs.st7.slice (pos7Lo gs.r) 512 else (gs.st7, 0)) with | mk st7' raw7 =>
  cases hsl8 : (if hasK8 then gs.st8.slice (pos8Lo gs.r) 512 else (gs.st8, 0)) with | mk st8' raw8 =>
  rw [hsl2, hsl3, hsl4, hsl5, hsl6, hsl7, hsl8] at hok; dsimp only at hok
  have hswar_ok : tileCheckSwarLo gctx K
      (tileAffineBoundsLo j0 K x0.1 x0.2 mob1.H_lo mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56).1
      (tileAffineBoundsLo j0 K x0.1 x0.2 mob1.H_lo mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56).2
      ((840 * off - 3) * gctx.P1 + 840 * gctx.Q1 + (840 * off - 3) * gs.P3 + 280 * gs.Q3 +
        (840 * off - 3) * gs.P5 + 168 * gs.Q5 + (840 * off - 3) * gs.P7 + 120 * gs.Q7)
      (420 * ((2 * off + 2) * gs.P2 + gs.Q2) + 210 * ((4 * off + 4) * gs.P4 + gs.Q4) +
        140 * ((6 * off + 24) * gs.P6 + gs.Q6) + 105 * ((8 * off + 32) * gs.P8 + gs.Q8))
      (tileDeltaOddLo gctx hasK7 (j0 % 4 == 0) (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) raw3 raw5 raw7)
      (tileDeltaEvenLo gctx hasK8 (j0 % 4 == 0) (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) raw2 raw4 raw6 raw8) = true :=
    if_not_false_eq_true (congrArg Prod.fst hok)
  rw [hswar_ok] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hok
  subst hok
  have s2 := slice_2048_lo_hi_24 hst2 hb2 hbb2 (by omega) hsl2; dsimp only at s2
  obtain ⟨h2v, h2b, h2bb, h2tot, h2raw, h2lt, h2lo, h2hi⟩ := s2
  have s3 := slice_2048_lo_hi_24 hst3 hb3 hbb3 (by omega) hsl3; dsimp only at s3
  obtain ⟨h3v, h3b, h3bb, h3tot, h3raw, h3lt, h3lo, h3hi⟩ := s3
  have s4 := slice_2048_lo_hi_24 hst4 hb4 hbb4 (by omega) hsl4; dsimp only at s4
  obtain ⟨h4v, h4b, h4bb, h4tot, h4raw, h4lt, h4lo, h4hi⟩ := s4
  have s5 := slice_2048_lo_hi_24 hst5 hb5 hbb5 (by omega) hsl5; dsimp only at s5
  obtain ⟨h5v, h5b, h5bb, h5tot, h5raw, h5lt, h5lo, h5hi⟩ := s5
  let isEven : Bool := j0 % 4 == 0
  have s6 := slice_512_coarse_24 isEven hst6 hb6 hbb6 (by omega) hsl6; dsimp only at s6
  obtain ⟨h6v, h6b, h6bb, h6tot, h6raw, h6lt, h6w⟩ := s6
  have s7_all : st7'.Valid (gk 7) ∧ st7'.baseIdx ≤ pos7Lo gs.r ∧ st7'.blockBins = 16384 ∧
      st7'.baseIdx + st7'.blocks.length * st7'.blockBins = st7End ∧
      (hasK7 = true → raw7 = word (2 ^ 24) 512 (fun i => gk 7 (pos7Lo gs.r + i))) ∧
      (hasK7 = true → ∀ i < 512, gk 7 (pos7Lo gs.r + i) < 2 ^ 24) ∧
      (hasK7 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 7) (pos7Lo gs.r))) := by
    cases hasK7 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsl7
      obtain ⟨rfl, rfl⟩ := hsl7
      exact ⟨hst7, hb7, hbb7, htot7, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl7
      have s7 := slice_512_coarse_24 isEven hst7 hb7 hbb7 (by omega) hsl7; dsimp only at s7
      exact ⟨s7.1, s7.2.1, s7.2.2.1, by rw [s7.2.2.2.1, htot7], fun _ => s7.2.2.2.2.1, fun _ => s7.2.2.2.2.2.1, fun _ => s7.2.2.2.2.2.2⟩
  obtain ⟨h7v, h7b, h7bb, h7tot, h7raw, h7lt, h7w⟩ := s7_all
  have s8_all : st8'.Valid (gk 8) ∧ st8'.baseIdx ≤ pos8Lo gs.r ∧ st8'.blockBins = 16384 ∧
      st8'.baseIdx + st8'.blocks.length * st8'.blockBins = st8End ∧
      (hasK8 = true → raw8 = word (2 ^ 24) 512 (fun i => gk 8 (pos8Lo gs.r + i))) ∧
      (hasK8 = true → ∀ i < 512, gk 8 (pos8Lo gs.r + i) < 2 ^ 24) ∧
      (hasK8 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 8) (pos8Lo gs.r))) := by
    cases hasK8 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsl8
      obtain ⟨rfl, rfl⟩ := hsl8
      exact ⟨hst8, hb8, hbb8, htot8, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl8
      have s8 := slice_512_coarse_24 isEven hst8 hb8 hbb8 (by omega) hsl8; dsimp only at s8
      exact ⟨s8.1, s8.2.1, s8.2.2.1, by rw [s8.2.2.2.1, htot8], fun _ => s8.2.2.2.2.1, fun _ => s8.2.2.2.2.2.1, fun _ => s8.2.2.2.2.2.2⟩
  obtain ⟨h8v, h8b, h8bb, h8tot, h8raw, h8lt, h8w⟩ := s8_all
  have hp2_le : pos2Lo gs.r < 2 ^ 29 := by dsimp [pos2Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp3_le : pos3Lo gs.r < 2 ^ 29 := by dsimp [pos3Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp4_le : pos4Lo gs.r < 2 ^ 29 := by dsimp [pos4Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp5_le : pos5Lo gs.r < 2 ^ 29 := by dsimp [pos5Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp6_le : pos6Lo gs.r < 2 ^ 26 := by dsimp [pos6Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp7_le : pos7Lo gs.r < 2 ^ 26 := by
    by_cases h7 : gs.r ≤ rK7Lo
    · rw [pos7Lo_eq_zero h7]; decide
    · rw [pos7Lo_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_le : pos8Lo gs.r < 2 ^ 25 := by
    by_cases h8 : gs.r ≤ rK8Lo
    · rw [pos8Lo_eq_zero h8]; decide
    · rw [pos8Lo_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hdOdd := tileDeltaOddLo_spec hgctx hp3_le hp5_le hp7_le h3lt h3lo h3hi h5lt h5lo h5hi h7lt h7w
  have hdEven := tileDeltaEvenLo_spec hgctx hp2_le hp4_le hp6_le hp8_le h2lt h2lo h2hi h4lt h4lo h4hi h6lt h6w h8lt h8w
  have hswar_all := tileCheckSwarLo_spec hgctx hK1024 hdOdd.1 hdOdd.2 hdEven.1 hdEven.2 hswar_ok
  refine ⟨?_, by change gs.r < gs.r + K; omega, by change gs.r + K ≤ limit; exact hKr_le, ?_⟩
  · exact tileAdvanceStateLo_valid hp hlim_le hgs hK1024 hKr_le hk7_cond hk8_cond
      h2v h2b h2bb (by rw [h2tot, htot2]) h2raw h2lt
      h3v h3b h3bb (by rw [h3tot, htot3]) h3raw h3lt
      h4v h4b h4bb (by rw [h4tot, htot4]) h4raw h4lt
      h5v h5b h5bb (by rw [h5tot, htot5]) h5raw h5lt
      h6v h6b h6bb (by rw [h6tot, htot6]) h6raw h6lt
      h7v h7b h7bb h7tot h7raw h7lt
      h8v h8b h8bb h8tot h8raw h8lt hmob1.1
  · intro r hr_lo hr_hi
    change r < gs.r + K at hr_hi
    let u := r - gs.r
    have hu : u < K := by dsimp [u]; omega
    have hj_eq : jMin + 2 * r = j0 + 2 * u := by dsimp [j0, u]; omega
    unfold psiGridIneqLo; rw [hj_eq]
    have hju_le_max2 : j0 + 2 * u ≤ jMax - 2 := by dsimp [j0, jMax, jMin, nGrid] at hrN hlim_le hKr_le hu ⊢; omega
    have hj0_ge : jMin ≤ j0 := by dsimp [j0]; omega
    have hj0_divR : j0 / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hrN ⊢; omega
    have hjend_divR : (j0 + 2 * (K - 1)) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hlim_le hKr_le hK1 ⊢; omega
    have hx0_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
      (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') hj0_divR
    have hx0_nd := expHalf_node_bounds hj0_divR
    have hxend_nd := expHalf_node_bounds hjend_divR
    have hnode_ge_x0 : x0.1 ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) :=
      le_trans hx0_nd.1 (M847f.MonotonicityBridge.node_mono (by omega))
    have hnode_le_end : M847f.MonotonicityBridge.node (j0 + 2 * u) ≤
        (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))).2 :=
      le_trans (M847f.MonotonicityBridge.node_mono (by omega)) hxend_nd.2
    have hnode_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) :=
      le_trans hmin_br (le_trans (expHalf_node_bounds (by decide)).1 (M847f.MonotonicityBridge.node_mono (by omega)))
    have hnode_lt_max : M847f.MonotonicityBridge.node (j0 + 2 * u) < (Dmax + 1) * B :=
      lt_of_le_of_lt (le_trans (M847f.MonotonicityBridge.node_mono (by omega)) (expHalf_node_bounds (by decide)).2) hmax_br
    have hD_le : mob1.D ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B := by
      rw [hmob1.2]; exact Nat.div_le_div_right hnode_ge_x0
    have hD_zero : ∀ d, mob1.D < d → d ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B → roughMu d = 0 := by
      intro d hd1 hd2
      have hspec_next := nextNonZeroMuLoop_spec roughMu 1000 (dLo + 1)
      have hchk_lt : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))).2 < dNext * B := by
        simpa [tileChkW, decide_eq_true_eq] using hK_chk
      have hlt_dNext : M847f.MonotonicityBridge.node (j0 + 2 * u) / B < dNext :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (lt_of_le_of_lt hnode_le_end hchk_lt)
      rw [hmob1.2] at hd1
      exact hspec_next.2 d (by omega) (by omega)
    have hodd_tel := oddStepFnLo_telescope (hasK7 := hasK7) (u := u) (P1 := bd.P1) (Q1 := bd.Q1)
      ⟨fun h => by have := hk7_cond.1 h; omega, hk7_cond.2⟩ hP3 hQ3 hP5 hQ5 hP7 hQ7
    have heven_tel := evenStepFnLo_telescope (hasK8 := hasK8) (u := u)
      ⟨fun h => by have := hk8_cond.1 h; omega, hk8_cond.2⟩ hP2 hQ2 hP4 hQ4 hP6 hQ6 hP8 hQ8
    have hswar_u := hswar_all u hu
    rw [hgP1, hgQ1] at hswar_u
    rw [hodd_tel, heven_tel] at hswar_u
    have hshort_u := short_840M_lower (j := j0 + 2 * u) (by omega) (by omega)
      (lt_of_lt_of_le (by decide) hnode_ge_B)
      bd.P1 bd.Q1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hbdP1 hbdQ1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    dsimp only at hshort_u
    exact psi_grid_ineq_lo_from_swar (j0 := j0) (K := K) (u := u) (X0_lo := x0.1) (X0_hi := x0.2)
      (mob := mob1) hj0_ge hju_le_max2 hK1 hK1024 hu hH_ub hx0_br.1 hx0_br.2
      hmob1.1 hD_le hD_zero hnode_lt_max hnode_ge_B
      (by rw [hgwcB, hbdWcB, hglogLo]) hshort_u hswar_u

theorem walkTilesLoopLo_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {limit : ℕ} (hlim_le : limit ≤ nGrid - 1)
    (hk7_lim : hasK7 = false → limit ≤ rK7Lo)
    (hk8_lim : hasK8 = false → limit ≤ rK8Lo) :
    ∀ (fuel : ℕ) (gs gsEnd : GridStateLo),
      gs.Valid → gs.r ≤ limit → (hasK7 = true → rK7Lo ≤ gs.r) → (hasK8 = true → rK8Lo ≤ gs.r) →
      walkTilesLoopLo pctx gctx hasK7 hasK8 limit fuel gs = (true, gsEnd) →
      gsEnd.Valid ∧ gsEnd.r = limit ∧ ∀ r, gs.r ≤ r → r < limit → psiGridIneqLo r := by
  intro fuel
  induction fuel with
  | zero =>
    intro gs gsEnd hgs hstart _ _ hok
    simp only [walkTilesLoopLo, Prod.mk.injEq, decide_eq_true_eq] at hok
    obtain ⟨hge, rfl⟩ := hok
    exact ⟨hgs, by omega, fun r hr1 hr2 => by omega⟩
  | succ fuel ih =>
    intro gs gsEnd hgs hstart hk7_ge hk8_ge hok
    unfold walkTilesLoopLo at hok
    by_cases hdone : limit ≤ gs.r
    · rw [ite_eq_left hdone] at hok
      simp only [Prod.mk.injEq, true_and] at hok; subst hok
      exact ⟨hgs, by omega, fun r hr1 hr2 => by omega⟩
    · rw [ite_eq_right hdone] at hok
      cases htile : checkTileLo pctx gctx hasK7 hasK8 limit gs with
      | mk ok1 gs1 =>
        rw [htile] at hok; dsimp only at hok
        cases ok1 with
        | false => simp at hok
        | true =>
          simp only [↓reduceIte] at hok
          have ht := checkTileLo_sound hbd hp hgctx hmin_br hmax_br hlim_le hgs (by omega) ⟨hk7_lim, hk7_ge⟩ ⟨hk8_lim, hk8_ge⟩ htile
          have hrest := ih gs1 gsEnd ht.1 ht.2.2.1 (fun h => le_trans (hk7_ge h) ht.2.1.le) (fun h => le_trans (hk8_ge h) ht.2.1.le) hok
          refine ⟨hrest.1, hrest.2.1, fun r hr1 hr2 => ?_⟩
          by_cases hlt1 : r < gs1.r
          · exact ht.2.2.2 r hr1 hlt1
          · exact hrest.2.2 r (by omega) hr2

structure GridCheckpointLo where
  r : ℕ
  P2 : ℕ
  Q2 : ℕ
  P3 : ℕ
  Q3 : ℕ
  P4 : ℕ
  Q4 : ℕ
  P5 : ℕ
  Q5 : ℕ
  P6 : ℕ
  Q6 : ℕ
  P7 : ℕ
  Q7 : ℕ
  P8 : ℕ
  Q8 : ℕ
  mob : MobState

def GridCheckpointLo.Valid (cp : GridCheckpointLo) : Prop :=
  cp.r ≤ nGrid - 1 ∧
  cp.P2 = ∑ i ∈ range (pos2Lo cp.r), fk 2 i ∧ cp.Q2 = ∑ i ∈ range (pos2Lo cp.r), i * fk 2 i ∧
  cp.P3 = ∑ i ∈ range (pos3Lo cp.r), fk 3 i ∧ cp.Q3 = ∑ i ∈ range (pos3Lo cp.r), i * fk 3 i ∧
  cp.P4 = ∑ i ∈ range (pos4Lo cp.r), fk 4 i ∧ cp.Q4 = ∑ i ∈ range (pos4Lo cp.r), i * fk 4 i ∧
  cp.P5 = ∑ i ∈ range (pos5Lo cp.r), fk 5 i ∧ cp.Q5 = ∑ i ∈ range (pos5Lo cp.r), i * fk 5 i ∧
  cp.P6 = ∑ i ∈ range (pos6Lo cp.r), gk 6 i ∧ cp.Q6 = ∑ i ∈ range (pos6Lo cp.r), (4 * i) * gk 6 i ∧
  cp.P7 = ∑ i ∈ range (pos7Lo cp.r), gk 7 i ∧ cp.Q7 = ∑ i ∈ range (pos7Lo cp.r), (4 * i) * gk 7 i ∧
  cp.P8 = ∑ i ∈ range (pos8Lo cp.r), gk 8 i ∧ cp.Q8 = ∑ i ∈ range (pos8Lo cp.r), (4 * i) * gk 8 i ∧
  cp.mob.Valid roughMu

def toCheckpointLo (gs : GridStateLo) : GridCheckpointLo :=
  ⟨gs.r, gs.P2, gs.Q2, gs.P3, gs.Q3, gs.P4, gs.Q4, gs.P5, gs.Q5,
    gs.P6, gs.Q6, gs.P7, gs.Q7, gs.P8, gs.Q8, gs.mob⟩

def resumeGridStateLo (pd : PowerData) (cp : GridCheckpointLo) : GridStateLo :=
  ⟨cp.r, cp.P2, cp.Q2, cp.P3, cp.Q3, cp.P4, cp.Q4, cp.P5, cp.Q5,
    cp.P6, cp.Q6, cp.P7, cp.Q7, cp.P8, cp.Q8,
    pd.st2.advance (pos2Lo cp.r), pd.st3.advance (pos3Lo cp.r),
    pd.st4.advance (pos4Lo cp.r), pd.st5.advance (pos5Lo cp.r),
    pd.st6.advance (pos6Lo cp.r), pd.st7.advance (pos7Lo cp.r),
    pd.st8.advance (pos8Lo cp.r), cp.mob⟩

def initCpLo (pd : PowerData) : GridCheckpointLo :=
  ⟨0, pd.P2Lo, pd.Q2Lo, pd.P3Lo, pd.Q3Lo, pd.P4Lo, pd.Q4Lo, pd.P5Lo, pd.Q5Lo,
    pd.P6Lo, pd.Q6Lo, 0, 0, 0, 0, MobState.init⟩

theorem initCpLo_valid {pd : PowerData} (hpd : pd.Valid) : (initCpLo pd).Valid := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, -⟩ := hpd
  have hz7 : pos7Lo 0 = 0 := by decide
  have hz8 : pos8Lo 0 = 0 := by decide
  unfold GridCheckpointLo.Valid initCpLo; dsimp only
  exact ⟨by decide, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6,
    by simp [hz7], by simp [hz7], by simp [hz8], by simp [hz8], MobState.init_valid roughMu⟩

theorem toCheckpointLo_valid {gs : GridStateLo} (h : gs.Valid) : (toCheckpointLo gs).Valid := by
  obtain ⟨a1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := h
  exact ⟨a1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, hm⟩

theorem resumeGridStateLo_valid {pd : PowerData} (hpd : pd.Valid)
    {cp : GridCheckpointLo} (hcp : cp.Valid) : (resumeGridStateLo pd cp).Valid := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    s2, b2, bb2, l2, s3, b3, bb3, l3, s4, b4, bb4, l4, s5, b5, bb5, l5,
    s6, b6, bb6, l6, s7, b7, bb7, l7, s8, b8, bb8, l8⟩ := hpd
  obtain ⟨hrN, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8, hmob⟩ := hcp
  have hp2_ge : pd.st2.baseIdx ≤ pos2Lo cp.r := by rw [b2]; dsimp [st2Base, pos2Lo, jMin, off, r0, R, L]; omega
  have hp3_ge : pd.st3.baseIdx ≤ pos3Lo cp.r := by rw [b3]; dsimp [st3Base, pos3Lo, jMin, off, r0, R, L]; omega
  have hp4_ge : pd.st4.baseIdx ≤ pos4Lo cp.r := by rw [b4]; dsimp [st4Base, pos4Lo, jMin, off, r0, R, L]; omega
  have hp5_ge : pd.st5.baseIdx ≤ pos5Lo cp.r := by rw [b5]; dsimp [st5Base, pos5Lo, jMin, off, r0, R, L]; omega
  have hp6_ge : pd.st6.baseIdx ≤ pos6Lo cp.r := by rw [b6]; dsimp [st6Base, pos6Lo, jMin, off, r0, R, Lc]; omega
  have hp7_ge : pd.st7.baseIdx ≤ pos7Lo cp.r := by rw [b7]; dsimp [st7Base]; omega
  have hp8_ge : pd.st8.baseIdx ≤ pos8Lo cp.r := by rw [b8]; dsimp [st8Base]; omega
  have a2 := pd.st2.advance_spec s2 hp2_ge
  have a3 := pd.st3.advance_spec s3 hp3_ge
  have a4 := pd.st4.advance_spec s4 hp4_ge
  have a5 := pd.st5.advance_spec s5 hp5_ge
  have a6 := pd.st6.advance_spec s6 hp6_ge
  have a7 := pd.st7.advance_spec s7 hp7_ge
  have a8 := pd.st8.advance_spec s8 hp8_ge
  unfold GridStateLo.Valid resumeGridStateLo; dsimp only
  exact ⟨hrN, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8,
    a2.1, a2.2.2.2.1, by rw [a2.2.1, bb2], by rw [a2.2.2.1, b2, bb2, l2]; rfl,
    a3.1, a3.2.2.2.1, by rw [a3.2.1, bb3], by rw [a3.2.2.1, b3, bb3, l3]; rfl,
    a4.1, a4.2.2.2.1, by rw [a4.2.1, bb4], by rw [a4.2.2.1, b4, bb4, l4]; rfl,
    a5.1, a5.2.2.2.1, by rw [a5.2.1, bb5], by rw [a5.2.2.1, b5, bb5, l5]; rfl,
    a6.1, a6.2.2.2.1, by rw [a6.2.1, bb6], by rw [a6.2.2.1, b6, bb6, l6]; rfl,
    a7.1, a7.2.2.2.1, by rw [a7.2.1, bb7], by rw [a7.2.2.1, b7, bb7, l7]; rfl,
    a8.1, a8.2.2.2.1, by rw [a8.2.1, bb8], by rw [a8.2.2.1, b8, bb8, l8]; rfl, hmob⟩

def walkStepLo (pctx : ProfileCtx) (gctx : GridCtx) (pd : PowerData)
    (hasK7 hasK8 : Bool) (lim fuel : ℕ) (cp0 : GridCheckpointLo) : Bool × GridCheckpointLo :=
  let res := walkTilesLoopLo pctx gctx hasK7 hasK8 lim fuel (resumeGridStateLo pd cp0)
  (res.1, toCheckpointLo res.2)

theorem walkStepLo_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    {pd : PowerData} (hpd : pd.Valid)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {lim fuel : ℕ} (hlim_le : lim ≤ nGrid - 1)
    {cp0 : GridCheckpointLo} (hcp0 : cp0.Valid) (hstart : cp0.r ≤ lim)
    (hk7_lim : hasK7 = false → lim ≤ rK7Lo) (hk7_ge : hasK7 = true → rK7Lo ≤ cp0.r)
    (hk8_lim : hasK8 = false → lim ≤ rK8Lo) (hk8_ge : hasK8 = true → rK8Lo ≤ cp0.r)
    {v : Bool × GridCheckpointLo}
    (hv : v = walkStepLo pctx gctx pd hasK7 hasK8 lim fuel cp0)
    (hok : v.1 = true) :
    v.2.Valid ∧ v.2.r = lim ∧ ∀ r, cp0.r ≤ r → r < lim → psiGridIneqLo r := by
  rw [hv] at hok ⊢
  unfold walkStepLo at hok ⊢; dsimp only at hok ⊢
  have hloop : walkTilesLoopLo pctx gctx hasK7 hasK8 lim fuel (resumeGridStateLo pd cp0) =
      (true, (walkTilesLoopLo pctx gctx hasK7 hasK8 lim fuel (resumeGridStateLo pd cp0)).2) :=
    Prod.ext hok rfl
  have hres := walkTilesLoopLo_sound hbd hp hgctx hmin_br hmax_br hlim_le hk7_lim hk8_lim fuel _ _
    (resumeGridStateLo_valid hpd hcp0) hstart hk7_ge hk8_ge hloop
  exact ⟨toCheckpointLo_valid hres.1, hres.2.1, hres.2.2⟩

end M847f.PipelineWalk
end

