import Conjectures.Cuts.Taskbfd05d31f16b427f2832968b.Carriedac47ff30P02

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec1Ctx, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec1Ctx, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec1
open Mac47.Const Mac47.Pipeline

def seqVal {α β : Type} (_ : α) (b : β) : β := b

theorem dropSeq {α β : Type} {a : α} {b v : β} (h : v = seqVal a b) : v = b := h

abbrev V {α : Type} (x : α) := {v // v = x}

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedSieveCtx : {v : Mac47.SievePipeline.SieveCtx // v = mkSieveCtx} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedMask48 : {v : ℕ // v = mask48Of cachedSieveCtx.val.ones96} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedCoarse1Ctx : {v : Coarse1Ctx // v = mkCoarse1Ctx} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedProfileCtx : {v : Mac47.ProfileCtxMod.ProfileCtx // v = mkProfileCtx} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedCm1 : {v : List ℕ // v = Mac47.Stage1.compactMasks Mac47.BaseSieve.compactMask 1 96 15 15} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedSp1 : {v : List ℕ // v = spreadMasks 1 24 15 15} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedCm2 : {v : List ℕ // v = Mac47.Stage1.compactMasks Mac47.BaseSieve.compactMask 2 96 15 15} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedSp2 : {v : List ℕ // v = spreadMasks 2 24 15 15} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedCm4 : {v : List ℕ // v = Mac47.Stage1.compactMasks Mac47.BaseSieve.compactMask 4 96 15 15} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedSp4 : {v : List ℕ // v = spreadMasks 4 24 15 15} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedCm12 : {v : List ℕ // v = Mac47.Stage1.compactMasks Mac47.BaseSieve.compactMask 12 96 15 15} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def cachedSp12 : {v : List ℕ // v = spreadMasks 12 24 15 15} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl


abbrev srf (wf : ℕ) (cm : List ℕ) (wc : Bool) (fl sr n : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  Mac47.Stage1.sieveRangeFuel wf 1 R 8192
    (sieveRow96Tight cachedSieveCtx.val wf 1 cm cachedSieveCtx.val.cm384
      cachedCoarse1Ctx.val.guardC cachedCoarse1Ctx.val.onesC) wc fl sr n

abbrev s1t (fl sr n : ℕ) := srf 1 cachedCm1.val true fl sr n
abbrev s1f (fl sr n : ℕ) := srf 1 cachedCm1.val false fl sr n
abbrev s2f (fl sr n : ℕ) := srf 2 cachedCm2.val false fl sr n
abbrev s4f (fl sr n : ℕ) := srf 4 cachedCm4.val false fl sr n
abbrev s12f (fl sr n : ℕ) := srf 12 cachedCm12.val false fl sr n

abbrev m1t (a b : Bool × ℕ × ℕ × ℕ × ℕ) (n1 : ℕ) := mergeSieveResT 1 1 a b n1 true
abbrev m1f (a b : Bool × ℕ × ℕ × ℕ × ℕ) (n1 : ℕ) := mergeSieveResT 1 1 a b n1 false
abbrev m2f (a b : Bool × ℕ × ℕ × ℕ × ℕ) (n1 : ℕ) := mergeSieveResT 2 1 a b n1 false
abbrev m4f (a b : Bool × ℕ × ℕ × ℕ × ℕ) (n1 : ℕ) := mergeSieveResT 4 1 a b n1 false
abbrev m12f (a b : Bool × ℕ × ℕ × ℕ × ℕ) (n1 : ℕ) := mergeSieveResT 12 1 a b n1 false

abbrev fc (k j0 m : ℕ) : ℕ × ℕ × ℕ :=
  sieveFullChunk cachedSieveCtx.val cachedMask48.val cachedCm12.val k j0 m

abbrev ft (k fullCnt : ℕ) : Bool × ℕ × ℕ × ℕ :=
  sieveTailRow cachedSieveCtx.val cachedCm12.val k fullCnt

abbrev a3 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

abbrev fr (a : ℕ × ℕ × ℕ) (t : Bool × ℕ × ℕ × ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  (true, a.1 + t.2.1, 0, a.2.1 + t.2.2.1, a.2.2 + t.2.2.2)

def directSliceOff (ctx : Mac47.SievePipeline.SieveCtx) (lo w off : ℕ) : ℕ :=
  live48Slice96 ctx (lo + off)
    (Mac47.BaseSieve.min96 ctx.guard96 ctx.ones96
      (w - Mac47.BaseSieve.min96 ctx.guard96 ctx.ones96 w off) ctx.val48)

def slicesDirectGo (ctx : Mac47.SievePipeline.SieveCtx) (lo w j0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    slicesDirectGo ctx lo w j0 m + directSliceOff ctx lo w (ctx.ones96 * (48 * (j0 + m)))

def sieveDirectChunk (ctx : Mac47.SievePipeline.SieveCtx) (cm12 : List ℕ) (k j0 m : ℕ) : ℕ × ℕ × ℕ :=
  let (lo, w) := rowLoW ctx k
  let cnt := slicesDirectGo ctx lo w j0 m
  let b96 := ((1 : ℕ) <<< 96) - 1
  let pq := cnt % (b96 * b96)
  let fine := Mac47.BaseSieve.compactLoop 12 96 15 0 cm12 cnt
  (fine, pq % b96, pq / b96)

def checkRowWLe (ctx : Mac47.SievePipeline.SieveCtx) (k m : ℕ) : Bool :=
  let (_, w) := rowLoW ctx k
  ((ctx.guard96 + ctx.ones96 * (48 * m) - w) &&& ctx.guard96 == ctx.guard96)

abbrev sdc (k j0 m : ℕ) : ℕ × ℕ × ℕ :=
  sieveDirectChunk cachedSieveCtx.val cachedCm12.val k j0 m

def splitUnp (wf rowLen n w : ℕ) : ℕ × ℕ :=
  let half := n / 2
  let sh := wf * rowLen * half
  let hi := w >>> sh
  (w - (hi <<< sh), hi)



-- ==================== Exec1 Verification Theorems (grouped at end to prevent Environment snapshot fragmentation) ====================

theorem cachedSieveCtx_valid : SieveCtxValid cachedSieveCtx.val := by
  rw [cachedSieveCtx.property]; exact mkSieveCtx_valid

theorem cachedSieveCtx_cmC1 :
    cachedSieveCtx.val.cm384 = Mac47.Stage1.compactMasks Mac47.BaseSieve.compactMask 1 384 13 13 :=
  cachedSieveCtx_valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem cachedMask48_eq : cachedMask48.val = word (2 ^ 96) R (fun _ => 2 ^ 48 - 1) := by
  rw [cachedMask48.property]; exact mask48Of_eq cachedSieveCtx_valid.2.2.1

theorem cachedCoarse1Ctx_valid : cachedCoarse1Ctx.val.Valid := by
  rw [cachedCoarse1Ctx.property]; exact mkCoarse1Ctx_valid

theorem cachedProfileCtx_valid : cachedProfileCtx.val.Valid := by
  rw [cachedProfileCtx.property]; exact mkProfileCtx_valid


theorem S1t {fl sr n : ℕ} (h : {v // v = s1t fl sr n})
    (hlim : sr + n ≤ nRows := by decide) (hok : h.val.1 = true := by rfl) :
    SieveSegValidT 1 1 true sr n h.val :=
  sieveRangeT_segValid cachedSieveCtx.val cachedSieveCtx_valid (by decide) (by decide) (by decide) (by decide)
    cachedCm1.property cachedSieveCtx_cmC1 cachedCoarse1Ctx_valid.1 cachedCoarse1Ctx_valid.2.1 true fl sr n _ hlim h.property hok

theorem S1f {fl sr n : ℕ} (h : {v // v = s1f fl sr n})
    (hlim : sr + n ≤ nRows := by decide) (hok : h.val.1 = true := by rfl) :
    SieveSegValidT 1 1 false sr n h.val :=
  sieveRangeT_segValid cachedSieveCtx.val cachedSieveCtx_valid (by decide) (by decide) (by decide) (by decide)
    cachedCm1.property cachedSieveCtx_cmC1 cachedCoarse1Ctx_valid.1 cachedCoarse1Ctx_valid.2.1 false fl sr n _ hlim h.property hok

theorem S2f {fl sr n : ℕ} (h : {v // v = s2f fl sr n})
    (hlim : sr + n ≤ nRows := by decide) (hok : h.val.1 = true := by rfl) :
    SieveSegValidT 2 1 false sr n h.val :=
  sieveRangeT_segValid cachedSieveCtx.val cachedSieveCtx_valid (by decide) (by decide) (by decide) (by decide)
    cachedCm2.property cachedSieveCtx_cmC1 cachedCoarse1Ctx_valid.1 cachedCoarse1Ctx_valid.2.1 false fl sr n _ hlim h.property hok

theorem S4f {fl sr n : ℕ} (h : {v // v = s4f fl sr n})
    (hlim : sr + n ≤ nRows := by decide) (hok : h.val.1 = true := by rfl) :
    SieveSegValidT 4 1 false sr n h.val :=
  sieveRangeT_segValid cachedSieveCtx.val cachedSieveCtx_valid (by decide) (by decide) (by decide) (by decide)
    cachedCm4.property cachedSieveCtx_cmC1 cachedCoarse1Ctx_valid.1 cachedCoarse1Ctx_valid.2.1 false fl sr n _ hlim h.property hok

theorem S12f {fl sr n : ℕ} (h : {v // v = s12f fl sr n})
    (hlim : sr + n ≤ nRows := by decide) (hok : h.val.1 = true := by rfl) :
    SieveSegValidT 12 1 false sr n h.val :=
  sieveRangeT_segValid cachedSieveCtx.val cachedSieveCtx_valid (by decide) (by decide) (by decide) (by decide)
    cachedCm12.property cachedSieveCtx_cmC1 cachedCoarse1Ctx_valid.1 cachedCoarse1Ctx_valid.2.1 false fl sr n _ hlim h.property hok

theorem M {wf : ℕ} {wc : Bool} {sr n1 sr2 n2 tot : ℕ} {r1 r2 : Bool × ℕ × ℕ × ℕ × ℕ}
    (h1 : SieveSegValidT wf 1 wc sr n1 r1) (h2 : SieveSegValidT wf 1 wc sr2 n2 r2)
    (hs : sr + n1 = sr2 := by rfl) (ht : n1 + n2 = tot := by rfl) :
    SieveSegValidT wf 1 wc sr tot (mergeSieveResT wf 1 r1 r2 n1 wc) :=
  mergeSieveResT_valid_eq hs ht h1 h2

theorem F {k j0 m j1 : ℕ} (h : {v // v = fc k j0 m})
    (hj : j0 + m = j1 := by rfl)
    (hk : k < nRows := by decide) (hjm : j0 + m ≤ 32 := by decide) :
    RowSliceValid k j0 j1 h.val := by
  subst hj; rw [h.property]; exact sieveFullChunk_spec cachedSieveCtx.val cachedSieveCtx_valid
    cachedMask48_eq cachedCm12.property hk hjm

theorem T {k fullCnt : ℕ} (h : {v // v = ft k fullCnt})
    (hk : k < nRows := by decide) (hfc : fullCnt ≤ 30 := by decide) (hok : h.val.1 = true := by rfl) :
    RowTailValid k fullCnt h.val :=
  sieveTailRow_spec cachedSieveCtx.val cachedSieveCtx_valid cachedCm12.property hk hfc h.property hok

theorem A {k j0 j1 j2 : ℕ} {v1 v2 : ℕ × ℕ × ℕ}
    (h1 : RowSliceValid k j0 j1 v1) (h2 : RowSliceValid k j1 j2 v2) :
    RowSliceValid k j0 j2 (a3 v1 v2) := rowSlice_add h1 h2

theorem RF {k fullCnt : ℕ} {a : ℕ × ℕ × ℕ} {t : Bool × ℕ × ℕ × ℕ}
    (ha : RowSliceValid k 0 fullCnt a) (ht : RowTailValid k fullCnt t)
    (hk : k < nRows := by decide) (hfc : fullCnt ≤ 30 := by decide) :
    SieveSegValidT 12 1 false k 1 (fr a t) :=
  rowSlice_finish cachedSieveCtx.val cachedSieveCtx_valid hk hfc ha ht

def DirSliceValid (k j0 j1 : ℕ) (v : ℕ × ℕ × ℕ) : Prop :=
  let c : ℕ → ℕ := fun t =>
    ((Finset.Ico (rowLoFn k t + min (rowWFn k t) (48 * j0))
      (rowLoFn k t + min (rowWFn k t) (48 * j1))).filter (fun n => n.Coprime wheel)).card
  j0 ≤ j1 ∧ j1 ≤ 32 ∧
  v.1 = word (2 ^ 12) R c ∧
  v.2.1 = ∑ t ∈ Finset.range R, c t ∧
  v.2.2 = ∑ t ∈ Finset.range R, t * c t

theorem directSliceOff_spec (ctx : Mac47.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    (loFn wFn : ℕ → ℕ)
    (hlo_bd : ∀ t < R, loFn t + 1536 < 18000000000)
    (hw_lt95 : ∀ t < R, wFn t < 2 ^ 95)
    {j : ℕ} (hj : j ≤ 32) :
    directSliceOff ctx (word (2 ^ 96) R loFn) (word (2 ^ 96) R wFn)
        (ctx.ones96 * (48 * j)) =
      word (2 ^ 96) R (fun t =>
        ((Finset.Ico (loFn t + 48 * j)
          (loFn t + 48 * j + min (wFn t - min (wFn t) (48 * j)) 48)).filter
          (fun n => n.Coprime wheel)).card) := by
  have hones := hctx.2.2.1
  have hguard := hctx.2.2.2.1
  have hv48 := hctx.2.2.2.2.2.2.2.1
  unfold directSliceOff
  have hoff_eq : ctx.ones96 * (48 * j) = word (2 ^ 96) R (fun _ => 48 * j) := by
    rw [hones, Mac47.BaseSieve.word_mul_right]
    apply Mac47.BaseSieve.word_congr; intro _ _; exact Nat.one_mul _
  have h48j_lt : ∀ _ < R, (fun _ => 48 * j) 0 < 2 ^ 95 := fun _ _ =>
    lt_of_le_of_lt (Nat.mul_le_mul_left 48 hj) (by decide)
  have hmin1 : Mac47.BaseSieve.min96 ctx.guard96 ctx.ones96
      (word (2 ^ 96) R wFn) (word (2 ^ 96) R (fun _ => 48 * j)) =
      word (2 ^ 96) R (fun t => min (wFn t) (48 * j)) := by
    rw [hguard, hones]
    exact Mac47.BaseSieve.min96_spec wFn (fun _ => 48 * j) hw_lt95 h48j_lt
  let remFn : ℕ → ℕ := fun t => wFn t - min (wFn t) (48 * j)
  have hrem : word (2 ^ 96) R wFn - word (2 ^ 96) R (fun t => min (wFn t) (48 * j)) =
      word (2 ^ 96) R remFn :=
    Mac47.Stage1.word_sub (2 ^ 96) R wFn (fun t => min (wFn t) (48 * j))
      (fun _ _ => Nat.min_le_left _ _)
  have hrem_lt95 : ∀ t < R, remFn t < 2 ^ 95 := fun t ht =>
    lt_of_le_of_lt (Nat.sub_le _ _) (hw_lt95 t ht)
  have hwj : Mac47.BaseSieve.min96 ctx.guard96 ctx.ones96
      (word (2 ^ 96) R remFn) ctx.val48 = word (2 ^ 96) R (fun t => min (remFn t) 48) := by
    rw [hguard, hones, hv48]
    exact Mac47.BaseSieve.min96_spec remFn (fun _ => 48) hrem_lt95 (fun _ _ => by decide)
  have hlo_off : word (2 ^ 96) R loFn + word (2 ^ 96) R (fun _ => 48 * j) =
      word (2 ^ 96) R (fun t => loFn t + 48 * j) :=
    Mac47.Stage1.word_add (2 ^ 96) R loFn (fun _ => 48 * j)
  rw [hoff_eq, hmin1, hrem, hwj, hlo_off]
  exact live48Slice96_spec ctx hctx (fun t => loFn t + 48 * j) (fun t => min (remFn t) 48)
    (fun t ht => by have := hlo_bd t ht; omega) (fun _ _ => Nat.min_le_right _ _)

theorem slicesDirectGo_spec (ctx : Mac47.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    (loFn wFn : ℕ → ℕ)
    (hlo_bd : ∀ t < R, loFn t + 1536 < 18000000000)
    (hw_lt95 : ∀ t < R, wFn t < 2 ^ 95)
    {j0 m : ℕ} (hjm : j0 + m ≤ 32) :
    slicesDirectGo ctx (word (2 ^ 96) R loFn) (word (2 ^ 96) R wFn) j0 m =
      word (2 ^ 96) R (fun t =>
        ((Finset.Ico (loFn t + min (wFn t) (48 * j0))
          (loFn t + min (wFn t) (48 * (j0 + m)))).filter (fun n => n.Coprime wheel)).card) := by
  induction m with
  | zero => simp [slicesDirectGo, word]
  | succ m ih =>
    unfold slicesDirectGo
    have hj0m : j0 + m ≤ 32 := by omega
    rw [ih hj0m, directSliceOff_spec ctx hctx loFn wFn hlo_bd hw_lt95 hj0m, Mac47.Stage1.word_add]
    apply Mac47.BaseSieve.word_congr; intro t _
    set wj : ℕ := min (wFn t - min (wFn t) (48 * (j0 + m))) 48
    by_cases hle : wFn t ≤ 48 * (j0 + m)
    · have hw0 : wj = 0 := by dsimp [wj]; omega
      have hm1 : min (wFn t) (48 * (j0 + m)) = wFn t := Nat.min_eq_left hle
      have hm2 : min (wFn t) (48 * (j0 + (m + 1))) = wFn t := Nat.min_eq_left (by omega)
      rw [hw0, Nat.add_zero, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.add_zero, hm1, hm2]
    · have hm1 : min (wFn t) (48 * (j0 + m)) = 48 * (j0 + m) := Nat.min_eq_right (by omega)
      have hadd := Mac47.SievePipeline.card_Ico_rough_add
        (loFn t + min (wFn t) (48 * j0))
        (48 * (j0 + m) - min (wFn t) (48 * j0)) wj
      have e1 : loFn t + min (wFn t) (48 * j0) +
          (48 * (j0 + m) - min (wFn t) (48 * j0)) = loFn t + 48 * (j0 + m) := by omega
      have e2 : loFn t + min (wFn t) (48 * j0) +
          (48 * (j0 + m) - min (wFn t) (48 * j0) + wj) =
          loFn t + min (wFn t) (48 * (j0 + (m + 1))) := by dsimp [wj]; omega
      rw [e1, e2] at hadd
      rw [hm1]; exact hadd.symm

theorem sieveDirectChunk_spec (ctx : Mac47.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {cm12 : List ℕ} (hcm12 : cm12 = Mac47.Stage1.compactMasks Mac47.BaseSieve.compactMask 12 96 15 15)
    {k j0 m : ℕ} (hk : k < nRows) (hjm : j0 + m ≤ 32)
    {v : ℕ × ℕ × ℕ} (hv : v = sieveDirectChunk ctx cm12 k j0 m) : DirSliceValid k j0 (j0 + m) v := by
  let c : ℕ → ℕ := fun t =>
    ((Finset.Ico (rowLoFn k t + min (rowWFn k t) (48 * j0))
      (rowLoFn k t + min (rowWFn k t) (48 * (j0 + m)))).filter (fun n => n.Coprime wheel)).card
  have hc_le : ∀ t < R, c t ≤ 1536 := fun t _ => by
    dsimp only [c]
    calc ((Finset.Ico _ _).filter _).card ≤ (Finset.Ico _ _).card := Finset.card_filter_le _ _
      _ = min (rowWFn k t) (48 * (j0 + m)) - min (rowWFn k t) (48 * j0) := by
          rw [Nat.card_Ico, Nat.add_sub_add_left]
      _ ≤ 48 * (j0 + m) := le_trans (Nat.sub_le _ _) (Nat.min_le_right _ _)
      _ ≤ 1536 := le_trans (Nat.mul_le_mul_left 48 hjm) (by decide)
  have hc_lt12 : ∀ t < R, c t < 2 ^ 12 := fun t ht => lt_of_le_of_lt (hc_le t ht) (by decide)
  have hcomp := Mac47.Stage1.compactLoop_spec Mac47.BaseSieve.compactMask Mac47.BaseSieve.compactLoop
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (fun hWout' hW' hk' f' hf' => Mac47.BaseSieve.compactStep_spec hWout' hW' hk' f' hf')
    (Wout := 12) (W := 96) (D := 15) (by decide) (by decide) c hc_lt12
  rw [show (2 : ℕ) ^ 15 = R by decide] at hcomp
  have hPQ := Mac47.Stage1.exactPQ96_row (fun hb f hP hQ => exactPQ_any hb f hP hQ) c hc_le
  dsimp only at hPQ
  obtain ⟨hlw, hlo_bd, hw_lt95, _⟩ := rowLoW_spec ctx hctx hk
  have hcnt := slicesDirectGo_spec ctx hctx (rowLoFn k) (rowWFn k) hlo_bd hw_lt95 hjm
  rw [hv]; unfold sieveDirectChunk
  rw [hlw]; dsimp only
  refine ⟨Nat.le_add_right j0 m, hjm, ?_, ?_, ?_⟩
  · dsimp only; rw [hcm12, hcnt]; exact hcomp
  · dsimp only; rw [hcnt]; simpa only [Nat.one_shiftLeft] using hPQ.1
  · dsimp only; rw [hcnt]; simpa only [Nat.one_shiftLeft] using hPQ.2

theorem dirSlice_add {k j0 j1 j2 : ℕ} {v1 v2 : ℕ × ℕ × ℕ}
    (h1 : DirSliceValid k j0 j1 v1) (h2 : DirSliceValid k j1 j2 v2) :
    DirSliceValid k j0 j2 (a3 v1 v2) := by
  have h01 : j0 ≤ j1 := h1.1
  have h12 : j1 ≤ j2 := h2.1
  have hadd_pt : ∀ t,
      ((Finset.Ico (rowLoFn k t + min (rowWFn k t) (48 * j0)) (rowLoFn k t + min (rowWFn k t) (48 * j1))).filter (fun n => n.Coprime wheel)).card +
      ((Finset.Ico (rowLoFn k t + min (rowWFn k t) (48 * j1)) (rowLoFn k t + min (rowWFn k t) (48 * j2))).filter (fun n => n.Coprime wheel)).card =
      ((Finset.Ico (rowLoFn k t + min (rowWFn k t) (48 * j0)) (rowLoFn k t + min (rowWFn k t) (48 * j2))).filter (fun n => n.Coprime wheel)).card := by
    intro t
    have hm01 : min (rowWFn k t) (48 * j0) ≤ min (rowWFn k t) (48 * j1) :=
      min_le_min_left _ (Nat.mul_le_mul_left 48 h01)
    have hm12 : min (rowWFn k t) (48 * j1) ≤ min (rowWFn k t) (48 * j2) :=
      min_le_min_left _ (Nat.mul_le_mul_left 48 h12)
    have h := Mac47.SievePipeline.card_Ico_rough_add
      (rowLoFn k t + min (rowWFn k t) (48 * j0))
      (min (rowWFn k t) (48 * j1) - min (rowWFn k t) (48 * j0))
      (min (rowWFn k t) (48 * j2) - min (rowWFn k t) (48 * j1))
    have e1 : rowLoFn k t + min (rowWFn k t) (48 * j0) +
        (min (rowWFn k t) (48 * j1) - min (rowWFn k t) (48 * j0)) = rowLoFn k t + min (rowWFn k t) (48 * j1) := by
      rw [Nat.add_assoc, Nat.add_sub_of_le hm01]
    have e3 : rowLoFn k t + min (rowWFn k t) (48 * j1) +
        (min (rowWFn k t) (48 * j2) - min (rowWFn k t) (48 * j1)) = rowLoFn k t + min (rowWFn k t) (48 * j2) := by
      rw [Nat.add_assoc, Nat.add_sub_of_le hm12]
    have e2 : rowLoFn k t + min (rowWFn k t) (48 * j0) +
        (min (rowWFn k t) (48 * j1) - min (rowWFn k t) (48 * j0) +
          (min (rowWFn k t) (48 * j2) - min (rowWFn k t) (48 * j1))) = rowLoFn k t + min (rowWFn k t) (48 * j2) := by
      rw [← Nat.add_assoc, e1, e3]
    rw [e1, e2, e3] at h; exact h.symm
  obtain ⟨_, _, hf1, hp1, hq1⟩ := h1
  obtain ⟨_, h232, hf2, hp2, hq2⟩ := h2
  refine ⟨le_trans h01 h12, h232, ?_, ?_, ?_⟩
  · dsimp only [a3]; rw [hf1, hf2, Mac47.Stage1.word_add]
    exact Mac47.BaseSieve.word_congr (fun t _ => hadd_pt t)
  · dsimp only [a3]; rw [hp1, hp2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => hadd_pt t)
  · dsimp only [a3]; rw [hq1, hq2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => by rw [← Nat.mul_add, hadd_pt t])

theorem dirSlice_finish (ctx : Mac47.SievePipeline.SieveCtx) (hctx : SieveCtxValid ctx)
    {k m : ℕ} (hk : k < nRows) (hm : m ≤ 32)
    (hchk : checkRowWLe ctx k m = true) {v : ℕ × ℕ × ℕ} (hv : DirSliceValid k 0 m v) :
    SieveSegValidT 12 1 false k 1 (true, v.1, 0, v.2.1, v.2.2) := by
  obtain ⟨hlw, _, hw_lt95, hfk_eq⟩ := rowLoW_spec ctx hctx hk
  unfold checkRowWLe at hchk; rw [hlw] at hchk; dsimp only at hchk
  rw [beq_iff_eq, hctx.2.2.2.1, hctx.2.2.1] at hchk
  have hmul : word (2 ^ 96) R (fun _ => 1) * (48 * m) = word (2 ^ 96) R (fun _ => 48 * m) := by
    rw [Mac47.BaseSieve.word_mul_right]; apply Mac47.BaseSieve.word_congr; intro _ _; exact Nat.one_mul _
  rw [hmul] at hchk
  have h48m_lt : ∀ _ < R, (fun _ => 48 * m) 0 < 2 ^ 95 := fun _ _ =>
    lt_of_le_of_lt (Nat.mul_le_mul_left 48 hm) (by decide)
  have hwle := Mac47.PackedRank.all_le 95 R (2 ^ 96) rfl (rowWFn k) (fun _ => 48 * m) hw_lt95 h48m_lt hchk
  obtain ⟨_, _, hf, hp, hq⟩ := hv
  have hpt : ∀ t < R,
      ((Finset.Ico (rowLoFn k t + min (rowWFn k t) (48 * 0))
        (rowLoFn k t + min (rowWFn k t) (48 * m))).filter (fun n => n.Coprime wheel)).card =
      fk 1 (k * R + t) := fun t ht => by
    rw [Nat.mul_zero, Nat.min_zero, Nat.add_zero, Nat.min_eq_left (hwle t ht), hfk_eq t ht]
  have hle1536 : ∀ t < R, fk 1 (k * R + t) ≤ 1536 := fun t ht => by
    rw [← hfk_eq t ht]
    calc ((Finset.Ico _ _).filter _).card ≤ (Finset.Ico _ _).card := Finset.card_filter_le _ _
      _ = rowWFn k t := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      _ ≤ 48 * m := hwle t ht
      _ ≤ 1536 := le_trans (Nat.mul_le_mul_left 48 hm) (by decide)
  refine ⟨rfl, ?_, (fun h => by cases h), ?_, ?_, ?_, (fun h => by cases h), ?_⟩
  · dsimp only; rw [Nat.one_mul, hf]; exact Mac47.BaseSieve.word_congr hpt
  · dsimp only; rw [Nat.one_mul, hp]; exact Finset.sum_congr rfl (fun t ht => hpt t (Finset.mem_range.mp ht))
  · dsimp only; rw [Nat.one_mul, hq]; exact Finset.sum_congr rfl (fun t ht => congrArg (t * ·) (hpt t (Finset.mem_range.mp ht)))
  · intro i hi; rw [Nat.one_mul] at hi; exact lt_of_le_of_lt (hle1536 i hi) (by decide)
  · intro i hi; rw [Nat.one_mul] at hi; exact hle1536 i hi

theorem SD {k j0 m j1 : ℕ} (h : {v // v = sdc k j0 m})
    (hj : j0 + m = j1 := by rfl)
    (hk : k < nRows := by decide) (hjm : j0 + m ≤ 32 := by decide) :
    DirSliceValid k j0 j1 h.val := by
  subst hj; exact sieveDirectChunk_spec cachedSieveCtx.val cachedSieveCtx_valid cachedCm12.property hk hjm h.property

theorem DF {k m : ℕ} (hchk : checkRowWLe cachedSieveCtx.val k m = true)
    {v : ℕ × ℕ × ℕ} (hv : DirSliceValid k 0 m v)
    (hk : k < nRows := by decide) (hm : m ≤ 32 := by decide) :
    SieveSegValidT 12 1 false k 1 (true, v.1, 0, v.2.1, v.2.2) :=
  dirSlice_finish cachedSieveCtx.val cachedSieveCtx_valid hk hm hchk hv

theorem unp_comb {wf Wout D rowLen : ℕ} {sp : List ℕ} {fuel fuel1 n half rem w u1 u2 : ℕ}
    {p : ℕ × ℕ} (hp : p = splitUnp wf rowLen n w)
    (h1 : u1 = unpackRowsFuel wf Wout D rowLen sp fuel half p.1)
    (h2 : u2 = unpackRowsFuel wf Wout D rowLen sp fuel rem p.2)
    (hn : 2 ≤ n := by decide) (hf : fuel + 1 = fuel1 := by rfl)
    (hhlf : n / 2 = half := by rfl) (hrem : n - half = rem := by rfl) :
    u1 + (u2 <<< (Wout * rowLen * half)) = unpackRowsFuel wf Wout D rowLen sp fuel1 n w := by
  subst hf; subst hhlf; subst hrem
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [h1, h2, hp]; rfl


end Mac47.Exec1
end
