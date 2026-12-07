import Conjectures.Cuts.Taskf76b5d2597727a3b925b510d.Carriedac47ff30P22

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4c, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4c, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


namespace F4Pref

theorem truncLow24S_word_eq {N n : ℕ} (hn : n ≤ N) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ 24) :
    truncLow24S n (word (2 ^ 24) N f) = word (2 ^ 24) n f := by
  rw [truncLow24S_eq_mod, show N = n + (N - n) by omega]
  exact (Mac47.ProfileCtxMod.word_mod_split (w := 24) (l := n) (h := N - n) f (fun i hi => hf i (by omega))).1

theorem mkMask24_48_mul_lt (M0 : ℕ) : mkMask24_48 M0 * 2 ^ 24 < 2 ^ (48 * M0) := by
  rw [mkMask24_48_eq]
  induction M0 with
  | zero => simp [word]
  | succ n ih =>
    unfold word at ih ⊢
    rw [Finset.sum_range_succ, Nat.add_mul]
    have hpow : (2 ^ 48 : ℕ) ^ n = 2 ^ (48 * n) := by rw [← Nat.pow_mul]
    rw [hpow, show 48 * (n + 1) = 48 * n + 48 by omega, Nat.pow_add]
    have h1 : (2 ^ 24 - 1) * 2 ^ (48 * n) * 2 ^ 24 = (2 ^ 24 - 1) * 2 ^ 24 * 2 ^ (48 * n) := by ring
    have h2 : (2 ^ 24 - 1) * 2 ^ 24 + 1 ≤ 2 ^ 48 := by decide
    have h3 : ((2 ^ 24 - 1) * 2 ^ 24 + 1) * 2 ^ (48 * n) ≤ 2 ^ 48 * 2 ^ (48 * n) := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [h1]; linarith [Nat.mul_comm (2 ^ (48 * n)) (2 ^ 48)]

theorem land_truncLow24S_eq {M0 : ℕ} (w : ℕ) :
    (w &&& mkMask24_48 M0) = (truncLow24S (2 * M0) w &&& mkMask24_48 M0) ∧
    ((w >>> 24) &&& mkMask24_48 M0) = (((truncLow24S (2 * M0) w) >>> 24) &&& mkMask24_48 M0) := by
  have hm := mkMask24_48_mul_lt M0
  have htr : truncLow24S (2 * M0) w = w % 2 ^ (48 * M0) := by
    rw [truncLow24S_eq_mod, Nat.one_shiftLeft, show 24 * (2 * M0) = 48 * M0 by omega]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [htr, Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < 48 * M0
    · simp [hi]
    · have hle : 2 ^ (48 * M0) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hmlt : mkMask24_48 M0 < 2 ^ i := by
        have h1 : mkMask24_48 M0 ≤ mkMask24_48 M0 * 2 ^ 24 := Nat.le_mul_of_pos_right _ (by decide)
        omega
      simp [Nat.testBit_lt_two_pow hmlt]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [htr, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases hi : 24 + i < 48 * M0
    · simp [hi]
    · have hle : 2 ^ (48 * M0) ≤ 2 ^ (24 + i) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmlt : mkMask24_48 M0 < 2 ^ i := by
        have hpow : 2 ^ (24 + i) = 2 ^ i * 2 ^ 24 := by rw [Nat.add_comm, Nat.pow_add]
        have hlt2 : mkMask24_48 M0 * 2 ^ 24 < 2 ^ i * 2 ^ 24 := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt2
      simp [Nat.testBit_lt_two_pow hmlt]

theorem sumEvenOdd48_trunc {M0 : ℕ} (ws : List ℕ) :
    sumEvenOdd48 (mkMask24_48 M0) ws = sumEvenOdd48 (mkMask24_48 M0) (ws.map (truncLow24S (2 * M0))) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, sumEvenOdd48, ih]
    have h := land_truncLow24S_eq (M0 := M0) w
    rw [h.1, h.2]

theorem add24SafeList_trunc {M0 : ℕ} (ws : List ℕ) :
    add24SafeList (mkMask24_48 M0) ws = add24SafeList (mkMask24_48 M0) (ws.map (truncLow24S (2 * M0))) := by
  unfold add24SafeList; rw [sumEvenOdd48_trunc]

theorem sumEvenOdd48_append (m : ℕ) (xs ys : List ℕ) :
    sumEvenOdd48 m (xs ++ ys) =
      ((sumEvenOdd48 m xs).1 + (sumEvenOdd48 m ys).1,
       (sumEvenOdd48 m xs).2 + (sumEvenOdd48 m ys).2) := by
  induction xs with
  | nil => simp [sumEvenOdd48]
  | cons x xs ih =>
    simp only [List.cons_append, sumEvenOdd48, ih]
    exact Prod.ext (by omega) (by omega)

def mulLowPref (n wA wB : ℕ) : ℕ :=
  truncLow24S n wA * truncLow24S n wB

theorem truncLow24S_mulLowPref (n L0 wA wB : ℕ) (hn : n ≤ L0) :
    truncLow24S n (mulLowPref n wA wB) = truncLow24S n (mulLowN L0 wA wB) := by
  unfold mulLowPref mulLowN
  simp only [truncLow24S_eq_mod, Nat.one_shiftLeft]
  have hdvd : 2 ^ (24 * n) ∣ 2 ^ (24 * L0) := Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left 24 hn)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact (Nat.mul_mod wA wB (2 ^ (24 * n))).symm

def sumEvenOdd48Bind (m24 acc1 acc2 : ℕ) : List ℕ → ℕ × ℕ
  | [] => (acc1, acc2)
  | w :: ws =>
    bindNat w fun wv =>
    bindNat (acc1 + (wv &&& m24)) fun a1 =>
    bindNat (acc2 + ((wv >>> 24) &&& m24)) fun a2 =>
    sumEvenOdd48Bind m24 a1 a2 ws

theorem sumEvenOdd48Bind_eq (m24 : ℕ) (ws : List ℕ) (a1 a2 : ℕ) :
    sumEvenOdd48Bind m24 a1 a2 ws =
      (a1 + (sumEvenOdd48 m24 ws).1, a2 + (sumEvenOdd48 m24 ws).2) := by
  induction ws generalizing a1 a2 with
  | nil => simp [sumEvenOdd48Bind, sumEvenOdd48]
  | cons w ws ih =>
    simp only [sumEvenOdd48Bind, sumEvenOdd48, bindNat_eq]
    rw [ih]; exact Prod.ext (by omega) (by omega)

def mul24SafePref (M0 m24 wA wB : ℕ) : Bool × ℕ :=
  bindNat (wA &&& m24) fun ae =>
  bindNat ((wA >>> 24) &&& m24) fun ao =>
  bindNat (wB &&& m24) fun be =>
  bindNat ((wB >>> 24) &&& m24) fun bo =>
  bindNat (ae * be + ((ao * bo) <<< 48)) fun ev =>
  bindNat (ae * bo + ao * be) fun od =>
  let sh := 48 * M0
  let hiMask := m24 <<< 24
  bindNat (ev - ((ev >>> sh) <<< sh)) fun evLo =>
  bindNat (od - ((od >>> sh) <<< sh)) fun odLo =>
  if (evLo &&& hiMask) == 0 && (odLo &&& hiMask) == 0 then
    (true, evLo + (odLo <<< 24))
  else (false, 0)

theorem mul24SafePref_spec_sub {L0 M0 : ℕ} (hM0 : 0 < M0) (hMle : 2 * M0 ≤ L0)
    {f g : ℕ → ℕ} {a b wA wB lo : ℕ}
    (hA : Chunk24 L0 f a wA) (hB : Chunk24 L0 g b wB)
    (hbd48 : ∀ k < 2 * L0, hsub f g L0 a b k < 2 ^ 48)
    (hok : mul24SafePref M0 (mkMask24_48 M0) wA wB = (true, lo)) :
    lo = word (2 ^ 24) (2 * M0) (fun r => hsub f g L0 a b r) ∧
    ∀ r < 2 * M0, hsub f g L0 a b r < 2 ^ 24 := by
  let f' : ℕ → ℕ := fun i => f (L0 * a + i)
  let g' : ℕ → ℕ := fun j => g (L0 * b + j)
  let h' : ℕ → ℕ := fun k => Mac47.Const.conv
    (fun i => if i < 2 * M0 then f' i else 0)
    (fun j => if j < 2 * M0 then g' j else 0) k
  have heq_sub : ∀ r < 2 * M0, h' r = hsub f g L0 a b r := by
    intro r hr
    unfold h' hsub Mac47.Const.conv
    apply Finset.sum_congr rfl; intro v hv
    have hvr := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    simp only [f', g', show v.1 < 2 * M0 by omega, show v.2 < 2 * M0 by omega,
      show v.1 < L0 by omega, show v.2 < L0 by omega, ↓reduceIte]
  have hle_sub : ∀ k, h' k ≤ hsub f g L0 a b k := by
    intro k; unfold h' hsub Mac47.Const.conv
    apply Finset.sum_le_sum; intro v _
    by_cases h1 : v.1 < 2 * M0
    · by_cases h2 : v.2 < 2 * M0
      · simp [f', g', h1, h2, show v.1 < L0 by omega, show v.2 < L0 by omega]
      · simp [h2]
    · simp [h1]
  have hbd_h' : ∀ k < 4 * M0, h' k < 2 ^ 48 := fun k hk =>
    lt_of_le_of_lt (hle_sub k) (hbd48 k (by omega))
  have hm24 := mkMask24_48_eq M0
  have hhiMask : mkMask24_48 M0 <<< 24 = word (2 ^ 48) M0 (fun _ => (2 ^ 24 - 1) <<< 24) := by
    rw [hm24, Nat.shiftLeft_eq, Mac47.BaseSieve.word_mul_right]
    apply Mac47.BaseSieve.word_congr; intro _ _; rw [Nat.shiftLeft_eq]
  have htrA : truncLow24S (2 * M0) wA = word (2 ^ 24) (2 * M0) f' := by
    rw [hA.1]; exact truncLow24S_word_eq hMle f' hA.2
  have htrB : truncLow24S (2 * M0) wB = word (2 ^ 24) (2 * M0) g' := by
    rw [hB.1]; exact truncLow24S_word_eq hMle g' hB.2
  have hlA := land_truncLow24S_eq (M0 := M0) wA
  have hlB := land_truncLow24S_eq (M0 := M0) wB
  rw [htrA] at hlA; rw [htrB] at hlB
  have hsafe := Mac47.Stage2.mul24Safe_spec
    (fun b0 n0 m0 f0 g0 => Mac47.BlockMul.word_mul_eq_conv b0 n0 m0 f0 g0)
    hM0 f' g' (fun r hr => hA.2 r (by omega)) (fun r hr => hB.2 r (by omega))
  dsimp only [Mac47.Stage2.mul24Safe] at hsafe
  unfold mul24SafePref at hok
  simp only [bindNat_eq] at hok
  rw [hlA.1, hlA.2, hlB.1, hlB.2, hm24] at hok
  rw [hsafe.1, hsafe.2] at hok
  have h2M : 2 * M0 = M0 + M0 := by omega
  have hev_lo := Mac47.ProfileCtxMod.word_sub_shr (w := 48) (l := M0) (h := M0)
    (fun r => h' (2 * r)) (fun r hr => hbd_h' (2 * r) (by omega))
  have hod_lo := Mac47.ProfileCtxMod.word_sub_shr (w := 48) (l := M0) (h := M0)
    (fun r => h' (2 * r + 1)) (fun r hr => hbd_h' (2 * r + 1) (by omega))
  rw [← h2M] at hev_lo hod_lo
  rw [hev_lo, hod_lo, ← hm24, hhiMask] at hok
  split_ifs at hok with hchk
  · simp only [Prod.mk.injEq, true_and] at hok
    subst hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨he1, ho1⟩ := hchk
    have hrec := Mac47.Stage2.mul24Safe_recombine (N := M0) h' rfl rfl
      (fun k hk => hbd_h' k (by omega)) he1 ho1
    exact ⟨hrec.1.trans (word_congr (fun r hr => heq_sub r hr)),
           fun r hr => by rw [← heq_sub r hr]; exact hrec.2 r hr⟩
  · exact Bool.noConfusion (congrArg Prod.fst hok)

theorem truncLow24S_m24L_96 :
    truncLow24S (96 * 65536) (mkMask24_48 (L / 2)) = mkMask24_48 (96 * 32768) := by
  rw [truncLow24S_eq_mod, mkMask24_48_eq, mkMask24_48_eq]
  have h1 : L / 2 = 96 * 32768 + 220 * 32768 := by decide
  have h2 : 24 * (96 * 65536) = 48 * (96 * 32768) := by decide
  rw [h1, h2]
  exact (Mac47.ProfileCtxMod.word_mod_split (w := 48) (l := 96 * 32768) (h := 220 * 32768)
    (fun _ => 2 ^ 24 - 1) (fun _ _ => by decide)).1

end F4Pref

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def cachedM24_96 : {v : ℕ // v = truncLow24S (96 * 65536) cachedM24L.val} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

theorem cachedM24_96_eq : cachedM24_96.val = mkMask24_48 (96 * 32768) := by
  rw [cachedM24_96.property, cachedM24L.property, F4Pref.truncLow24S_m24L_96]

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_b9_44 : {v : Bool × ℕ × ℕ // v = seqVal2 f4_b8.val (mul24SafeSplit (L / 2) cachedM24L.val f2_4 f2_4)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_b9_36 : {v : Bool × ℕ // v = seqVal2 f4_b9_44.val (F4Pref.mul24SafePref (96 * 32768) cachedM24_96.val f2_3 f2_6)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_b9_45 : {v : Bool × ℕ // v = seqVal2 f4_b9_36.val (F4Pref.mul24SafePref (96 * 32768) cachedM24_96.val f2_4 f2_5)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl





end Mac47.Exec2
end
