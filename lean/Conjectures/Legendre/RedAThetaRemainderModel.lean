import Mathlib

/- A triangular correction on prime progressions fixes the reciprocal moments.
   A finite dimensional dependence on consecutive square windows then creates
   a missing interval without changing either moment for earlier tests. -/

section
namespace Theta
open Finset Real
noncomputable section
def H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
def A (b u : ℕ → ℝ) (L R : ℕ) := ∑ m ∈ Ioc L R, u m * b m
def M (b u : ℕ → ℝ) (L R : ℕ) := ∑ m ∈ Ioc L R, u m * b m * (m:ℝ)⁻¹
def T (b u : ℕ → ℝ) (L R : ℕ) (x : ℝ) := ∑ m ∈ Ioc L R, u m * b m * H x m
end
end Theta
end

section
namespace Theta
open Finset Real
noncomputable section

theorem pieces (f : ℕ → ℝ) {L P R : ℕ} (hl : L ≤ P) (hr : P ≤ R) :
    ∑ m ∈ Ioc L R, f m = (∑ m ∈ Ioc L P, f m) + ∑ m ∈ Ioc P R, f m := by
  have eq : Ioc L R = Ioc L P ∪ Ioc P R := by ext; simp;omega
  rw [eq,sum_union]
  exact disjoint_left.mpr (by intro a h k; simp at h k;omega)

theorem full {b u : ℕ → ℝ} {L R : ℕ} {x : ℝ} (hr : (R:ℝ) ≤ x) :
    T b u L R x = M b u L R - A b u L R * x⁻¹ := by
  unfold T M A
  rw [sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  have h1 : (0:ℝ) < m := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hm).1)
  have h2 : (m:ℝ) ≤ x := (Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans hr
  have e : x⁻¹ ≤ (m:ℝ)⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le h1 h2
  rw [H,max_eq_right (sub_nonneg.mpr e),mul_sub]

theorem emptyT {b u : ℕ → ℝ} {L R : ℕ} {x : ℝ} (hx : 0 < x) (hl : x ≤ L) :
    T b u L R x = 0 := by
  apply sum_eq_zero
  intro m hm
  have h : x ≤ (m:ℝ) := hl.trans (Nat.cast_le.mpr (mem_Ioc.mp hm).1.le)
  have e : (m:ℝ)⁻¹ ≤ x⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hx h
  rw [H,max_eq_left (sub_nonpos.mpr e),mul_zero]

def Ext (B : ℕ → ℕ → ℝ) (j L R : ℕ) (u v : ℕ → ℝ) : Prop :=
  L < R ∧ (∀ m, |v m| ≤ 1) ∧ (∀ m ≤ L, v m = u m) ∧
  (∃ k ≥ max 3 j, k^2+2*k ≤ R ∧ ∀ m ∈ Ioc (k^2) (k^2+2*k), v m = -1) ∧
  (∀ i ≤ j, M (B i) v 0 R = 0) ∧
  (∀ i < j, A (B i) v 0 R = A (B i) u 0 L ∧
    ∀ x : ℝ, 2 ≤ x → |T (B i) v L R x| ≤ 1 / x ^ (3/4:ℝ))

def Steps (B : ℕ → ℕ → ℝ) : Prop :=
  ∀ (j L : ℕ) (u : ℕ → ℝ), (∀ m, |u m| ≤ 1) → (∀ i < j, M (B i) u 0 L = 0) →
    ∃ R v, Ext B j L R u v
end
end Theta
end

section
namespace Theta
open Finset Real
noncomputable section

theorem uniform (b u : ℕ → ℝ) (L : ℕ) (hu : ∀ m, |u m| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    (⌊x⌋₊ ≤ L ∨ ∃ P R : ℕ, (P:ℝ) ≤ x ∧ ⌊x⌋₊ ≤ R ∧ M b u 0 P = 0 ∧
      A b u 0 P = A b u 0 L ∧ |T b u P R x| ≤ 1 / x ^ (3/4:ℝ)) →
    |T b u 0 ⌊x⌋₊ x| ≤ C / x ^ (3/4:ℝ) := by
  let D := ∑ m ∈ Ioc 0 L, |b m|
  have hd : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨D*(L+1)+|A b u 0 L|+1,by positivity,?_⟩
  intro x hx hs
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (3/4:ℝ) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/4:ℝ) ≤ 1)
  have hp : 0 < x ^ (3/4:ℝ) := by positivity
  rcases hs with hs | ⟨P,R,hp1,hr,hm,ha,ht⟩
  · have he : x < (L:ℝ)+1 := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast Nat.succ_le_succ hs)
    have hbd : |T b u 0 ⌊x⌋₊ x| ≤ D := by
      unfold T
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (show Ioc 0 ⌊x⌋₊ ⊆ Ioc 0 L from fun m h => mem_Ioc.mpr
          ⟨(mem_Ioc.mp h).1, (mem_Ioc.mp h).2.trans hs⟩) (f:=fun m => |b m|) (fun m _ _ => abs_nonneg _))
      apply sum_le_sum
      intro m h
      have h1 : (1:ℝ) ≤ m := by exact_mod_cast (mem_Ioc.mp h).1
      have hH : |H x m| ≤ 1 := by
        unfold H
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one ((sub_le_self _ (inv_nonneg.mpr hx0.le)).trans (inv_le_one_of_one_le₀ h1))
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) hH).trans (mul_le_of_le_one_left (by positivity) (hu m))
    apply (le_div_iff₀ hp).mpr
    exact (mul_le_mul hbd (hpow.trans he.le) hp.le hd).trans (by linarith [abs_nonneg (A b u 0 L)])
  · have hpr : P ≤ ⌊x⌋₊ := Nat.le_floor hp1
    have e : T b u 0 ⌊x⌋₊ x = T b u 0 P x + T b u P R x := by
      have e1 : T b u 0 R x = T b u 0 ⌊x⌋₊ x + T b u ⌊x⌋₊ R x :=
        pieces _ (Nat.zero_le _) hr
      have e2 : T b u 0 R x = T b u 0 P x + T b u P R x :=
        pieces _ (Nat.zero_le _) (hpr.trans hr)
      have ez : T b u ⌊x⌋₊ R x = 0 := by
        apply sum_eq_zero
        intro m h
        have he : x < (m:ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (mem_Ioc.mp h).1)
        have e : (m:ℝ)⁻¹ ≤ x⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hx0 he.le
        rw [H,max_eq_left (sub_nonpos.mpr e),mul_zero]
      rw [ez,add_zero] at e1
      exact e1.symm.trans e2
    rw [e,full hp1,hm,ha,zero_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul,abs_inv,abs_of_pos hx0,← div_eq_mul_inv]
    have hb := div_le_div_of_nonneg_left (abs_nonneg (A b u 0 L)) hp hpow
    apply (add_le_add hb ht).trans
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ D*(L+1) by positivity]) hp.le
end
end Theta
end

section
namespace Theta
open Finset Real
noncomputable section

structure Stage (B : ℕ → ℕ → ℝ) (j : ℕ) where
  l : ℕ
  u : ℕ → ℝ
  bound : ∀ m, |u m| ≤ 1
  zero : ∀ i < j, M (B i) u 0 l = 0

theorem chain (B : ℕ → ℕ → ℝ) (hs : Steps B) :
    ∃ s : (j : ℕ) → Stage B j,
      ∀ j : ℕ, Ext B j (s j).l (s (j+1)).l (s j).u (s (j+1)).u := by
  have next : ∀ (j : ℕ) (p : Stage B j),
      ∃ q : Stage B (j+1), Ext B j p.l q.l p.u q.u := by
    intro j p
    obtain ⟨R,v,h⟩ := hs j p.l p.u p.bound p.zero
    exact ⟨⟨R,v,h.2.1,fun i hi => h.2.2.2.2.1 i (by omega)⟩,h⟩
  let f (j : ℕ) (p : Stage B j) := Classical.choose (next j p)
  have hf (j : ℕ) (p : Stage B j) := Classical.choose_spec (next j p)
  let start : Stage B 0 := ⟨0,fun _ => 0, fun _ => by simp,fun i hi => by omega⟩
  let s : (j : ℕ) → Stage B j := Nat.rec (motive:=Stage B) start f
  exact ⟨s,fun j => hf j (s j)⟩

theorem limit_data (B : ℕ → ℕ → ℝ) (hs : Steps B) :
    ∃ u : ℕ → ℝ, (∀ m, |u m| ≤ 1) ∧
      (∀ N : ℕ, ∃ n ≥ max 3 N, ∀ m ∈ Ioc (n^2) (n^2+2*n), u m = -1) ∧
      ∀ i, ∃ L : ℕ, ∀ x : ℝ, 2 ≤ x →
        (⌊x⌋₊ ≤ L ∨ ∃ P R : ℕ, (P:ℝ) ≤ x ∧ ⌊x⌋₊ ≤ R ∧
          M (B i) u 0 P = 0 ∧ A (B i) u 0 P = A (B i) u 0 L ∧
          |T (B i) u P R x| ≤ 1 / x ^ (3/4:ℝ)) := by
  obtain ⟨s,h⟩ := chain B hs
  have mono : StrictMono (fun j => (s j).l) := strictMono_nat_of_lt_succ (fun j => (h j).1)
  have big (j : ℕ) : j ≤ (s j).l := mono.id_le j
  have agree (j k : ℕ) (hjk : j ≤ k) (m : ℕ) (hm : m ≤ (s j).l) :
      (s k).u m = (s j).u m := by
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ((h k).2.2.1 m (hm.trans (mono.monotone hk))).trans ih
  let u : ℕ → ℝ := fun m => (s m).u m
  have stab (j m : ℕ) (hm : m ≤ (s j).l) : u m = (s j).u m := by
    rcases le_total j m with hj | hj
    · exact agree j m hj m hm
    · exact (agree m j hj m (big m)).symm
  refine ⟨u,fun m => (s m).bound m,?_,?_⟩
  · intro N
    obtain ⟨n,hn,hr,hw⟩ := (h N).2.2.2.1
    refine ⟨n,hn,fun m hm => ?_⟩
    exact (stab (N+1) m ((mem_Ioc.mp hm).2.trans hr)).trans (hw m hm)
  intro i
  have eqA (j : ℕ) : A (B i) u 0 (s j).l = A (B i) (s j).u 0 (s j).l := by
    apply sum_congr rfl
    intro m hm
    rw [stab j m (mem_Ioc.mp hm).2]
  have fixed (j : ℕ) (hj : i+1 ≤ j) :
      A (B i) u 0 (s j).l = A (B i) u 0 (s (i+1)).l := by
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [eqA (j+1), ((h j).2.2.2.2.2 i hj).1,← eqA j]
      exact ih
  refine ⟨(s (i+1)).l,fun x hx => ?_⟩
  by_cases hsmall : ⌊x⌋₊ ≤ (s (i+1)).l
  · exact Or.inl hsmall
  right
  have hEx : ∃ k : ℕ, ⌊x⌋₊ ≤ (s k).l := ⟨_,big _⟩
  classical
  let k := Nat.find hEx
  have hr : ⌊x⌋₊ ≤ (s k).l := Nat.find_spec hEx
  have hik : i+1 < k := by
    by_contra! hk
    exact hsmall (hr.trans (mono.monotone hk))
  let j := k-1
  have hj : i+1 ≤ j := by unfold j;omega
  have hjk : j+1 = k := by unfold j;omega
  have hlt : (s j).l < ⌊x⌋₊ := by
    apply lt_of_not_ge
    intro h'
    have hk : k ≤ j := Nat.find_min' hEx h'
    omega
  rw [← hjk] at hr
  refine ⟨(s j).l,(s (j+1)).l,(Nat.cast_le.mpr hlt.le).trans (Nat.floor_le (by linarith)),hr,?_,fixed j hj,?_⟩
  · refine Eq.trans ?_ ((s j).zero i hj)
    apply sum_congr rfl
    intro m hm
    rw [stab j m (mem_Ioc.mp hm).2]
  · have et : T (B i) u (s j).l (s (j+1)).l x =
        T (B i) (s (j+1)).u (s j).l (s (j+1)).l x := by
      apply sum_congr rfl
      intro m hm
      rw [stab (j+1) m (mem_Ioc.mp hm).2]
    rw [et]
    exact ((h j).2.2.2.2.2 i hj).2 x hx

theorem realize (B : ℕ → ℕ → ℝ) (hs : Steps B) :
    ∃ u : ℕ → ℝ, (∀ m, |u m| ≤ 1) ∧
      (∀ N : ℕ, ∃ n ≥ max 3 N, ∀ m ∈ Ioc (n^2) (n^2+2*n), u m = -1) ∧
      ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        |T (B i) u 0 ⌊x⌋₊ x| ≤ C / x ^ (3/4:ℝ) := by
  obtain ⟨u,hu,hw,hctrl⟩ := limit_data B hs
  refine ⟨u,hu,hw,fun i => ?_⟩
  obtain ⟨L,hL⟩ := hctrl i
  obtain ⟨C,hC,hh⟩ := uniform (B i) u L hu
  exact ⟨C,hC,fun x hx => hh x hx (hL x hx)⟩

end
end Theta
end

section
namespace Theta
open Finset

theorem kernel (s : Finset ℕ) (v : ℕ → ℕ → ℝ) :
    ∃ c : ℕ → ℝ, (∀ i, |c i| ≤ 1) ∧ (∃ i ∈ Finset.range (s.card+1), c i = -1) ∧
      ∀ j ∈ s, ∑ i ∈ Finset.range (s.card+1), c i * v i j = 0 := by
  classical
  let t := range (s.card+1)
  let u : t → (s → ℝ) := fun i j => v i j
  have dim : Module.finrank ℝ (s → ℝ) < Fintype.card t := by
    simp [t]
  have hd : ¬ LinearIndependent ℝ u := fun h => dim.not_ge h.fintype_card_le_finrank
  obtain ⟨g,hg,z,hz⟩ := Fintype.not_linearIndependent_iff.mp hd
  obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun i : t => |g i|) ⟨z,mem_univ _⟩
  have hpos : 0 < |g k| := (abs_pos.mpr hz).trans_le (hk z (mem_univ _))
  have hne : g k ≠ 0 := abs_pos.mp hpos
  let c : ℕ → ℝ := fun i => if h : i ∈ t then -(g ⟨i,h⟩ / g k) else 0
  refine ⟨c,?_,⟨k,k.2,?_⟩,?_⟩
  · intro i
    by_cases h : i ∈ t
    · simp only [c,dite_eq_left h,abs_neg,abs_div]
      exact (div_le_one hpos).mpr (hk _ (mem_univ _))
    · simp [c,h]
  · simp [c,k.2,hne]
  · intro j hj
    have he := congrFun hg (⟨j,hj⟩ : s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,u] at he
    change ∑ i ∈ t, c i * v i j = 0
    rw [← Finset.sum_finset_coe]
    calc
      _ = -(∑ i : t, g i * v i j) / g k := by
        rw [← sum_neg_distrib,div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [show c (i:ℕ) = -(g i / g k) by simp [c,i.2]]
        ring
      _ = 0 := by rw [he, neg_zero, zero_div]
end Theta
namespace Theta
open Finset

theorem window (B : ℕ → ℕ → ℝ) (j n : ℕ) (_hn : 1 ≤ n) :
    ∃ u : ℕ → ℝ, (∀ m, |u m| ≤ 1) ∧
      (∀ m, m ∉ Finset.Ioc (n^2) ((n+(2*j+1))^2) → u m = 0) ∧
      (∃ k ≥ n, k < n+(2*j+1) ∧ ∀ m ∈ Finset.Ioc (k^2) (k^2+2*k), u m = -1) ∧
      ∀ i < j, (∑ m ∈ Finset.Ioc (n^2) ((n+(2*j+1))^2), u m * B i m) = 0 ∧
        (∑ m ∈ Finset.Ioc (n^2) ((n+(2*j+1))^2), u m * B i m * (m:ℝ)⁻¹) = 0 := by
  classical
  let R := Ioc (n^2) ((n+(2*j+1))^2)
  let W (k : ℕ) := Ioc ((n+k)^2) ((n+k+1)^2)
  let T := range (2*j+1)
  have sub (k : ℕ) (hk : k ∈ T) : W k ⊆ R := by
    intro m hm
    have hk' := mem_range.mp hk
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) h1,
      h2.trans (Nat.pow_le_pow_left (by omega) 2)⟩
  have sep (k l m : ℕ) (h : k < l) (hk : m ∈ W k) (hl : m ∈ W l) : False :=
    (not_lt_of_ge ((mem_Ioc.mp hk).2.trans (Nat.pow_le_pow_left
      (by omega : n+k+1 ≤ n+l) 2))) (mem_Ioc.mp hl).1
  let V (k i : ℕ) := if i < j then ∑ m ∈ W k, B i m
    else ∑ m ∈ W k, B (i-j) m * (m:ℝ)⁻¹
  obtain ⟨c,hc,hs,hv⟩ := kernel (range (2*j)) V
  rw [card_range] at hs hv
  let u (m : ℕ) := ∑ k ∈ T, if m ∈ W k then c k else 0
  have hu (m k : ℕ) (hk : k ∈ T) (hm : m ∈ W k) : u m = c k := by
    unfold u
    rw [sum_eq_single_of_mem k hk]
    · simp [hm]
    · intro l _ hne
      have hnot : m ∉ W l := by
        intro hl
        rcases lt_or_gt_of_ne hne with h | h
        · exact sep l k m h hl hm
        · exact sep k l m h hm hl
      simp [hnot]
  have hzero (m : ℕ) (h : ∀ k ∈ T, m ∉ W k) : u m = 0 := by
    exact sum_eq_zero (fun k hk => by simp [h k hk])
  have calcSum (f : ℕ → ℝ) :
      ∑ m ∈ R, u m * f m = ∑ k ∈ T, c k * ∑ m ∈ W k, f m := by
    unfold u
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [mul_sum, ← sum_subset (sub k hk) (f := fun m => (if m ∈ W k then c k else 0) * f m)
      (fun m _ h => by simp [h])]
    apply sum_congr rfl
    intro m hm
    simp [hm]
  refine ⟨u,?_,?_,?_,?_⟩
  · intro m
    by_cases h : ∃ k ∈ T, m ∈ W k
    · obtain ⟨k,hk,hm⟩ := h
      rw [hu m k hk hm]
      exact hc k
    · push Not at h
      simp [hzero m h]
  · intro m hm
    exact hzero m (fun k hk h => hm (sub k hk h))
  · obtain ⟨k,hk,hck⟩ := hs
    have hk' := mem_range.mp hk
    refine ⟨n+k,by omega,by omega,?_⟩
    intro m hm
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hm
    exact (hu m k hk (mem_Ioc.mpr ⟨ha,by nlinarith⟩)).trans hck
  · intro i hi
    constructor
    · rw [calcSum (B i)]
      simpa only [V,hi,ite_true] using hv i (mem_range.mpr (by omega))
    · simp_rw [mul_assoc]
      rw [calcSum (fun m => B i m * (m:ℝ)⁻¹)]
      simpa only [V,show ¬ i+j < j by omega,ite_false,Nat.add_sub_cancel] using
        hv (i+j) (mem_range.mpr (by omega))
end Theta
end

section
namespace Theta
open Finset Real Filter
noncomputable section

theorem estimate_tail (h : ℕ) : ∃ N : ℕ, ∀ x : ℝ, (N:ℝ) ≤ x →
    144*(h:ℝ)^2 * Real.log x / x ≤ 1 / x ^ (3/4:ℝ) := by
  let C : ℝ := 144*(h:ℝ)^2 + 1
  have hc : 0 < C := by dsimp [C];positivity
  have ha := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).bound
    (show 0 < 1/C by positivity)
  obtain ⟨y,hy⟩ := eventually_atTop.mp (ha.and (eventually_gt_atTop (1:ℝ)))
  obtain ⟨N,hN⟩ := exists_nat_gt y
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨hlog,hx1⟩ := hy x (hN.le.trans hx)
  have hx0 : 0 < x := by linarith
  have hnn := Real.log_nonneg hx1.le
  rw [Real.norm_of_nonneg hnn,Real.norm_of_nonneg (by positivity : 0 ≤ x^((1:ℝ)/4))] at hlog
  have hbound : 144*(h:ℝ)^2 * log x ≤ x^((1:ℝ)/4) := by
    have ht := mul_le_mul_of_nonneg_left hlog hc.le
    rw [← mul_assoc,mul_one_div_cancel hc.ne',one_mul] at ht
    exact (mul_le_mul_of_nonneg_right (show 144*(h:ℝ)^2 ≤ C by unfold C;linarith) hnn).trans ht
  rw [div_le_div_iff₀ hx0 (by positivity)]
  refine (mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ x^((3:ℝ)/4))).trans_eq ?_
  rw [←Real.rpow_add hx0,show (1:ℝ)/4+3/4=1 by norm_num,Real.rpow_one,one_mul]

theorem kernel_short {x m D : ℝ} (hx : 0 < x) (hm : 0 < m) (hd : 0 ≤ D)
    (ha : x ≤ 4*m) (hb : x-m ≤ D) :
    max 0 (m⁻¹ - x⁻¹) ≤ 4*D/x^2 := by
  refine max_le (by positivity) ?_
  rw [inv_sub_inv hm.ne' hx.ne']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ D*x^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = D*x*x := by ring
    _ ≤ D*(4*m)*x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hd) hx.le
    _ = _ := by ring

theorem estimate (h : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ b u : ℕ → ℝ,
    (∀ m, |b m| ≤ 2 * Real.log (m:ℝ)) → (∀ m, |u m| ≤ 1) → ∀ x : ℝ,
    (n:ℝ)^2 ≤ x → x ≤ ((n:ℝ)+h)^2 →
    |T b u (n^2) ((n+h)^2) x| ≤ 1 / x ^ (3/4:ℝ) := by
  obtain ⟨N,htail⟩ := estimate_tail h
  refine ⟨max N (max h 2),?_⟩
  intro n hn b u hb hu x hl hr
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hnH : (h:ℝ) ≤ n := by exact_mod_cast (by omega : h ≤ n)
  have hN : (N:ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have hx4 : 4 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ log x := Real.log_nonneg (by linarith)
  have hsz : ((n:ℝ)+h)^2 ≤ 4*(n:ℝ)^2 := by
    nlinarith [sq_nonneg ((n:ℝ)-h),sq_le_sq₀ (by positivity : 0 ≤ (n:ℝ)+h) (by positivity : 0 ≤ 2*(n:ℝ)) |>.mpr (by linarith)]
  let D := 3*(h:ℝ)*n
  have hd : 0 ≤ D := by unfold D;positivity
  have hwidth : ((n:ℝ)+h)^2 - (n:ℝ)^2 ≤ D := by
    unfold D
    nlinarith [mul_le_mul_of_nonneg_left hnH (Nat.cast_nonneg h)]
  have hcard : ((Ioc (n^2) ((n+h)^2)).card : ℝ) ≤ D := by
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)]
    push_cast
    exact hwidth
  have hterm (m : ℕ) (hm : m ∈ Ioc (n^2) ((n+h)^2)) :
      |u m * b m * H x m| ≤ 4*log x * (4*D/x^2) := by
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hm
    have hmn : (n:ℝ)^2 < m := by exact_mod_cast hm1
    have hmu : (m:ℝ) ≤ ((n:ℝ)+h)^2 := by exact_mod_cast hm2
    have hm0 : 0 < (m:ℝ) := lt_of_le_of_lt (sq_nonneg _) hmn
    have hker : H x m ≤ 4*D/x^2 := kernel_short hx0 hm0 hd (by linarith) (by linarith)
    have hlg := Real.log_le_log hm0 (show (m:ℝ) ≤ x^2 by nlinarith)
    rw [Real.log_pow] at hlg
    norm_num at hlg
    rw [abs_mul,abs_mul,abs_of_nonneg (by exact le_max_left _ _ : 0 ≤ H x m)]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (hu m)).trans
      ((hb m).trans (by linarith))) hker (le_max_left _ _) (by positivity)
  unfold T
  calc
    _ ≤ ∑ m ∈ Ioc (n^2) ((n+h)^2), |u m * b m * H x m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Ioc (n^2) ((n+h)^2), 4*log x * (4*D/x^2) := sum_le_sum hterm
    _ ≤ D * (4*log x * (4*D/x^2)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 144*(h:ℝ)^2 * log x * (n:ℝ)^2 / x^2 := by unfold D;ring
    _ ≤ 144*(h:ℝ)^2 * log x * x / x^2 := by gcongr
    _ = 144*(h:ℝ)^2 * log x / x := by field_simp
    _ ≤ _ := htail x (by nlinarith)
end
end Theta
end

section
namespace Theta
open Finset
theorem crtData {q d : ℕ} (hq : 0 < q) (hb : 18480 ∣ q)
    (hd : d.Prime) (he : d % q = q / 2 - 1) :
    18480 ≤ q ∧ 3 < d ∧ d % 4 = 3 ∧ q ≤ 2*d+2 ∧ ¬ d ∣ q := by
  have hQ := Nat.le_of_dvd hq hb
  have hv : 8 ∣ q := dvd_trans (by decide : 8 ∣ 18480) hb
  have hmod := Nat.mod_add_div d q
  have hprod : 8 ∣ q * (d / q) := dvd_mul_of_dvd_left hv _
  have hbig : 3 < d := by omega
  have hqq : q ∣ 2*d+2 := by
    refine ⟨1 + 2*(d/q),?_⟩
    rw [mul_add,mul_one,←mul_assoc, Nat.mul_comm q 2, mul_assoc]
    omega
  refine ⟨hQ,hbig,by omega,by omega,?_⟩
  intro h
  have t := Nat.dvd_sub (dvd_trans h hqq) (dvd_mul_left d 2)
  have h2 : d ∣ 2 := by simpa using t
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  omega

theorem crtUnit {m a n : ℕ} (h : m ≡ a [MOD n]) (ha : Nat.Coprime a n) :
    Nat.Coprime m n := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpn
  exact hp.not_dvd_one (by simpa [ha.gcd_eq_one] using Nat.dvd_gcd ((h.dvd_iff hpn).mp hpm) hpn)

theorem crtNonres {d m : ℕ} (hd : d.Prime) (hd4 : d % 4 = 3)
    (hm : m ≡ d-1 [MOD d]) :
    ¬ d ∣ m ∧ ¬(∃ j ∈ Finset.range d, j ^ 2 % d = m % d) := by
  haveI : Fact d.Prime := ⟨hd⟩
  have hdm := hd.two_le
  have h := (ZMod.natCast_eq_natCast_iff m (d-1) d).mpr hm
  rw [Nat.cast_sub (by omega : 1 ≤ d), ZMod.natCast_self, Nat.cast_one,zero_sub] at h
  constructor
  · intro t
    rw [(ZMod.natCast_eq_zero_iff m d).mpr t] at h
    exact neg_ne_zero.mpr one_ne_zero h.symm
  · rintro ⟨j,_,hj⟩
    have hj' := (ZMod.natCast_eq_natCast_iff (j^2) m d).mpr hj
    rw [Nat.cast_pow,h] at hj'
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hj' hd4

def crtBasis (q d : ℕ) := (Finset.range (2*d+3)).filter fun p => p.Prime ∧ p ≠ d ∧ ¬ p ∣ q
def crtB (q d : ℕ) := ∏ p ∈ crtBasis q d, p

theorem crtB_dvd {q d p : ℕ} (hp : p.Prime) (hne : p ≠ d) (hsmall : p ≤ 2*d+2)
    (h : ¬ p ∣ q) : p ∣ crtB q d := by
  exact Finset.dvd_prod_of_mem id (s:=crtBasis q d)
    (show p ∈ crtBasis q d from mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hne,h⟩)

theorem crtBase {q d : ℕ} (hq : 0 < q) (hb : 18480 ∣ q)
    (hd : d.Prime) (he : d % q = q / 2 - 1) :
    ∃ M a : ℕ, 0 < M ∧ Nat.Coprime a M ∧ ∀ m : ℕ, m % M = a % M →
       m ≡ q+1 [MOD q*q] ∧ m ≡ 4 [MOD crtB q d] ∧ m ≡ d-1 [MOD d] := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := crtData hq hb hd he
  have hB : 0 < crtB q d := Finset.prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have hqB : Nat.Coprime q (crtB q d) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨_,hpr,_,hnd⟩ := mem_filter.mp hp
    exact (hpr.coprime_iff_not_dvd.mpr hnd).symm
  have hdB : Nat.Coprime d (crtB q d) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨_,hpr,hne,_⟩ := mem_filter.mp hp
    exact (Nat.coprime_primes hd hpr).mpr (Ne.symm hne)
  have hqd := (hd.coprime_iff_not_dvd.mpr h5).symm
  obtain ⟨r,hrq,hrB⟩ := Nat.chineseRemainder (hqB.mul_left hqB) (q+1) 4
  obtain ⟨a,har,had⟩ := Nat.chineseRemainder ((hqd.mul_left hqd).mul_left hdB.symm) r (d-1)
  have haq := (har.of_dvd (dvd_mul_right _ _)).trans hrq
  have haB := (har.of_dvd (dvd_mul_left _ _)).trans hrB
  refine ⟨q*q*crtB q d*d,a,by positivity,?_,?_⟩
  · have hqq : Nat.Coprime (q+1) q := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    have h4B : Nat.Coprime 4 (crtB q d) :=
      hqB.of_dvd_left (dvd_trans (by decide : 4 ∣ 18480) hb)
    have hdd : Nat.Coprime (d-1) d := (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
    exact ((crtUnit haq (hqq.mul_right hqq)).mul_right (crtUnit haB h4B)).mul_right (crtUnit had hdd)
  · intro m hm
    change m ≡ a [MOD q*q*crtB q d*d] at hm
    have hm' := hm.of_dvd (dvd_mul_right _ d)
    exact ⟨(hm'.of_dvd (dvd_mul_right _ _)).trans haq,
      (hm'.of_dvd (dvd_mul_left _ _)).trans haB,(hm.of_dvd (dvd_mul_left _ _)).trans had⟩
end Theta

namespace Theta
open Finset

theorem crtAP (q d : ℕ) (hq : 0 < q) (hb : 18480 ∣ q) (hd : d.Prime)
    (he : d % q = q / 2 - 1) :
    ∃ M a : ℕ, 0 < M ∧ Nat.Coprime a M ∧ ∀ m : ℕ, m % M = a % M →
      m % q = 1 ∧ ¬ d ∣ m ∧ ¬(∃ j ∈ Finset.range d, j ^ 2 % d = m % d) ∧
      ∀ q' d' : ℕ, 0 < q' → 18480 ∣ q' → d'.Prime → d' % q' = q' / 2 - 1 →
        (d' < d ∨ d' = d ∧ q < q') → m % q' = 1 →
        ¬ d' ∣ m ∧ ∃ j ∈ Finset.range d', j ^ 2 % d' = m % d' := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := crtData hq hb hd he
  obtain ⟨M,a,hM,ha,hbase⟩ := crtBase hq hb hd he
  refine ⟨M,a,hM,ha,?_⟩
  intro m hm
  obtain ⟨hmq,hmB,hmd⟩ := hbase m hm
  have hmq' : m % q = 1 := by
    have h := hmq.of_dvd (dvd_mul_right q q)
    change m % q = (q+1) % q at h
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at h
    exact h
  obtain ⟨hnd,hnr⟩ := crtNonres hd h3 hmd
  refine ⟨hmq',hnd,hnr,?_⟩
  intro q' d' hq' hb' hd' he' ho hm'
  obtain ⟨h1',h2',_,h4',h5'⟩ := crtData hq' hb' hd' he'
  have hm1 : m ≡ 1 [MOD q] := by
    change m % q = 1 % q
    rw [hmq',Nat.mod_eq_of_lt (by omega : 1 < q)]
  rcases ho with hlt|⟨rfl,hlt⟩
  · by_cases hdq : d' ∣ q
    · have h := hm1.of_dvd hdq
      exact ⟨fun t => hd'.not_dvd_one ((h.dvd_iff (dvd_refl _)).mp t),
        1,mem_range.mpr (by omega),by rw [one_pow];exact h.symm⟩
    · have h := hmB.of_dvd (crtB_dvd hd' (by omega) (by omega) hdq)
      have hh : ¬ d' ∣ 4 := by
        intro t
        have := hd'.dvd_of_dvd_pow (n:=2) (m:=2) t
        have := Nat.le_of_dvd (by decide : 0 < 2) this
        omega
      exact ⟨fun t => hh ((h.dvd_iff (dvd_refl _)).mp t),
        2,mem_range.mpr (by omega),h.symm⟩
  · exfalso
    let t := m / q
    have heq : m = q*t+1 := by
      have h := Nat.mod_add_div m q
      rw [hmq'] at h
      dsimp [t]
      omega
    have ht1 : t ≡ 1 [MOD q] := by
      apply Nat.ModEq.mul_left_cancel' hq.ne'
      rw [mul_one]
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=q*q) 1)
      rw [← heq]
      exact hmq
    have hcop : Nat.Coprime q' t := by
      apply Nat.coprime_of_dvd
      intro p hp hpp hpt
      by_cases hpq : p ∣ q
      · exact hp.not_dvd_one ((ht1.dvd_iff hpq).mp hpt)
      have hpne : p ≠ d' := fun h => h5' (h ▸ hpp)
      have hpb := crtB_dvd hp hpne ((Nat.le_of_dvd hq' hpp).trans h4') hpq
      have hpm : m ≡ 1 [MOD p] := by
        rw [heq]
        simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_right hpt q)).add_right 1
      have h4p : 1 ≡ 4 [MOD p] := hpm.symm.trans (hmB.of_dvd hpb)
      have hp3 : p ∣ 3 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 4)).mp h4p
      exact hpq (dvd_trans hp3 (dvd_trans (by decide : 3 ∣ 18480) hb))
    have hmod : m ≡ 1 [MOD q'] := by
      change m % q' = 1 % q'
      rw [hm',Nat.mod_eq_of_lt (by omega : 1 < q')]
    have hdiv := (Nat.modEq_iff_dvd' (show 1 ≤ m by omega)).mp hmod.symm
    rw [heq,Nat.add_sub_cancel] at hdiv
    exact hlt.not_ge (Nat.le_of_dvd hq (hcop.dvd_of_dvd_mul_right hdiv))

end Theta
end

section

namespace Theta
noncomputable section
open Classical

def beta (q d m : ℕ) : ℝ :=
  if m % q = 1 then
    ArithmeticFunction.vonMangoldt m *
      (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
  else 0

def Valid (q d : ℕ) : Prop :=
  0 < q ∧ 18480 ∣ q ∧ d.Prime ∧ d % q = q / 2 - 1

theorem beta_prime (q d p : ℕ) (hp : p.Prime) (h : p % q = 1) (hn : ¬ d ∣ p)
    (hr : ¬∃ j ∈ Finset.range d, j^2 % d = p % d) : beta q d p = 2 * Real.log p := by
  simp only [beta, h, ite_true, hn, ite_false, hr, ArithmeticFunction.vonMangoldt_apply_prime hp]
  ring

theorem beta_zero (q d p : ℕ) (h : p % q = 1 → ¬ d ∣ p ∧ ∃ j ∈ Finset.range d, j^2 % d = p % d) :
    beta q d p = 0 := by
  by_cases he : p % q = 1
  · simp only [beta, he, (h he).1, (h he).2, ite_true, ite_false, mul_zero]
  · simp [beta,he]

theorem beta_bound (q d m : ℕ) : |beta q d m| ≤ 2 * Real.log (m:ℝ) := by
  have h0 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log (m:ℝ) := ArithmeticFunction.vonMangoldt_le_log
  unfold beta
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

def slot (q d : ℕ) := 4*d^2 + (2*d + 3 - q)

theorem slot_lt {q d q' d' : ℕ} (h : d < d') : slot q d < slot q' d' := by
  have hz := Nat.pow_le_pow_left (show d+1 ≤ d' by omega) 2
  have hh : 4*d^2 + (2*d+3) < 4*d'^2 := by nlinarith
  unfold slot
  omega

theorem slot_inj {q d q' d' : ℕ} (h : Valid q d) (h' : Valid q' d')
    (e : slot q d = slot q' d') : q = q' ∧ d = d' := by
  have ed : d = d' := by
    rcases lt_trichotomy d d' with hl | he | hg
    · exact False.elim ((slot_lt (q:=q) (q':=q') hl).ne e)
    · exact he
    · exact False.elim ((slot_lt (q:=q') (q':=q) hg).ne e.symm)
  subst d'
  have hq := Nat.mod_le d q
  have hq' := Nat.mod_le d q'
  rw [h.2.2.2] at hq
  rw [h'.2.2.2] at hq'
  unfold slot at e
  omega

theorem slot_order {q d q' d' : ℕ} (h : slot q' d' < slot q d) :
    d' < d ∨ d' = d ∧ q < q' := by
  rcases lt_trichotomy d' d with hl | he | hg
  · exact Or.inl hl
  · subst d'
    unfold slot at h
    omega
  · exact False.elim ((slot_lt (q:=q) (q':=q') hg).not_ge h.le)

theorem indexed : ∃ B : ℕ → ℕ → ℝ,
    (∀ i m, |B i m| ≤ 2 * Real.log (m:ℝ)) ∧
    (∀ q d, Valid q d → ∃ i, B i = beta q d) ∧
    ∀ j, (∀ m, B j m = 0) ∨ ∃ q d, Valid q d ∧ B j = beta q d ∧
      ∀ i < j, (∀ m, B i m = 0) ∨
        ∃ q' d', Valid q' d' ∧ B i = beta q' d' ∧ (d' < d ∨ d' = d ∧ q < q') := by
  have each (j : ℕ) : ∃ b : ℕ → ℝ, (∀ q d, Valid q d → slot q d = j → b = beta q d) ∧
      ((∀ m, b m = 0) ∨ ∃ q d, Valid q d ∧ b = beta q d ∧ slot q d = j) := by
    by_cases h : ∃ q d, Valid q d ∧ slot q d = j
    · obtain ⟨q,d,hv,he⟩ := h
      refine ⟨beta q d,?_,Or.inr ⟨q,d,hv,rfl,he⟩⟩
      intro q' d' hv' he'
      obtain ⟨rfl,rfl⟩ := slot_inj hv hv' (he.trans he'.symm)
      rfl
    · exact ⟨fun _ => 0,fun q d hv he => False.elim (h ⟨q,d,hv,he⟩),Or.inl (fun _ => rfl)⟩
  choose B hB using each
  refine ⟨B,?_,fun q d hv => ⟨slot q d,(hB _).1 q d hv rfl⟩,?_⟩
  · intro i m
    rcases (hB i).2 with h | ⟨q,d,_,he,_⟩
    · rw [h,abs_zero]
      exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
    · rw [he]
      exact beta_bound _ _ _
  · intro j
    rcases (hB j).2 with h | ⟨q,d,hv,he,hj⟩
    · exact Or.inl h
    refine Or.inr ⟨q,d,hv,he,?_⟩
    intro i hij
    rcases (hB i).2 with h | ⟨q',d',hv',he',hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨q',d',hv',he',slot_order (hi.trans_lt (hij.trans_eq hj.symm))⟩

end
end Theta
end

section
namespace Theta

theorem system : ∃ B : ℕ → ℕ → ℝ,
    (∀ i m, |B i m| ≤ 2 * Real.log (m:ℝ)) ∧
    (∀ q d, Valid q d → ∃ i, B i = beta q d) ∧
    ∀ j, (∀ m, B j m = 0) ∨
      ∃ M a : ℕ, 0 < M ∧ a.Coprime M ∧ ∀ p : ℕ, p.Prime → p % M = a % M →
        B j p = 2 * Real.log p ∧ ∀ i < j, B i p = 0 := by
  obtain ⟨B,hb,hc,ho⟩ := indexed
  refine ⟨B,hb,hc,?_⟩
  intro j
  rcases ho j with hz | ⟨q,d,⟨hq,hdiv,hd,he⟩,hj,hprev⟩
  · exact Or.inl hz
  obtain ⟨M,a,hM,ha,hap⟩ := crtAP q d hq hdiv hd he
  refine Or.inr ⟨M,a,hM,ha,?_⟩
  intro p hp hpM
  obtain ⟨hpq,hn,hr,hother⟩ := hap p hpM
  refine ⟨?_,?_⟩
  · rw [hj]
    exact beta_prime q d p hp hpq hn hr
  · intro i hi
    rcases hprev i hi with hz | ⟨q',d',⟨hq',hdiv',hd',he'⟩,hi',hlt⟩
    · exact hz p
    · rw [hi']
      exact beta_zero q' d' p (hother q' d' hq' hdiv' hd' he' hlt)

end Theta
end

section

open Finset ArithmeticFunction ArithmeticFunction.vonMangoldt
namespace Theta

theorem repair {ι : Type} (β : ι → ℕ → ℝ) (s : Finset ι) (j : ι) (a b : ℕ)
    (hb : 0 < b) (hab : a.Coprime b)
    (hap : ∀ p : ℕ, p.Prime → p % b = a % b → β j p = 2 * Real.log p ∧ ∀ i ∈ s, β i p = 0)
    (L : ℕ) (T : ℝ) :
    ∃ R : ℕ, L < R ∧ ∃ u : ℕ → ℝ, (∀ m, |u m| ≤ 1) ∧
    (∀ m, m ∉ Finset.Ioc L R → u m = 0) ∧ (∀ i ∈ s, ∀ m, u m * β i m = 0) ∧
    (∑ m ∈ Finset.Ioc L R, u m * β j m * (m:ℝ)⁻¹) = T := by
  letI : NeZero b := ⟨hb.ne'⟩
  let f := fun m : ℕ => (if m.Prime then residueClass (a : ZMod b) m else 0) / (m:ℝ)
  have hn : ∀ m, 0 ≤ f m := by
    intro m
    apply div_nonneg _ (Nat.cast_nonneg _)
    split
    · exact residueClass_nonneg _ _
    · exact le_rfl
  obtain ⟨R,hR,hbig⟩ : ∃ R : ℕ, L < R ∧ |T| < ∑ m ∈ Ioc L R, f m := by
    by_contra! no
    apply not_summable_residueClass_prime_div ((ZMod.isUnit_iff_coprime a b).mpr hab)
    apply summable_of_sum_range_le (c := (∑ m ∈ range (L+1), f m) + |T|) hn
    intro n
    let r := n+L+1
    have hu : range n ⊆ range (L+1) ∪ Ioc L r := by
      intro m hm
      simp only [mem_range,mem_union,mem_Ioc] at *
      unfold r
      omega
    have hd : Disjoint (range (L+1)) (Ioc L r) := by
      rw [disjoint_left]
      intro m h1 h2
      rw [mem_range] at h1
      rw [mem_Ioc] at h2
      omega
    refine (sum_le_sum_of_subset_of_nonneg hu (fun m _ _ => hn m)).trans ?_
    rw [sum_union hd]
    exact add_le_add le_rfl (no r (by unfold r;omega))
  let M := ∑ m ∈ Ioc L R, f m
  have hM : 0 < M := lt_of_le_of_lt (abs_nonneg _) hbig
  let c : ℝ := T / (2*M)
  have h2 : 0 < 2*M := by positivity
  have hc : |c| ≤ 1 := by
    unfold c
    rw [abs_div,abs_of_pos h2,div_le_iff₀ h2]
    change |T| < M at hbig
    linarith
  let u := fun m : ℕ => if m ∈ Ioc L R ∧ m.Prime ∧ m % b = a % b then c else 0
  refine ⟨R,hR,u,?_,?_,?_,?_⟩
  · intro m
    dsimp [u]
    split <;> simp [hc]
  · intro m hm
    unfold u
    rw [if_neg (fun h => hm h.1)]
  · intro i hi m
    dsimp [u]
    split
    · next h => rw [(hap m h.2.1 h.2.2).2 i hi,mul_zero]
    · exact zero_mul _
  calc
    _ = ∑ m ∈ Ioc L R, (c*2) * f m := by
      refine sum_congr rfl ?_
      intro m hm
      by_cases h : m.Prime ∧ m % b = a % b
      · have hz := (ZMod.natCast_eq_natCast_iff' m a b).mpr h.2
        simp only [u,hm,h,true_and,↓reduceIte,(hap m h.1 h.2).1,f,h.1,
          residueClass,Set.indicator_of_mem (show m ∈ {n : ℕ | (n : ZMod b) = (a : ZMod b)} from hz),
          vonMangoldt_apply_prime h.1,div_eq_mul_inv]
        ring
      · by_cases hp : m.Prime
        · have hz : (m : ZMod b) ≠ (a : ZMod b) :=
            fun e => h ⟨hp,(ZMod.natCast_eq_natCast_iff' m a b).mp e⟩
          simp [u,hm,h,f,hp,residueClass,Set.indicator,hz,show m % b ≠ a % b from fun e => h ⟨hp,e⟩]
        · simp [u,hp,f]
    _ = T := by
      rw [← Finset.mul_sum,mul_assoc]
      exact div_mul_cancel₀ T h2.ne'

end Theta
end

section
namespace Theta
open Finset Real
noncomputable section
def CanRepair (B : ℕ → ℕ → ℝ) : Prop :=
  ∀ j L : ℕ, ∀ u : ℕ → ℝ, ∃ R : ℕ, L < R ∧ ∃ z : ℕ → ℝ,
    (∀ m, |z m| ≤ 1) ∧ (∀ m, m ∉ Ioc L R → z m = 0) ∧
    (∀ i < j, ∀ m, z m * B i m = 0) ∧ M (B j) z L R = - M (B j) u 0 L

def CanWindow (B : ℕ → ℕ → ℝ) : Prop :=
  ∀ j R : ℕ, ∃ P S : ℕ, R ≤ P ∧ P < S ∧ ∃ w : ℕ → ℝ,
    (∀ m, |w m| ≤ 1) ∧
    (∃ k ≥ max 3 j, P ≤ k^2 ∧ k^2+2*k ≤ S ∧ ∀ m ∈ Ioc (k^2) (k^2+2*k), w m = -1) ∧
    ∀ i ≤ j, A (B i) w P S = 0 ∧ M (B i) w P S = 0 ∧
      ∀ x : ℝ, 2 ≤ x → |T (B i) w P S x| ≤ 1 / x ^ (3/4:ℝ)

theorem makeSteps (B : ℕ → ℕ → ℝ) (hrep : CanRepair B) (hwin : CanWindow B) :
    Steps B := by
  intro j L u hu hprev
  obtain ⟨R,hl,z,hz,hout,hzero,hnew⟩ := hrep j L u
  obtain ⟨P,S,hp,hs,w,hw,⟨k,hk,hpk,hks,hkw⟩,hblk⟩ := hwin j R
  let v := fun m => if m ≤ L then u m else if m ≤ P then z m else w m
  have hv (m : ℕ) : |v m| ≤ 1 := by
    unfold v
    split
    · exact hu m
    split <;> [exact hz m;exact hw m]
  have hpre (m : ℕ) (hm : m ≤ L) : v m = u m := by simp [v,hm]
  have hpost (m : ℕ) (hm : P < m) : v m = w m := by
    simp [v,show ¬m ≤ L by omega,show ¬m ≤ P by omega]
  have hjoin (i : ℕ) (f : ℕ → ℝ) :
      (∑ m ∈ Ioc L S, v m * B i m * f m) =
        (∑ m ∈ Ioc L R, z m * B i m * f m) + ∑ m ∈ Ioc P S, w m * B i m * f m := by
    rw [pieces _ (hl.le.trans hp) hs.le, pieces _ hl.le hp]
    have hg : ∑ m ∈ Ioc R P, v m * B i m * f m = 0 := by
      apply sum_eq_zero
      intro m hm
      obtain ⟨a,b⟩ := mem_Ioc.mp hm
      have he := hout m (by simp [a.not_ge])
      simp [v,show ¬m ≤ L by omega,b,he]
    rw [hg,add_zero]
    congr 1
    · apply sum_congr rfl
      intro m hm
      obtain ⟨a,b⟩ := mem_Ioc.mp hm
      simp [v,a.not_ge,b.trans hp]
    · apply sum_congr rfl
      intro m hm
      rw [hpost m (mem_Ioc.mp hm).1]
  have hkeep (i : ℕ) (hi : i < j) (f : ℕ → ℝ) :
      (∑ m ∈ Ioc L S, v m * B i m * f m) = ∑ m ∈ Ioc P S, w m * B i m * f m := by
    rw [hjoin]
    simp [hzero i hi]
  refine ⟨S,v,by omega,hv,hpre,⟨k,hk,hks,?_⟩,?_,?_⟩
  · intro m hm
    exact (hpost m (hpk.trans_lt (mem_Ioc.mp hm).1)).trans (hkw m hm)
  · intro i hi
    unfold M
    rw [pieces _ (Nat.zero_le L) (by omega : L ≤ S),hjoin]
    have h0 : M (B i) v 0 L = M (B i) u 0 L := by
      apply sum_congr rfl
      intro m hm
      rw [hpre m (mem_Ioc.mp hm).2]
    change M (B i) v 0 L + (M (B i) z L R + M (B i) w P S) = 0
    rw [h0,(hblk i hi).2.1,add_zero]
    rcases hi.eq_or_lt with rfl|hlt
    · rw [hnew,add_neg_cancel]
    · rw [hprev i hlt,zero_add]
      unfold M
      simp [hzero i hlt]
  · intro i hi
    constructor
    · unfold A
      rw [pieces _ (Nat.zero_le L) (by omega : L ≤ S)]
      have he : A (B i) v L S = A (B i) w P S := by
        simpa only [A,mul_one] using hkeep i hi (fun _ => 1)
      change A (B i) v 0 L + A (B i) v L S = _
      rw [he,(hblk i hi.le).1,add_zero]
      apply sum_congr rfl
      intro m hm
      rw [hpre m (mem_Ioc.mp hm).2]
    · intro x hx
      unfold T
      rw [hkeep i hi (H x)]
      exact (hblk i hi.le).2.2 x hx
end
end Theta
end

section
namespace Theta
open Finset Real
noncomputable section

theorem buildWindow (B : ℕ → ℕ → ℝ) (hb : ∀ i m, |B i m| ≤ 2 * Real.log (m:ℝ)) :
    CanWindow B := by
  intro j R
  let h := 2*(j+1)+1
  obtain ⟨N,he⟩ := estimate h
  let n := N+R+j+3
  have hn : 1 ≤ n := by dsimp [n];omega
  obtain ⟨w,hw,_,⟨k,hk,hkh,hkw⟩,hmo⟩ := window B (j+1) n hn
  change k < n+h at hkh
  have hr : R ≤ n^2 := (show R ≤ n by dsimp [n];omega).trans (by nlinarith)
  have ht : n^2 < (n+h)^2 := by
    have : 0 < h := by dsimp [h];omega
    nlinarith
  refine ⟨n^2,(n+h)^2,hr,ht,w,hw,⟨k,by dsimp [n] at hk;omega,Nat.pow_le_pow_left hk _,?_,hkw⟩,?_⟩
  · have hp := Nat.pow_le_pow_left (show k+1 ≤ n+h by omega) 2
    nlinarith
  intro i hi
  obtain ⟨ha,hm⟩ := hmo i (by omega)
  change A (B i) w (n^2) ((n+h)^2) = 0 at ha
  change M (B i) w (n^2) ((n+h)^2) = 0 at hm
  refine ⟨ha,hm,?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  rcases le_total x ((n^2:ℕ):ℝ) with h1|h1
  · rw [emptyT hx0 h1,abs_zero]
    positivity
  rcases le_total (((n+h)^2:ℕ):ℝ) x with h2|h2
  · rw [full h2,hm,ha,zero_mul,sub_zero,abs_zero]
    positivity
  push_cast at h1 h2
  exact he n (by dsimp [n];omega) (B i) w (hb i) hw x h1 h2

theorem buildRepair (B : ℕ → ℕ → ℝ)
    (hs : ∀ j : ℕ, (∀ m, B j m = 0) ∨
      ∃ M a : ℕ, 0 < M ∧ a.Coprime M ∧ ∀ p : ℕ, p.Prime → p % M = a % M →
        B j p = 2 * Real.log p ∧ ∀ i < j, B i p = 0) : CanRepair B := by
  intro j L u
  rcases hs j with hz|⟨Q,a,hQ,ha,hap⟩
  · exact ⟨L+1,by omega,fun _ => 0,by simp,by simp,by simp,by simp [M,hz]⟩
  obtain ⟨R,hR,z,hz,ho,hp,ht⟩ := repair B (range j) j a Q hQ ha
    (fun p hpr hm => ⟨(hap p hpr hm).1,fun i hi => (hap p hpr hm).2 i (mem_range.mp hi)⟩)
    L (-M (B j) u 0 L)
  exact ⟨R,hR,z,hz,ho,fun i hi => hp i (mem_range.mpr hi),ht⟩
end
end Theta
end

theorem Conjectures.Legendre.RedAThetaRemainderModel : (by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if m % q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∃ w : ℕ → ℝ,
      (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
      (∀ N : ℕ, ∃ n ≥ max 3 N, ∀ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), w m = 0) ∧
      ∀ q d : ℕ, 0 < q → 18480 ∣ q → d.Prime → d % q = q / 2 - 1 →
        ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
          |∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (w m - 1) * beta q d m * H x m| ≤ C / x ^ (3 / 4 : ℝ)) := by
  classical
  intro beta₀ H₀ _
  obtain ⟨B,hb,hc,hs⟩ := Theta.system
  obtain ⟨u,hu,hw,hr⟩ := Theta.realize B
    (Theta.makeSteps B (Theta.buildRepair B hs) (Theta.buildWindow B hb))
  refine ⟨fun m => 1+u m,?_,?_,?_⟩
  · intro m
    obtain ⟨hl,hh⟩ := abs_le.mp (hu m)
    constructor <;> linarith
  · intro N
    obtain ⟨n,hn,hz⟩ := hw N
    exact ⟨n,hn,fun m hm => by change (1:ℝ) + u m = 0; rw [hz m hm];ring⟩
  · intro q d hq hdiv hd he
    obtain ⟨i,hi⟩ := hc q d ⟨hq,hdiv,hd,he⟩
    obtain ⟨C,hC,h⟩ := hr i
    refine ⟨C,hC,fun x hx => ?_⟩
    have eq : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [eq]
    have hh := h x hx
    rw [hi] at hh
    simp only [add_sub_cancel_left]
    exact hh
