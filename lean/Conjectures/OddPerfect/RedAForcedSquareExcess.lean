import Mathlib
import Conjectures.OddPerfect.SingleDeficitSeeds
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Cuts.Task0ca92a344cd3bff02389c0ef

/- Choose the base primes in one progression, then lift the paying
prime to exact valuations. One additional prime occurs exactly once in the surplus, so its square contributes an extra reciprocal square. Two applications of uniform progression estimates
bound the reciprocal mass of the new prime factors. The local lift and
the short-order count use the published SingleDeficitSeeds auxiliaries. -/

open Finset Filter
namespace Budget9
noncomputable section
def wt (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
def cls (n m b : ℕ) := (range (n+1)).filter fun k => k % m = b
def mass (n m b : ℕ) : ℝ := ∑ k ∈ cls n m b, wt k
def UniformMass : Prop :=
  ∀ h b : ℕ, ∃ C : ℝ, 0<C ∧ ∃ X : ℕ, ∀ n≥X, ∀ q : ℕ, 0<q → (q:ℝ) ≤ (Real.log (n:ℝ))^h → ∀ r<q, r.Coprime q → |mass n q r - (n:ℝ)/(q.totient:ℝ)| ≤ C*(n:ℝ)/(Real.log (n:ℝ))^b
theorem wt_nn (k : ℕ) : 0 ≤ wt k := by
  unfold wt
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_rfl

theorem ap_comparison (ap : UniformMass) (m b : ℕ) (hm : 0 < m) (hb : b < m)
    (hco : b.Coprime m) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/(2*m.totient) ≤ mass n m b ∧
      ∀ q : ℕ, q.Prime → m.Coprime q → (q:ℝ) ≤ (Real.log n)^2 →
      ∀ r : ℕ, r < q → r.Coprime q →
      (∑ k ∈ (cls n m b).filter (fun k => k % q = r), wt k) ≤ 8*mass n m b/q := by
  obtain ⟨C,hC,X,hX⟩ := ap 3 4
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop X,ht.eventually_ge_atTop (2*C),
    ht.eventually_ge_atTop (m:ℝ)] with n hn hL hmL
  change 2*C ≤ Real.log n at hL
  change (m:ℝ) ≤ Real.log n at hmL
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl1 := h1.trans hmL
  have hl : 0 < Real.log n := by linarith
  have aux (u v : ℕ) (hu : 0 < u) (hup : (u:ℝ) ≤ (Real.log n)^3)
      (hv : v < u) (hvu : v.Coprime u) :
      (n:ℝ)/(2*u.totient) ≤ mass n u v ∧ mass n u v ≤ 2*(n:ℝ)/u.totient := by
    have a := abs_le.mp (hX n hn u hu hup v hv hvu)
    have hp : (0:ℝ) < u.totient := by exact_mod_cast Nat.totient_pos.mpr hu
    have htu : (u.totient:ℝ) ≤ u := by exact_mod_cast Nat.totient_le u
    have hmul := mul_le_mul hL (htu.trans hup) hp.le hl.le
    have herr : C*n/(Real.log n)^4 ≤ (n:ℝ)/(2*u.totient) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α:=ℝ) n)]
    have hnn : 0 ≤ (n:ℝ)/(u.totient:ℝ) := by positivity
    rw [show (n:ℝ)/(2*u.totient)=(n:ℝ)/u.totient/2 by ring] at herr
    constructor
    · rw [show (n:ℝ)/(2*u.totient)=(n:ℝ)/u.totient/2 by ring]
      linarith only [a.1,herr]
    · rw [mul_div_assoc]
      linarith only [a.2,herr,hnn]
  have lo := (aux m b hm (hmL.trans (le_self_pow₀ hl1 (by decide : (3:ℕ) ≠ 0))) hb hco).1
  refine ⟨lo,?_⟩
  intro q hq hmq hqq r hr hrc
  obtain ⟨a,ha,hb'⟩ := Nat.chineseRemainder hmq b r
  let z := a % (m*q)
  have hz : z < m*q := Nat.mod_lt _ (Nat.mul_pos hm hq.pos)
  have hzm : z % m = b := by
    rw [show z = a % (m*q) from rfl,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),show a % m = b % m from ha,Nat.mod_eq_of_lt hb]
  have hzq : z % q = r := by
    rw [show z = a % (m*q) from rfl,Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),show a % q = r % q from hb',Nat.mod_eq_of_lt hr]
  have hzc : z.Coprime (m*q) := by
    apply Nat.Coprime.mul_right
    · unfold Nat.Coprime; rw [Nat.gcd_comm,Nat.gcd_rec,hzm];exact hco
    · unfold Nat.Coprime; rw [Nat.gcd_comm,Nat.gcd_rec,hzq];exact hrc
  have he : (cls n m b).filter (fun k => k % q=r) = cls n (m*q) z := by
    ext k
    simp only [cls,mem_filter,and_assoc]
    rw [← hzm,← hzq]
    exact and_congr_right fun _ => (Nat.modEq_and_modEq_iff_modEq_mul (a:=k) (b:=z) hmq).trans
      (by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hz])
  rw [he]
  have up := (aux (m*q) z (Nat.mul_pos hm hq.pos) (by
    rw [Nat.cast_mul,show (Real.log n)^3=Real.log n*(Real.log n)^2 by ring]
    exact mul_le_mul hmL hqq (by positivity) hl.le) hz hzc).2
  rw [Nat.totient_mul hmq,Nat.totient_prime hq,Nat.cast_mul,Nat.cast_sub hq.one_lt.le,Nat.cast_one] at up
  apply up.trans
  have hp : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 8)) (by positivity : (0:ℝ) ≤ q))
  have hx : (0:ℝ) < q-1 := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)]
end
end Budget9

open Finset Filter
namespace Budget9
noncomputable section
def lowFactors (F : ℕ → ℕ) (B n k : ℕ) := (F k).primeFactors.filter
  (fun q => B < q ∧ (q:ℝ) ≤ (Real.log n)^2)

theorem avg_bound (ap : UniformMass)
    (sqbound : ∀ B : ℕ, 0<B → ∀ S : Finset ℕ, (∀ q ∈ S, B < q) →
      (∑ q ∈ S, (1:ℝ)/q/q) ≤ 1/(B:ℝ))
    (F : ℕ → ℕ) (D B m b : ℕ) (hB : 0 < B) (hm : 0 < m) (hb : b < m)
    (hco : b.Coprime m) (hfac : ∀ p ∈ m.primeFactors, p ≤ B)
    (roots : ∀ q : ℕ, q.Prime → ∃ R : Finset ℕ, R.card ≤ D ∧
      (∀ r ∈ R, r < q ∧ r.Coprime q) ∧ ∀ k : ℕ, q ∣ F k → k % q ∈ R) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/(2*m.totient) ≤ mass n m b ∧
      (∑ k ∈ cls n m b, wt k * ∑ q ∈ lowFactors F B n k, (1:ℝ)/q) ≤
        8*D*mass n m b*(1/B) := by
  filter_upwards [ap_comparison ap m b hm hb hco] with n hn
  refine ⟨hn.1,?_⟩
  let S := cls n m b
  let U := S.biUnion (lowFactors F B n)
  have pos : 0 ≤ mass n m b := (by positivity : (0:ℝ) ≤ n/(2*(m.totient:ℝ))).trans hn.1
  have hu (q : ℕ) (hq : q ∈ U) : q.Prime ∧ B < q ∧ (q:ℝ) ≤ (Real.log n)^2 := by
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  have bound (q : ℕ) (hq : q ∈ U) :
      (∑ k ∈ S, if q ∈ lowFactors F B n k then wt k*(1/(q:ℝ)) else 0)
      ≤ 8*D*mass n m b*(1/(q:ℝ)/q) := by
    obtain ⟨hqp,hqB,hqL⟩ := hu q hq
    have hmq : m.Coprime q := by
      rw [Nat.coprime_comm,hqp.coprime_iff_not_dvd]
      intro h
      exact hqB.not_ge (hfac q (Nat.mem_primeFactors.mpr ⟨hqp,h,hm.ne'⟩))
    obtain ⟨R,hcard,hR,hr⟩ := roots q hqp
    have upper (r : ℕ) (h : r∈R) := hn.2 q hqp hmq hqL r (hR r h).1 (hR r h).2
    calc
      _ ≤ ∑ k ∈ S, ∑ r ∈ R, if k % q=r then wt k*(1/(q:ℝ)) else 0 := by
        apply sum_le_sum
        intro k hk
        have nonneg (r : ℕ) (_ : r∈R) : 0 ≤ if k % q=r then wt k*(1/(q:ℝ)) else 0 :=
          by split <;> [exact mul_nonneg (wt_nn k) (by positivity);exact le_rfl]
        split_ifs with h
        · have hrk := hr k (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
          simpa only [ite_true] using single_le_sum nonneg hrk
        · exact sum_nonneg nonneg
      _ = ∑ r ∈ R, (∑ k ∈ S.filter (fun k => k % q=r), wt k)*(1/(q:ℝ)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        rw [sum_mul,sum_filter]
      _ ≤ ∑ _r ∈ R, (8*mass n m b/q)*(1/(q:ℝ)) := by
        exact sum_le_sum fun r h => mul_le_mul_of_nonneg_right (upper r h) (by positivity)
      _ ≤ (D:ℝ)*((8*mass n m b/q)*(1/(q:ℝ))) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ k ∈ S, ∑ q ∈ U, if q ∈ lowFactors F B n k then wt k*(1/(q:ℝ)) else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [mul_sum,← sum_filter]
      have he : U.filter (fun q => q ∈ lowFactors F B n k) = lowFactors F B n k := by
        ext q
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_biUnion.mpr ⟨k,hk,h⟩,h⟩⟩
      rw [he]
    _ ≤ ∑ q ∈ U, 8*D*mass n m b*(1/(q:ℝ)/q) := by rw [sum_comm];exact sum_le_sum bound
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sqbound B hB U (fun q h => (hu q h).2.1)) (by positivity)
end
end Budget9

namespace Budget9
open Finset Filter

theorem large_recip (D : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 0 < y → y ≤ (n+1)^D →
      (∑ q ∈ y.primeFactors.filter (fun q : ℕ => (Real.log n)^2 < (q:ℝ)), (1:ℝ)/q) ≤ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hlim.eventually (eventually_ge_atTop (2*(D:ℝ)/(ε*Real.log 2)))] with n hn hbig
  intro y hy hpow
  let S := y.primeFactors.filter (fun q : ℕ => (Real.log n)^2 < (q:ℝ))
  have hprod : 2^y.primeFactors.card ≤ y := by
    calc
      _ = ∏ _q ∈ y.primeFactors, (2:ℕ) := by rw [prod_const]
      _ ≤ ∏ q ∈ y.primeFactors, q :=
        prod_le_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
      _ ≤ _ := Nat.le_of_dvd hy y.prod_primeFactors_dvd
  have hn2 : n+1 ≤ n^2 := by nlinarith
  have hcard : 2^S.card ≤ n^(2*D) := by
    calc
      _ ≤ 2^y.primeFactors.card := Nat.pow_le_pow_right (by decide) (card_le_card (show S ⊆ y.primeFactors from filter_subset _ _))
      _ ≤ (n+1)^D := hprod.trans hpow
      _ ≤ (n^2)^D := Nat.pow_le_pow_left hn2 _
      _ = _ := (pow_mul n 2 D).symm
  have hc' : (2:ℝ)^S.card ≤ (n:ℝ)^(2*D) := by exact_mod_cast hcard
  have hc := Real.log_le_log (by positivity) hc'
  rw [Real.log_pow,Real.log_pow] at hc
  push_cast at hc
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hbig' : 2*(D:ℝ) ≤ Real.log n * (ε*Real.log 2) := (div_le_iff₀ (by positivity)).mp hbig
  have hbound : (S.card:ℝ) ≤ ε * (Real.log n)^2 := by
    apply le_of_mul_le_mul_right _ hl2
    linarith only [hc,mul_le_mul_of_nonneg_right hbig' hln.le]
  calc
    _ ≤ ∑ _q ∈ S, (1:ℝ)/(Real.log n)^2 := by
      apply sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le (by positivity) (mem_filter.mp hq).2.le
    _ ≤ ε := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact (div_le_iff₀ (by positivity)).mpr hbound

theorem recip_sq (B : ℕ) (hb : 0<B) (S : Finset ℕ) (hs : ∀ q ∈ S, B < q) :
    (∑ q ∈ S, (1:ℝ)/q/q) ≤ 1/(B:ℝ) := by
  induction S using Finset.induction_on_min generalizing B with
  | empty => rw [sum_empty]; positivity
  | insert a s hmin ih =>
    have hba := hs a (mem_insert_self _ _)
    have ha := hb.trans hba
    rw [sum_insert (fun h => (lt_irrefl a) (hmin a h))]
    refine (add_le_add le_rfl (ih a ha hmin)).trans ?_
    have hb' : (0:ℝ) < B := by exact_mod_cast hb
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hgap : (B:ℝ) + 1 ≤ a := by exact_mod_cast hba
    field_simp
    nlinarith only [hgap,mul_le_mul_of_nonneg_left hgap ha'.le]
end Budget9

open Finset Filter
namespace Budget9
noncomputable section
theorem select_prime (ap : UniformMass) (F : ℕ → ℕ) (D B m b T : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hB : 0 < B) (hBD : 8*(D:ℝ)*(1/B) ≤ ε/4)
    (hm : 0 < m) (hb : b < m) (hco : b.Coprime m) (hfac : ∀ p ∈ m.primeFactors, p ≤ B)
    (roots : ∀ q : ℕ, q.Prime → ∃ R : Finset ℕ, R.card ≤ D ∧
      (∀ r ∈ R, r < q ∧ r.Coprime q) ∧ ∀ k : ℕ, q ∣ F k → k % q ∈ R)
    (growth : ∀ k, 0 < F k ∧ F k ≤ (k+1)^D) :
    ∃ k : ℕ, T < k ∧ k.Prime ∧ k ≡ b [MOD m] ∧
      (∑ q ∈ (F k).primeFactors.filter (fun q => B < q), (1:ℝ)/q) < ε := by
  let Z := ∑ k ∈ range (T+1), wt k
  have ev := avg_bound ap recip_sq F D B m b hB hm hb hco hfac roots
  have ev' := large_recip D (ε/2) (by positivity)
  obtain ⟨n,⟨hlo,havg⟩,htail,hn⟩ :=
    (ev.and (ev'.and ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop ((2*m.totient:ℝ)*(2*Z)))))).exists
  change 2*m.totient*(2*Z) < (n:ℝ) at hn
  have hφ : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hmass : 2*Z < mass n m b := lt_of_lt_of_le ((lt_div_iff₀ (by positivity)).mpr
    (by linarith only [hn])) hlo
  have hz : 0 ≤ Z := sum_nonneg (fun k _ => wt_nn k)
  have pos : 0 ≤ mass n m b := by linarith only [hz,hmass]
  let S := cls n m b
  let W := S.filter (fun k => T < k)
  have hcut : (∑ k ∈ S.filter (fun k => ¬ T < k), wt k) ≤ Z := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp (mem_filter.mp hk).2))
    · exact fun i _ _ => wt_nn i
  have hw : mass n m b / 2 < ∑ k ∈ W, wt k := by
    have h := sum_filter_add_sum_filter_not S (fun k => T < k) wt
    change (∑ k ∈ W, wt k) + _ = mass n m b at h
    linarith only [hcut,hmass,h]
  by_contra! hno
  have small (k : ℕ) (hk : k∈W) :
      wt k * (ε/2) ≤ wt k * ∑ q ∈ lowFactors F B n k, (1:ℝ)/q := by
    by_cases hp : k.Prime
    · obtain ⟨ha,hkT⟩ := mem_filter.mp hk
      obtain ⟨hkn,hkb⟩ := mem_filter.mp ha
      have he := hno k hkT hp (show k % m = b % m by rw [hkb,Nat.mod_eq_of_lt hb])
      have ht := htail (F k) (growth k).1 ((growth k).2.trans
        (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hkn))) D))
      have hsplit := sum_filter_add_sum_filter_not ((F k).primeFactors.filter (fun q => B < q))
        (fun q : ℕ => (q:ℝ) ≤ (Real.log n)^2) (fun q => (1:ℝ)/q)
      simp only [filter_filter,not_le] at hsplit
      have hle : (∑ q ∈ (F k).primeFactors.filter (fun q : ℕ =>
          B < q ∧ (Real.log n)^2 < (q:ℝ)), (1:ℝ)/q) ≤ ε/2 := by
        apply le_trans _ ht
        exact sum_le_sum_of_subset_of_nonneg (fun q hq => mem_filter.mpr
          ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2⟩) (by intros;positivity)
      apply mul_le_mul_of_nonneg_left _ (wt_nn k)
      unfold lowFactors
      linarith only [hsplit,he,hle]
    · simp [wt,hp]
  have hres := (sum_le_sum small).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun k => T < k) S) (fun k _ _ => mul_nonneg (wt_nn k)
      (sum_nonneg (fun q _ => by positivity))))
  rw [← sum_mul] at hres
  have hfin := hres.trans havg
  linarith only [hfin,mul_lt_mul_of_pos_right hw hε,mul_le_mul_of_nonneg_right hBD pos]
end
end Budget9

namespace Budget9
open Finset

theorem succ_roots (q : ℕ) (hq : q.Prime) :
    ∃ R : Finset ℕ, R.card ≤ 1 ∧ (∀ r ∈ R, r < q ∧ r.Coprime q) ∧
      ∀ n : ℕ, q ∣ n+1 → n % q ∈ R := by
  let _ : Fact q.Prime := ⟨hq⟩
  refine ⟨{(-1 : ZMod q).val},by rw [card_singleton],?_,?_⟩
  · intro r hr
    obtain rfl := mem_singleton.mp hr
    exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime (Units.mk0 (-1 : ZMod q) (neg_ne_zero.mpr one_ne_zero))⟩
  · intro n hn
    have e := (ZMod.natCast_eq_zero_iff (n+1) q).mpr hn
    rw [Nat.cast_add,Nat.cast_one] at e
    rw [mem_singleton,← ZMod.val_natCast,eq_neg_of_add_eq_zero_left e]

theorem geom_roots (D : ℕ) (hD : 2 ≤ D) (q : ℕ) (hq : q.Prime) :
    ∃ R : Finset ℕ, R.card ≤ D ∧ (∀ r ∈ R, r < q ∧ r.Coprime q) ∧
      ∀ n : ℕ, q ∣ (∑ i ∈ range D, n^i) → n % q ∈ R := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hD0 : 0 < D := by omega
  let M := Polynomial.nthRoots D (1 : ZMod q)
  refine ⟨M.toFinset.image ZMod.val,?_,?_,?_⟩
  · exact card_image_le.trans (M.toFinset_card_le.trans (Polynomial.card_nthRoots D _))
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    have he : x^D = 1 := (Polynomial.mem_nthRoots hD0).mp (Multiset.mem_toFinset.mp hx)
    have hx0 : x ≠ 0 := by
      intro h
      rw [h,zero_pow hD0.ne'] at he
      exact zero_ne_one he
    exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime (Units.mk0 x hx0)⟩
  · intro n hn
    have e := (ZMod.natCast_eq_zero_iff (∑ i ∈ range D, n^i) q).mpr hn
    simp only [Nat.cast_sum,Nat.cast_pow] at e
    have h := geom_sum_mul (n : ZMod q) D
    rw [e,zero_mul] at h
    exact mem_image.mpr ⟨n,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_nthRoots hD0).mpr (sub_eq_zero.mp h.symm)),ZMod.val_natCast q n⟩

theorem succ_growth (n : ℕ) : 0 < n+1 ∧ n+1 ≤ (n+1)^1 := by simp

theorem geom_growth (D : ℕ) (hD : 2 ≤ D) (n : ℕ) :
    0 < (∑ i ∈ range D, n^i) ∧ (∑ i ∈ range D, n^i) ≤ (n+1)^D := by
  have up (k : ℕ) : (∑ i ∈ range k, n^i) ≤ (n+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [geom_sum_succ,pow_succ',add_mul,one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_iff_ne_zero.mpr
        (pow_ne_zero k (Nat.succ_ne_zero n)))
  refine ⟨?_,up D⟩
  cases D with
  | zero => omega
  | succ k => rw [geom_sum_succ];exact Nat.succ_pos _
end Budget9

namespace Budget9
open Finset

theorem crt_select (B : ℕ) (a h : ℕ → ℕ)
    (ha : ∀ p : ℕ, p.Prime → p ≤ B → (a p).Coprime (p ^ h p))
    (_hh : ∀ p : ℕ, p.Prime → p ≤ B → 0 < h p) :
    ∃ m b : ℕ, 0 < m ∧ b < m ∧ b.Coprime m ∧
      (∀ p ∈ m.primeFactors, p ≤ B) ∧
      ∀ Q : ℕ, Q ≡ b [MOD m] → ∀ p : ℕ, p.Prime → p ≤ B → Q ≡ a p [MOD p ^ h p] := by
  have aux (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ B) :
      ∃ m b : ℕ, 0 < m ∧ b < m ∧ b.Coprime m ∧
        (∀ p ∈ m.primeFactors, p ∈ S) ∧
        ∀ Q : ℕ, Q ≡ b [MOD m] → ∀ p ∈ S, Q ≡ a p [MOD p ^ h p] := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨1, 0, by decide, by decide, by decide, by simp, by simp⟩
    | @insert p S hp ih =>
      obtain ⟨hpr, hpB⟩ := hs p (mem_insert_self p S)
      obtain ⟨m,b,hm,hb,hcop,hfac,hres⟩ :=
        ih (fun q hq => hs q (mem_insert_of_mem hq))
      have hpm : ¬ p ∣ m := fun hd =>
        hp (hfac p ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hpr,hd⟩))
      have hc : m.Coprime (p ^ h p) := hpr.coprime_pow_of_not_dvd hpm
      have hpw : 0 < p ^ h p := Nat.pow_pos hpr.pos
      let c := Nat.chineseRemainder hc b (a p)
      refine ⟨m * p ^ h p,c.val,Nat.mul_pos hm hpw,
        Nat.chineseRemainder_lt_mul hc b (a p) hm.ne' hpw.ne',?_,?_,?_⟩
      · apply Nat.Coprime.mul_right
        · exact Nat.coprime_iff_gcd_eq_one.mpr (c.property.1.gcd_eq.trans hcop.gcd_eq_one)
        · exact Nat.coprime_iff_gcd_eq_one.mpr (c.property.2.gcd_eq.trans (ha p hpr hpB).gcd_eq_one)
      · intro q hq
        obtain ⟨hqr,hqd,_⟩ := Nat.mem_primeFactors.mp hq
        rcases hqr.dvd_mul.mp hqd with hm'|hp'
        · exact mem_insert_of_mem (hfac q ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hqr,hm'⟩))
        · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqr hpr).mp
            (hqr.dvd_of_dvd_pow hp')))
      · intro Q hQ q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact (Nat.ModEq.of_dvd (dvd_mul_left _ _) hQ).trans c.property.2
        · exact hres Q ((Nat.ModEq.of_dvd (dvd_mul_right _ _) hQ).trans c.property.1) q hq
  let S := (range (B+1)).filter Nat.Prime
  have spec (p : ℕ) : p ∈ S ↔ p.Prime ∧ p ≤ B := by
    simp only [S,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]
  obtain ⟨m,b,hm,hb,hc,hfac,hres⟩ := aux S (fun p hp => (spec p).mp hp)
  exact ⟨m,b,hm,hb,hc,fun p hp => ((spec p).mp (hfac p hp)).2,
    fun Q hQ p hpr hpb => hres Q hQ p ((spec p).mpr ⟨hpr,hpb⟩)⟩

end Budget9

namespace Budget9

theorem exactLift_mul (p x L t : ℕ) (hp : p.Prime) (hL : 2 ≤ L)
    (ht : ¬ p ∣ t) (hx : p^(L-1) ∣ x-1) (hx' : ¬ p^L ∣ x-1) :
    p^(L-1) ∣ x^t-1 ∧ ¬ p^L ∣ x^t-1 := by
  have hx1 : 1 ≤ x := by
    by_contra! hn
    have he : x = 0 := by omega
    simp [he] at hx'
  have hxp : p ∣ x-1 := (dvd_pow_self p (by omega : L-1 ≠ 0)).trans hx
  have hxmod : x ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hx1).mpr hxp).symm
  have hsum (m : ℕ) : (∑ i ∈ Finset.range m, x ^ i) ≡ m [MOD p] := by
    induction m with
    | zero => simp [Nat.ModEq]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (by simpa only [one_pow] using hxmod.pow m)
  have hcop : (p^L).Coprime (∑ i ∈ Finset.range t, x ^ i) := by
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact ht (Nat.modEq_zero_iff_dvd.mp ((hsum t).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  rw [← geom_sum_mul_of_one_le hx1]
  exact ⟨dvd_mul_of_dvd_right hx _, fun h => hx' (hcop.dvd_of_dvd_mul_left h)⟩

theorem exactLift (p D L : ℕ) (hp : p.Prime) (hD : 2 < D) (hdiv : D ∣ p-1) (hL : 2 ≤ L) :
    ∃ a : ℕ, a.Coprime (p^L) ∧ ∀ Q : ℕ, Q ≡ a [MOD p^L] →
      (∀ k : ℕ, 0 < k → k < D → Q^k % p ≠ 1) ∧ Q^D % p = 1 ∧
      p^(L-1) ∣ Q^D - 1 ∧ ¬ p^L ∣ Q^D - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hdpos : D ≠ 0 := by omega
  have hdp : ¬ p ∣ D := by
    intro h
    have := Nat.le_of_dvd (show 0 < p-1 by omega) (h.trans hdiv)
    omega
  obtain ⟨ρ,_,hmin,hord⟩ :=
    Conjectures.OddPerfect.SingleDeficitSeeds_aux.exists_prim_root p D hp hdiv
  have hρ : 1 ≤ ρ := by
    by_contra! h
    have : ρ = 0 := by omega
    simp [this,zero_pow hdpos] at hord
  have hpρ : ¬ p ∣ ρ := by
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd (dvd_pow hd hdpos)
    rw [hz] at hord
    contradiction
  let y := ρ^(p^L)
  have hy0 : y ≡ ρ [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [show y = ρ^(p^L) from rfl,Nat.cast_pow,ZMod.pow_card_pow]
  have hy1 : y^D ≡ 1 [MOD p^L] := by
    have hmod : 1 ≡ ρ^D [MOD p] := by
      change 1 % p = ρ^D % p
      rw [Nat.mod_eq_of_lt hp.one_lt,hord]
    obtain ⟨z,hz⟩ := (Nat.modEq_iff_exists_eq_add (one_le_pow₀ hρ)).mp hmod
    dsimp [y]
    rw [pow_right_comm,hz]
    exact pow_pow_modEq_one _ _ _
  let u := 1+p^(L-1)
  have hu0 : u ≡ 1 [MOD p] := Nat.add_modEq_left_iff.mpr (dvd_pow_self _ (by omega))
  have hu1 : p^(L-1) ∣ u-1 := by simp [u]
  have hu2 : ¬ p^L ∣ u-1 := by
    simp only [u,Nat.add_sub_cancel_left]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) (pow_lt_pow_right₀ hp.one_lt (by omega))
  obtain ⟨hu,hu'⟩ := exactLift_mul p u L D hp hL hdp hu1 hu2
  have ha : y*u ≡ ρ [MOD p] := by simpa only [mul_one] using hy0.mul hu0
  have hc : (y*u).Coprime p := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    exact fun hd => hpρ (Nat.modEq_zero_iff_dvd.mp (ha.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  refine ⟨y*u,hc.pow_right L,?_⟩
  intro Q hQ
  have hQr : Q ≡ ρ [MOD p] := (Nat.ModEq.of_dvd (dvd_pow_self p (by omega)) hQ).trans ha
  have hQpos : 1 ≤ Q := by
    by_contra! h
    have : Q = 0 := by omega
    rw [this] at hQr
    exact hpρ (Nat.modEq_zero_iff_dvd.mp hQr.symm)
  have hQu : Q^D ≡ u^D [MOD p^L] := by
    apply (hQ.pow D).trans
    rw [mul_pow]
    simpa only [one_mul] using hy1.mul_right (u^D)
  have huD : 1 ≤ u^D := one_le_pow₀ (by unfold u; omega)
  have hQD : 1 ≤ Q^D := one_le_pow₀ hQpos
  refine ⟨fun k hk hk' => ?_,?_,?_,?_⟩
  ·
    rw [show Q^k % p = ρ^k % p from hQr.pow k]
    exact hmin k hk hk'
  · exact Eq.trans (show Q^D % p = ρ^D % p from hQr.pow D) hord
  · exact (Nat.modEq_iff_dvd' hQD).mp (((Nat.modEq_iff_dvd' huD).mpr hu).trans
      (Nat.ModEq.of_dvd (pow_dvd_pow p (by omega : L-1 ≤ L)) hQu.symm))
  · exact fun hd => hu' ((Nat.modEq_iff_dvd' huD).mp (((Nat.modEq_iff_dvd' hQD).mpr hd).trans hQu))

end Budget9

namespace Budget9
open Finset

theorem pay_product {A : Finset ℕ} {L z : ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p)
    (hd : ∀ p ∈ A, p^(L-1) ∣ z) :
    ∏ p ∈ A, p^(L-1) ∣ z := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    rw [prod_insert hp]
    have hcop : (p^(L-1)).Coprime (∏ q ∈ A, q^(L-1)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes (hA p (mem_insert_self _ _))
        (hA q (mem_insert_of_mem hq))).mpr (fun he => hp (he.symm ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self _ _))
      (ih (fun q hq => hA q (mem_insert_of_mem hq)) (fun q hq => hd q (mem_insert_of_mem hq)))

theorem pay_select (A : Finset ℕ) (D L B : ℕ) (hD : D.Prime) (hD2 : 2 < D)
    (hL : L.Prime) (hLB : L ≤ B)
    (hA : ∀ p ∈ A, p.Prime ∧ D < p ∧ p ≡ 1 [MOD D]) (hAL : ∀ p ∈ A, p < L) :
    ∃ m b : ℕ, 0 < m ∧ b < m ∧ b.Coprime m ∧
      (∀ p ∈ m.primeFactors, p ≤ B) ∧
      ∀ Q : ℕ, B < Q → Q.Prime → Q ≡ b [MOD m] →
        ∃ v : ℕ, (∑ i ∈ range D, Q^i) = (∏ p ∈ A, p^(L-1))*v ∧
          (∀ q ∈ v.primeFactors, B < q) ∧ ∀ p ∈ A, ∀ k : ℕ, 0 < k → k < D → Q^k % p ≠ 1 := by
  classical
  have hL2 := hL.two_le
  have ex (p : ℕ) : ∃ a : ℕ, a.Coprime (p^L) ∧
      (p ∈ A → ∀ Q : ℕ, Q ≡ a [MOD p^L] →
        (∀ k : ℕ, 0 < k → k < D → Q^k % p ≠ 1) ∧ Q^D % p = 1 ∧
        p^(L-1) ∣ Q^D - 1 ∧ ¬ p^L ∣ Q^D - 1) ∧
      (p ∉ A → a = if p = D then 2 else 1) := by
    by_cases hpa : p ∈ A
    · obtain ⟨hp,_,hpm⟩ := hA p hpa
      have hd := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hpm.symm
      obtain ⟨a,hc,ha⟩ := exactLift p D L hp hD2 hd hL2
      exact ⟨a,hc,fun _ => ha,fun hn => (hn hpa).elim⟩
    · refine ⟨if p = D then 2 else 1,?_,fun h => (hpa h).elim,fun _ => rfl⟩
      split
      · subst p
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm,hD.coprime_iff_not_dvd]
        exact Nat.not_dvd_of_pos_of_lt (by decide) hD2
      · exact Nat.coprime_one_left _
  choose a ha using ex
  obtain ⟨m,b,hm,hb,hc,hf,hr⟩ :=
    crt_select B a (fun _ => L) (fun p _ _ => (ha p).1) (fun _ _ _ => hL.pos)
  refine ⟨m,b,hm,hb,hc,hf,?_⟩
  intro Q _ hQ hQb
  have hQa (p : ℕ) (hp : p ∈ A) := (ha p).2.1 hp Q
    (hr Q hQb p (hA p hp).1 ((hAL p hp).le.trans hLB))
  have hQ1 := hQ.one_lt.le
  let Z := ∑ i ∈ range D, Q^i
  have hZ : Z*(Q-1) = Q^D-1 := geom_sum_mul_of_one_le hQ1 D
  have hd (p : ℕ) (hpa : p ∈ A) : p^(L-1) ∣ Z := by
    have hnp : ¬ p ∣ Q - 1 := by
      intro hv
      have he := ((Nat.modEq_iff_dvd' hQ1).mpr hv).symm
      apply (hQa p hpa).1 1 (by decide) (by omega)
      rw [pow_one,show Q % p = 1 % p from he,Nat.mod_eq_of_lt (hA p hpa).1.one_lt]
    have hcop := ((hA p hpa).1.coprime_iff_not_dvd.mpr hnp).pow_left (L-1)
    exact hcop.dvd_of_dvd_mul_right (hZ.symm ▸ (hQa p hpa).2.2.1)
  obtain ⟨v,hv⟩ := pay_product (fun p hp => (hA p hp).1) hd
  refine ⟨v,hv,?_,fun p hp => (hQa p hp).1⟩
  intro q hq
  obtain ⟨hqpr,hqv,_⟩ := Nat.mem_primeFactors.mp hq
  by_contra! hqB
  by_cases hqa : q ∈ A
  · have hqZ : q^L ∣ Z := by
      rw [hv,show L = L-1+1 from (Nat.sub_add_cancel hL.pos).symm]
      rw [pow_succ,Nat.add_sub_cancel]
      exact mul_dvd_mul (dvd_prod_of_mem (fun p : ℕ => p^(L-1)) hqa) hqv
    exact (hQa q hqa).2.2.2 (hZ ▸ dvd_mul_of_dvd_left hqZ (Q-1))
  have hvZ : q ∣ Z := hv.symm ▸ dvd_mul_of_dvd_right hqv _
  have hrq : Q ≡ a q [MOD q] :=
    Nat.ModEq.of_dvd (dvd_pow_self q hL.pos.ne') (hr Q hQb q hqpr hqB)
  rw [(ha q).2.2 hqa] at hrq
  by_cases he : q = D
  · subst q
    rw [ite_eq_left rfl] at hrq
    have hqZ : D ∣ Q^D-1 := hZ ▸ dvd_mul_of_dvd_left hvZ (Q-1)
    have hQr : Q^D ≡ 1 [MOD D] := ((Nat.modEq_iff_dvd' (one_le_pow₀ hQ1)).mpr hqZ).symm
    have hF : Q^D ≡ Q [MOD D] := by
      let : Fact D.Prime := ⟨hD⟩
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_pow,ZMod.pow_card]
    have hh : 2 % D = 1 % D := (hF.trans hrq).symm.trans hQr
    rw [Nat.mod_eq_of_lt hD2,Nat.mod_eq_of_lt hD.one_lt] at hh
    contradiction
  · rw [ite_eq_right he] at hrq
    have hsum (k : ℕ) : (∑ i ∈ range k, Q^i) ≡ k [MOD q] := by
      induction k with
      | zero => simp [Nat.ModEq]
      | succ k ih =>
        rw [sum_range_succ]
        exact ih.add (by simpa only [one_pow] using hrq.pow k)
    exact he ((Nat.prime_dvd_prime_iff_eq hqpr hD).mp
      (Nat.modEq_zero_iff_dvd.mp ((hsum D).symm.trans (Nat.modEq_zero_iff_dvd.mpr hvZ))))

end Budget9

namespace Budget9

theorem euler_class10 (D Q B t : ℕ) (hD : 2 < D) (hQ : Q.Prime) (hq : 2 < Q) (hb : Q ≤ B)
    (ht : t.Prime) (ht2 : 2 < t) (htq : t < Q) :
    ∃ m b : ℕ, 0 < m ∧ b < m ∧ b.Coprime m ∧ (∀ p ∈ m.primeFactors, p ≤ B) ∧
      ∀ e : ℕ, e ≡ b [MOD m] → e % 4 = 1 ∧
        ∃ w : ℕ, e + 1 = 2 * Q^(D-1) * (t*w) ∧ ∀ p ∈ w.primeFactors, B < p := by
  let a (p : ℕ) := if p = Q then Q^(D-1) - 1 else if p = t then t-1 else 1
  let h (p : ℕ) := if p = Q then D else 2
  have hQpos : 1 ≤ Q^(D-1) := Nat.pow_pos hQ.pos
  have hQdvd : Q ∣ Q^(D-1) := dvd_pow_self _ (by omega)
  have ha (p : ℕ) (hp : p.Prime) (_ : p ≤ B) : (a p).Coprime (p ^ h p) := by
    apply hp.coprime_pow_of_not_dvd
    by_cases heq : p = Q
    · subst p
      simp only [a,ite_eq_left rfl]
      intro hd
      have h : Q ∣ Q^(D-1) - 1 + 1 := by rwa [Nat.sub_add_cancel hQpos]
      exact hQ.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)
    · by_cases hpt : p = t
      · subst p
        simp only [a,ite_eq_right heq]
        intro hd
        have h : t ∣ t - 1 + 1 := by rw [Nat.sub_add_cancel ht.pos]
        exact ht.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)
      · simpa only [a,ite_eq_right heq,ite_eq_right hpt] using hp.not_dvd_one
  obtain ⟨m,b,hm,hb',hc,hfac,hres⟩ :=
    crt_select B a h ha (by intro p _ _; unfold h; split <;> omega)
  refine ⟨m,b,hm,hb',hc,hfac,?_⟩
  intro e he
  have h4 : e ≡ 1 [MOD 4] := by
    have h2 := hres e he 2 Nat.prime_two (by omega)
    simpa only [h,a,ite_eq_right (show 2 ≠ Q by omega),ite_eq_right (show 2 ≠ t by omega),show (2 : ℕ)^2 = 4 by rfl] using h2
  have heq : e + 1 ≡ Q^(D-1) [MOD Q^D] := by
    have hh := (hres e he Q hQ hb).add_right 1
    simpa only [h,a,ite_eq_left rfl,Nat.sub_add_cancel hQpos] using hh
  have h2e : 2 ∣ e+1 := ((h4.add_right 1).dvd_iff (show 2 ∣ 4 by decide)).mpr (by decide)
  have hqe : Q^(D-1) ∣ e+1 := (heq.dvd_iff (Nat.pow_dvd_pow Q (Nat.sub_le D 1))).mpr dvd_rfl
  have hc2 : Nat.Coprime 2 (Q^(D-1)) :=
    (Nat.coprime_primes Nat.prime_two hQ |>.mpr (by omega)).pow_right _
  have het : e + 1 ≡ t [MOD t^2] := by
    have hh := (hres e he t ht (by omega)).add_right 1
    simpa only [h,a,ite_eq_right htq.ne,ite_true,Nat.sub_add_cancel ht.pos] using hh
  have hte : t ∣ e+1 := (het.dvd_iff (dvd_pow_self t (by decide))).mpr dvd_rfl
  have hct : Nat.Coprime (2 * Q^(D-1)) t :=
    ((Nat.coprime_primes Nat.prime_two ht).mpr ht2.ne).mul_left
      (((Nat.coprime_primes hQ ht).mpr htq.ne').pow_left _)
  obtain ⟨w,hw⟩ := hct.mul_dvd_of_dvd_of_dvd (hc2.mul_dvd_of_dvd_of_dvd h2e hqe) hte
  rw [Nat.mul_assoc (2 * Q^(D-1))] at hw
  refine ⟨h4,w,hw,?_⟩
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases hpt : p = t
  · subst p
    have hfull : t^2 ∣ e+1 := by
      rw [hw,pow_two]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left t hpd) _
    have hsmall : t^2 ∣ t := (het.dvd_iff dvd_rfl).mp hfull
    exact False.elim ((Nat.not_dvd_of_pos_of_lt ht.pos
      (show t < t^2 by rw [pow_two]; simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left ht.one_lt ht.pos)) hsmall)
  have hpd := dvd_mul_of_dvd_right hpd t
  apply Nat.lt_of_not_ge
  intro hpB
  by_cases hpq : p = Q
  · subst p
    have hfull : Q^D ∣ e+1 := by
      rw [hw, Nat.mul_assoc, show Q^D = Q^(D-1) * Q by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ D)]]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left _ hpd) _
    have hsub := (heq.dvd_iff (dvd_refl _)).mp hfull
    have hl := (Nat.pow_dvd_pow_iff_le_right hq.le).mp hsub
    omega
  by_cases hp2 : p = 2
  · subst p
    have hfull : 4 ∣ e+1 := by
      rw [hw,Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_right hpd _)
    exact (by decide : ¬ (4 : ℕ) ∣ 1 + 1) (((h4.add_right 1).dvd_iff dvd_rfl).mp hfull)
  have hpe : p ∣ e+1 := hw ▸ dvd_mul_of_dvd_right hpd _
  have hpcon : e ≡ 1 [MOD p^2] := by
    simpa only [h,a,ite_eq_right hpq,ite_eq_right hpt] using hres e he p hpr hpB
  have hpdiv : p ∣ 2 := ((hpcon.add_right 1).dvd_iff (dvd_pow_self p (by decide))).mp hpe
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hpdiv)

end Budget9

namespace Budget9
open Finset Filter

theorem progression_diverges_of_ap
    (ap : ∀ (q b : ℕ), 0 < q → b < q → b.Coprime q →
      ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → X / 250 ≤ H → H ≤ 2 * X →
        (H : ℝ) / (2 * (q.totient : ℝ) * Real.log (3 * (X : ℝ))) ≤
          (((Ico X (X + H)).filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ))
    (D : ℕ) (hD : D.Prime) (c : ℕ) (B : ℝ) :
    ∃ A : Finset ℕ, (∀ p ∈ A, p.Prime ∧ c < p ∧ p ≡ 1 [MOD D]) ∧ B < ∑ p ∈ A, (1:ℝ)/p := by
  obtain ⟨M,hM⟩ := ap D 1 hD.pos hD.one_lt (Nat.coprime_one_left _)
  let m := M + c + 1
  have hm : 0 < m := by unfold m; omega
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hφ : (0:ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD.pos
  have hlog : 0 < Real.log (3*(m:ℝ)) := Real.log_pos (by linarith)
  let C := 4 * (D.totient:ℝ) * Real.log (3*(m:ℝ))
  have hc : 0 < C := by unfold C; positivity
  have step (k : ℕ) :
      ∃ A : Finset ℕ, (∀ p ∈ A, p.Prime ∧ c < p ∧ p ≡ 1 [MOD D] ∧ p < m*2^k) ∧
        (∑ i ∈ range k, (1:ℝ)/(i+1)) ≤ C * ∑ p ∈ A, (1:ℝ)/p := by
    induction k with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨A,hA,hS⟩ := ih
      let X := m*2^k
      have xm : m ≤ X := Nat.le_mul_of_pos_right m (by positivity)
      have hx : 0 < X := hm.trans_le xm
      have hx' : (0:ℝ) < X := by exact_mod_cast hx
      have hxl : 0 < Real.log (3*(X:ℝ)) := Real.log_pos (by
        have : (m:ℝ) ≤ X := by exact_mod_cast xm
        linarith)
      have hxu : Real.log (3*(X:ℝ)) ≤ (k+1:ℝ) * Real.log (3*(m:ℝ)) := by
        have h2 : Real.log 2 ≤ Real.log (3*(m:ℝ)) :=
          Real.log_le_log (by norm_num) (by linarith)
        have hxcast : 3*(X:ℝ) = 3*(m:ℝ)*2^k := by unfold X; push_cast; ring
        rw [hxcast,Real.log_mul (by positivity) (by positivity),Real.log_pow]
        linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) k)]
      let F := (Ico X (X+X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD D])
      have hcnt : (X:ℝ)/(2*(D.totient:ℝ)*Real.log (3*(X:ℝ))) ≤ F.card :=
        hM X X (by unfold m at xm; omega) (Nat.div_le_self _ _) (by omega)
      have hd : Disjoint A F := by
        apply disjoint_left.mpr
        intro p ha hf
        exact (not_lt_of_ge (mem_Ico.mp (mem_filter.mp hf).1).1) (hA p ha).2.2.2
      have he : m*2^(k+1) = X+X := by unfold X; ring
      refine ⟨A ∪ F,?_,?_⟩
      · intro p hp
        rw [he]
        rcases mem_union.mp hp with ha|hf
        · obtain ⟨h1,h2,h3,h4⟩ := hA p ha
          exact ⟨h1,h2,h3,lt_of_lt_of_le h4 (Nat.le_add_right X X)⟩
        · obtain ⟨hb,h1,h2⟩ := mem_filter.mp hf
          obtain ⟨hl,hr⟩ := mem_Ico.mp hb
          exact ⟨h1,by unfold m at xm;omega,h2,hr⟩
      rw [sum_range_succ,sum_union hd,mul_add]
      apply add_le_add hS
      have hsum : (F.card:ℝ) * (1/(2*(X:ℝ))) ≤ ∑ p ∈ F, (1:ℝ)/p := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro p hp
        have h := mem_Ico.mp (mem_filter.mp hp).1
        apply one_div_le_one_div_of_le
        · exact_mod_cast hx.trans_le h.1
        · exact_mod_cast (show p ≤ 2*X by omega)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hc.le)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcnt (by positivity : (0:ℝ) ≤ 1/(2*(X:ℝ)))) hc.le)
      unfold C
      field_simp
      linarith only [hxu]
  obtain ⟨k,hk⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (C*B))).exists
  obtain ⟨A,hA,hS⟩ := step k
  refine ⟨A,fun p hp => ⟨(hA p hp).1,(hA p hp).2.1,(hA p hp).2.2.1⟩,?_⟩
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hk hS) hc.le

end Budget9

namespace Budget9
open Finset

-- The stopping rule and Bernoulli estimate are adapted from
-- Conjectures.OddPerfect.SingleDeficitSeeds_aux.
lemma limit_crossing (S : Finset ℕ) (f : ℕ → ℝ) (T U : ℝ) (hT : 1 < T)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ U) (hS : T ≤ ∏ p ∈ S, f p) :
    ∃ A ⊆ S, (∏ p ∈ A, f p) < T ∧ T ≤ (∏ p ∈ A, f p) * U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS; linarith
  | @insert p S hp ih =>
    by_cases hsmall : T ≤ ∏ q ∈ S, f q
    · obtain ⟨A, hA, hlt, hle⟩ := ih (fun q hq => hf q (mem_insert_of_mem hq)) hsmall
      exact ⟨A, hA.trans (subset_insert _ _), hlt, hle⟩
    · refine ⟨S, subset_insert _ _, lt_of_not_ge hsmall, hS.trans ?_⟩
      rw [prod_insert hp, mul_comm]
      exact mul_le_mul_of_nonneg_left (hf p (mem_insert_self _ _)).2
        (prod_nonneg (fun q hq => (hf q (mem_insert_of_mem hq)).1))

lemma limit_product_card_bound (A : Finset ℕ) (f : ℕ → ℝ) (r : ℝ)
    (hr1 : r ≤ 1)
    (hf : ∀ p ∈ A, 0 ≤ f p ∧ f p ≤ 1 + r)
    (hcard : (A.card : ℝ) * r ≤ 1 / 5) :
    (∏ p ∈ A, f p) ≤ 5 / 4 := by
  have hbase : 0 ≤ 1 - r := by linarith
  have hprod : (∏ p ∈ A, f p) * (1 - r) ^ A.card ≤ 1 := by
    calc
      _ = ∏ p ∈ A, (f p * (1 - r)) := by rw [prod_mul_distrib, prod_const]
      _ ≤ ∏ p ∈ A, (1 : ℝ) := by
        apply prod_le_prod₀
        · intro p hp
          exact mul_nonneg (hf p hp).1 hbase
        · intro p hp
          have := mul_le_mul_of_nonneg_right (hf p hp).2 hbase
          nlinarith [sq_nonneg r]
      _ = 1 := by simp
  have hbern := one_add_mul_le_pow (a := -r) (by linarith) A.card
  have hpow : (4 / 5 : ℝ) ≤ (1 - r) ^ A.card := by
    change 1 + (A.card : ℝ) * (-r) ≤ (1 - r) ^ A.card at hbern
    nlinarith
  have hnonneg : 0 ≤ ∏ p ∈ A, f p := prod_nonneg (fun p hp => (hf p hp).1)
  have := mul_le_mul_of_nonneg_left hpow hnonneg
  nlinarith

lemma ratio_sum_bound (S : Finset ℕ) (hS : ∀ p ∈ S, 1 < p) :
    1 + ∑ p ∈ S, (1 : ℝ) / p ≤ ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have ih' := ih (fun q hq => hS q (mem_insert_of_mem hq))
    have hs : 0 ≤ ∑ q ∈ S, (1 : ℝ) / q := sum_nonneg (fun _ _ => by positivity)
    have hp' : (1 : ℝ) < p := by exact_mod_cast hS p (mem_insert_self p S)
    have hpos : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
    have hf : 1 + (1 : ℝ) / p ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      calc
        _ ≤ 1 + (1 : ℝ) / ((p : ℝ) - 1) :=
          by linarith only [one_div_le_one_div_of_le hpos (show (p:ℝ)-1 ≤ p by linarith)]
        _ = _ := by field_simp; ring
    have hmul := mul_le_mul hf ih' (by linarith)
      (le_trans (by positivity : 0 ≤ 1 + (1 : ℝ) / p) hf)
    have hc : 0 ≤ ((1 : ℝ) / p) * (∑ q ∈ S, (1 : ℝ) / q) := mul_nonneg (by positivity) hs
    linarith only [hmul,hc]

theorem cross_primes10 (j D c t : ℕ) (hj : 0 < j) (ht : 10*j < t)
    (hdiv : ∀ M : ℕ, ∀ B : ℝ, ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ M < p ∧ p ≡ 1 [MOD D]) ∧ B < ∑ p ∈ S, (1 : ℝ) / p) :
    ∃ A : Finset ℕ, (∀ p ∈ A, p.Prime ∧ c < p ∧ p ≡ 1 [MOD D]) ∧
      6 * (j+1) ≤ A.card ∧
      2/(1+1/(t:ℝ)+3/(4*(t:ℝ)^2)) < (∏ p ∈ A, (p:ℝ)/((p:ℝ)-1)) ∧
      (∏ p ∈ A, (p:ℝ)/((p:ℝ)-1)) < 2/(1+1/(t:ℝ)+1/(2*(t:ℝ)^2)) := by
  classical
  let f : ℕ → ℝ := fun p => (p:ℝ) / ((p:ℝ)-1)
  let C : ℝ := 100 * (t:ℝ)^2
  let r : ℝ := 1 / C
  let U : ℝ := 1+1/(t:ℝ)+1/(2*(t:ℝ)^2)
  let V : ℝ := 1+1/(t:ℝ)+3/(4*(t:ℝ)^2)
  let T : ℝ := 2 / U
  have ht10 : (10 : ℝ) ≤ t := by exact_mod_cast (show 10 ≤ t by omega)
  have htj : 10 * (j:ℝ) < t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have ht2 : (t:ℝ) ≤ (t:ℝ)^2 := by nlinarith only [ht10]
  have hC : 0 < C := by dsimp [C]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr100 : r ≤ 1 / 100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    dsimp [C]
    linarith
  have hu : 0 < U := by dsimp [U]; positivity
  have hv : 0 < V := by dsimp [V]; positivity
  have hum : 1 < U := by
    dsimp [U]
    linarith only [show 0 < 1/(t:ℝ) by positivity,show 0 < 1/(2*(t:ℝ)^2) by positivity]
  have hub : U ≤ 4/3 := by
    have ha : 1/(t:ℝ) ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) ht10
    have hb : 1/(2*(t:ℝ)^2) ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [U]
    linarith only [ha,hb]
  have hTlower : (3 / 2 : ℝ) ≤ T := (le_div_iff₀ hu).mpr (by linarith only [hub])
  have hT : 1 < T := by linarith only [hTlower]
  have hTupper : T < 2 := (div_lt_iff₀ hu).mpr (by linarith only [hum])
  obtain ⟨S,hS,hlarge⟩ := hdiv (max c (100*t^2)) T
  have hSprod : T ≤ ∏ p ∈ S, f p :=
    le_trans (by linarith only [hlarge]) (ratio_sum_bound S (fun p hp => (hS p hp).1.one_lt))
  have hf (p : ℕ) (hp : p ∈ S) : 0 ≤ f p ∧ f p ≤ 1 + r := by
    have hb : 100*t^2 + 1 ≤ p := Nat.succ_le_of_lt
      (lt_of_le_of_lt (le_max_right _ _) (hS p hp).2.1)
    have hcp : C ≤ (p:ℝ)-1 := by
      apply le_sub_iff_add_le.mpr
      dsimp [C]
      exact_mod_cast hb
    have hpos := hC.trans_le hcp
    dsimp [f,r]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    calc
      _ = 1 + (1 : ℝ) / ((p:ℝ)-1) := by field_simp; ring
      _ ≤ _ := add_le_add_right (one_div_le_one_div_of_le hC hcp) _
  obtain ⟨A,hAS,hAlt,hAcross⟩ := limit_crossing S f T (1+r) hT hf hSprod
  have hPupper : (∏ p ∈ A, f p) < 2 := hAlt.trans hTupper
  have hPr : (∏ p ∈ A, f p) * r ≤ 2 * r :=
    mul_le_mul_of_nonneg_right hPupper.le hr
  have hPlower : (5 / 4 : ℝ) < ∏ p ∈ A, f p := by
    linarith only [hAcross,hPr,hTlower,hr100]
  have hcard : 6 * (j+1) ≤ A.card := by
    by_contra hcard
    have hcard' : (A.card : ℝ) ≤ 6 * ((j : ℝ) + 1) := by
      exact_mod_cast (show A.card ≤ 6 * (j+1) by omega)
    have hsmall : (A.card : ℝ) * r ≤ 1 / 5 := by
      change (A.card : ℝ) * (1 / C) ≤ 1 / 5
      rw [mul_one_div, div_le_iff₀ hC]
      dsimp [C]
      linarith
    exact (not_le.mpr hPlower) (limit_product_card_bound A f r (by linarith)
      (fun p hp => hf p (hAS hp)) hsmall)
  have hgap : U*(1+r) < V := by
    have hdiff : V = U + 25*r := by
      dsimp [U,V,r,C]
      field_simp
      ring
    have hpos : 0 < r := by dsimp [r]; positivity
    linarith only [hdiff,mul_lt_mul_of_pos_right (show U < 25 by linarith only [hub]) hpos]
  have hfinalLower : 2 / V < ∏ p ∈ A, f p := by
    apply (div_lt_iff₀ hv).mpr
    have hu' := (div_le_iff₀ hu).mp hAcross
    have hm := mul_lt_mul_of_pos_left hgap (show 0 < ∏ p ∈ A, f p by linarith only [hPlower])
    linarith only [hu',hm]
  refine ⟨A,?_,hcard,hfinalLower,hAlt⟩
  intro p hp
  obtain ⟨hprime,hcp,hmod⟩ := hS p (hAS hp)
  exact ⟨hprime,lt_of_le_of_lt (le_max_left _ _) hcp,hmod⟩

end Budget9

namespace Budget9
open Finset

def cycloProd (A : Finset ℕ) (L : ℕ) : ℕ :=
  ∏ p ∈ A, ∑ i ∈ range L, p^i

theorem cyclo_congr {A : Finset ℕ} {L q : ℕ} (hL : Nat.Prime L)
    (hq : q ∈ (cycloProd A L).primeFactors) : q = L ∨ L ∣ q - 1 := by
  have pq := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  unfold cycloProd at hd
  obtain ⟨p,_,hp⟩ := pq.prime.exists_mem_finset_dvd hd
  let : Fact q.Prime := ⟨pq⟩
  let : Fact L.Prime := ⟨hL⟩
  have hs : (∑ i ∈ range L, (p : ZMod q)^i) = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (CharP.cast_eq_zero_iff (ZMod q) q _).mpr hp
  by_cases he : (p : ZMod q) = 1
  · left
    apply (Nat.prime_dvd_prime_iff_eq pq hL).mp
    apply (CharP.cast_eq_zero_iff (ZMod q) q _).mp
    simpa [he] using hs
  right
  have hpow : (p : ZMod q)^L = 1 := by
    have hm := geom_sum_mul (p : ZMod q) L
    rw [hs, zero_mul] at hm
    exact sub_eq_zero.mp hm.symm
  have hn : (p : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hL.ne_zero] at hpow
    exact zero_ne_one hpow
  rw [← orderOf_eq_prime hpow he]
  exact ZMod.orderOf_dvd_card_sub_one hn

theorem cyclo_lower {A : Finset ℕ} {L : ℕ} (hL : Nat.Prime L) :
    ∀ q ∈ (cycloProd A L).primeFactors, L ≤ q := by
  intro q hq
  rcases cyclo_congr hL hq with h|h
  · exact h.ge
  · have hp := (Nat.prime_of_mem_primeFactors hq).two_le
    exact (Nat.le_of_dvd (by omega) h).trans (Nat.sub_le _ _)

theorem cyclo_card (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p) (L : ℕ) :
    (cycloProd A L).primeFactors.card ≤ (∑ p ∈ A, p) * L := by
  by_cases hn : cycloProd A L = 0
  · simp [hn]
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  calc
    2^(cycloProd A L).primeFactors.card =
        ∏ _p ∈ (cycloProd A L).primeFactors, (2 : ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ (cycloProd A L).primeFactors, p :=
      Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ cycloProd A L := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd _)
    _ ≤ ∏ p ∈ A, (2:ℕ)^(p*L) := by
      apply Finset.prod_le_prod
      intro p hp
      have h := hA p hp
      rw [pow_mul]
      exact le_trans (Nat.le_mul_of_pos_right _ (show 0 < p - 1 by have := h.two_le; omega))
        (by
          rw [geom_sum_mul_of_one_le h.one_le]
          exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (show p < 2^p from Nat.lt_two_pow_self).le L))
    _ = 2^((∑ p ∈ A, p)*L) := by rw [prod_pow_eq_pow_sum, sum_mul]

theorem cyclo_few {A : Finset ℕ} {L : ℕ} (hL : Nat.Prime L) (T : ℕ) :
    ((cycloProd A L).primeFactors.filter fun q => q < T*L).card ≤ T+1 := by
  let s := (range T).image (fun k => L*k+1)
  have hs : ((cycloProd A L).primeFactors.filter fun q => q < T*L) ⊆ insert L s := by
    intro q hq
    obtain ⟨hq,ht⟩ := mem_filter.mp hq
    rcases cyclo_congr hL hq with rfl|⟨k,hk⟩
    · exact mem_insert_self _ _
    refine mem_insert_of_mem (mem_image.mpr ⟨k,mem_range.mpr ?_,?_⟩)
    · by_contra! h
      have he := Nat.mul_le_mul_right L h
      rw [mul_comm k L] at he
      omega
    · have := (Nat.prime_of_mem_primeFactors hq).two_le
      omega
  have hsc : s.card ≤ T := card_image_le.trans (card_range T).le
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right hsc _))

theorem cyclo_recip_le (S : Finset ℕ) (b k : ℕ) (hb : 0 < b)
    (hk : S.card ≤ k) (hs : ∀ q ∈ S, b ≤ q) :
    ∑ q ∈ S, (1 : ℝ)/q ≤ (k : ℝ)/b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  calc
    _ ≤ ∑ _q ∈ S, (1 : ℝ)/b := by
      apply sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le hb' (by exact_mod_cast hs q hq)
    _ = (S.card : ℝ)/b := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ (k : ℝ)/b := div_le_div_of_nonneg_right (by exact_mod_cast hk) hb'.le

theorem cyclo_small (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ L : ℕ, Nat.Prime L → B ≤ L → j < L ∧
      (∀ q ∈ (cycloProd A L).primeFactors, L ≤ q) ∧
      (∑ q ∈ (cycloProd A L).primeFactors, (1 : ℝ)/q) < ε := by
  let D := ∑ p ∈ A, p
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨T,hT⟩ := exists_nat_gt ((D : ℝ)/(ε/2))
  have ht : (0 : ℝ) < T := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) he.le) hT
  have hT' : 0 < T := by exact_mod_cast ht
  obtain ⟨K,hK⟩ := exists_nat_gt (((T+1 : ℕ) : ℝ)/(ε/2))
  refine ⟨max (j+1) K,?_⟩
  intro L hL hB
  have hl : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have blo : K ≤ L := (le_max_right _ _).trans hB
  have hsmall : ((T+1 : ℕ) : ℝ)/L < ε/2 := by
    rw [div_lt_iff₀ hl,mul_comm]
    exact (div_lt_iff₀ he).mp (hK.trans_le (by exact_mod_cast blo))
  have hlarge : (((D*L : ℕ) : ℝ)/((T*L : ℕ) : ℝ)) < ε/2 := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ hl.ne',div_lt_iff₀ ht,mul_comm]
    exact (div_lt_iff₀ he).mp hT
  refine ⟨lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hB),cyclo_lower hL,?_⟩
  let S := (cycloProd A L).primeFactors
  have h1 : ∑ q ∈ S.filter (fun q => q < T*L), (1 : ℝ)/q < ε/2 :=
    lt_of_le_of_lt (cyclo_recip_le _ L (T+1) hL.pos (cyclo_few hL T)
      (fun q hq => cyclo_lower hL q (mem_filter.mp hq).1)) hsmall
  have h2 : ∑ q ∈ S.filter (fun q => ¬ q < T*L), (1 : ℝ)/q < ε/2 :=
    lt_of_le_of_lt (cyclo_recip_le _ (T*L) (D*L) (Nat.mul_pos hT' hL.pos)
      ((card_filter_le _ _).trans (cyclo_card A hA L))
      (fun q hq => Nat.le_of_not_lt (mem_filter.mp hq).2)) hlarge
  rw [← sum_filter_add_sum_filter_not S (fun q => q < T*L) (fun q => (1 : ℝ)/q)]
  exact (add_lt_add h1 h2).trans_eq (add_halves ε)

end Budget9

namespace Budget9
open Finset Filter Topology

theorem ratio_geom9 (p n : ℕ) (hp : 1 < p) (hn : 1 ≤ n) :
    (((∑ i ∈ range n, p^i : ℕ) : ℝ) / ((p^(n-1) : ℕ) : ℝ)) =
      (1-((p : ℝ)⁻¹)^n)/(1-(p : ℝ)⁻¹) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans h).ne'
  have h1 : (p : ℝ)-1 ≠ 0 := sub_ne_zero.mpr h.ne'
  have h2 : 1-(p : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ h).ne'
  simp only [Nat.cast_sum,Nat.cast_pow,geom_sum_eq h.ne',inv_pow]
  have he : (p : ℝ)^n = (p : ℝ)^(n-1) * p := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [he]
  field_simp

theorem cyclo_limit (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Tendsto (fun L : ℕ => (cycloProd A L : ℝ) / ((∏ p ∈ A, p^(L-1) : ℕ) : ℝ)) atTop
      (𝓝 (∏ p ∈ A, (p:ℝ)/((p:ℝ)-1))) := by
  simp only [cycloProd, Nat.cast_prod, ← prod_div_distrib]
  apply tendsto_finsetProd (f := fun (p L : ℕ) =>
    ((∑ i ∈ range L, p^i : ℕ) : ℝ) / ((p^(L-1) : ℕ) : ℝ))
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast (hA p hp).one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans h).ne'
  have h1 : (p : ℝ)-1 ≠ 0 := sub_ne_zero.mpr h.ne'
  have h2 : 1-(p : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ h).ne'
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (Nat.cast_nonneg p : 0 ≤ (p : ℝ))) (inv_lt_one_of_one_lt₀ h)
  have ht := (hpow.const_sub (1 : ℝ)).div_const (1-(p : ℝ)⁻¹)
  rw [show ((1:ℝ)-0)/(1-(p : ℝ)⁻¹) = (p:ℝ)/((p:ℝ)-1) by field_simp; ring] at ht
  exact ht.congr' ((eventually_ge_atTop 1).mono
    (fun L hL => (ratio_geom9 p L (hA p hp).one_lt hL).symm))

theorem fixed_geom_limit9 (D : ℕ) (hD : 2 < D) :
    Tendsto (fun Q : ℕ => ((∑ i ∈ range D, Q^i : ℕ) : ℝ) / ((Q^(D-1) : ℕ) : ℝ)) atTop
      (𝓝 1) := by
  have ht : Tendsto (fun Q : ℕ => (Q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs := ((ht.pow D).const_sub (1:ℝ)).div (ht.const_sub (1:ℝ)) (by simp)
  rw [zero_pow (show D ≠ 0 by omega),sub_zero,div_one] at hs
  exact hs.congr' ((eventually_ge_atTop 2).mono
    (fun Q hQ => (ratio_geom9 Q D hQ (by omega)).symm))

theorem e_limit9 : Tendsto (fun e : ℕ => ((e:ℝ)+1)/e) atTop (𝓝 1) := by
  have ht : Tendsto (fun e : ℕ => (e : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs := ht.const_add (1:ℝ)
  rw [add_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop 1] with e he
  have he' : (e:ℝ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  rw [add_div,div_self he',one_div]

theorem cyclo_room10 (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (t D : ℕ) (ht : 10 < t) (hD : 2 < D)
    (hlo : 2/(1+1/(t:ℝ)+3/(4*(t:ℝ)^2)) < ∏ p ∈ A, (p:ℝ)/((p:ℝ)-1))
    (hhi : (∏ p ∈ A, (p:ℝ)/((p:ℝ)-1)) < 2/(1+1/(t:ℝ)+1/(2*(t:ℝ)^2))) :
    ∃ N : ℕ, ∀ L Q e : ℕ, N ≤ L → N ≤ Q → N ≤ e →
      2/(1+1/(t:ℝ)+7/(8*(t:ℝ)^2)) <
        ((cycloProd A L : ℝ) / ((∏ p ∈ A, p^(L-1) : ℕ) : ℝ)) *
        (((∑ i ∈ range D, Q^i : ℕ) : ℝ) / ((Q^(D-1) : ℕ) : ℝ)) * (((e:ℝ)+1)/e) ∧
      ((cycloProd A L : ℝ) / ((∏ p ∈ A, p^(L-1) : ℕ) : ℝ)) *
        (((∑ i ∈ range D, Q^i : ℕ) : ℝ) / ((Q^(D-1) : ℕ) : ℝ)) * (((e:ℝ)+1)/e)
        < 2/(1+1/(t:ℝ)+1/(4*(t:ℝ)^2)) := by
  have F : Tendsto (fun t : ℕ × ℕ × ℕ => t.1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop (b,0,0)).mono fun _ h => h.1
  have G : Tendsto (fun t : ℕ × ℕ × ℕ => t.2.1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop (0,b,0)).mono fun _ h => h.2.1
  have H : Tendsto (fun t : ℕ × ℕ × ℕ => t.2.2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop (0,0,b)).mono fun _ h => h.2.2
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hf := (((cyclo_limit A hA).comp F).mul ((fixed_geom_limit9 D hD).comp G)).mul
    (e_limit9.comp H)
  rw [mul_one,mul_one] at hf
  have hl : 2/(1+1/(t:ℝ)+7/(8*(t:ℝ)^2)) < 2/(1+1/(t:ℝ)+3/(4*(t:ℝ)^2)) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    apply add_lt_add_right
    field_simp
    norm_num
  have hu : 2/(1+1/(t:ℝ)+1/(2*(t:ℝ)^2)) < 2/(1+1/(t:ℝ)+1/(4*(t:ℝ)^2)) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    apply add_lt_add_right
    field_simp
    norm_num
  obtain ⟨⟨a,b,c⟩,h⟩ := eventually_atTop.mp
    ((hf.eventually_const_lt (hl.trans hlo)).and (hf.eventually_lt_const (hhi.trans hu)))
  refine ⟨max a (max b c),?_⟩
  intro L Q e hL hQ he
  exact h (L,Q,e) ⟨(le_max_left _ _).trans hL,
    (le_max_left _ _).trans ((le_max_right _ _).trans hQ),
    (le_max_right _ _).trans ((le_max_right _ _).trans he)⟩

end Budget9

namespace Budget9
open Finset

theorem smooth_bound (s : ℕ) (hs : 0 < s) (δ : ℝ) (_hδ : 0 ≤ δ)
    (hsmall : (∑ p ∈ s.primeFactors, (1:ℝ)/p) ≤ δ) (_hd : δ < 1) :
    (1-δ) * (s.divisors.sum id : ℕ) ≤ (s:ℝ) := by
  let w (p d : ℕ) : ℝ := if p*d ∣ s then (d : ℝ) else 0
  have cover (d : ℕ) (hdv : d ∈ s.properDivisors) :
      (d : ℝ) ≤ ∑ p ∈ s.primeFactors, w p d := by
    obtain ⟨⟨k,hk⟩,hlt⟩ := Nat.mem_properDivisors.mp hdv
    have hk1 : k ≠ 1 := by
      intro he
      rw [he,mul_one] at hk
      exact hlt.ne hk.symm
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk1
    have hdiv : p*d ∣ s := by
      rw [hk,mul_comm d k]
      exact mul_dvd_mul_right hpk d
    have hmem : p ∈ s.primeFactors :=
      hp.mem_primeFactors (dvd_trans (dvd_mul_right p d) hdiv) hs.ne'
    calc
      _ = w p d := by simp only [w,ite_eq_left hdiv]
      _ ≤ _ := single_le_sum (f:=fun q => w q d) (fun q _ => by
        unfold w
        split
        · exact Nat.cast_nonneg _
        · exact le_rfl) hmem
  have charge (p : ℕ) (hp : p ∈ s.primeFactors) :
      (∑ d ∈ s.properDivisors, w p d) ≤ (1:ℝ)/p * (s.divisors.sum id : ℕ) := by
    have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
    have hpR : (0:ℝ) < p := by exact_mod_cast hp0
    let F := s.properDivisors.filter fun d => p*d ∣ s
    have inj : Set.InjOn (fun d : ℕ => p*d) F := by
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp0 h
    have sub : F.image (fun d => p*d) ⊆ s.divisors := by
      intro a ha
      obtain ⟨d,hd',rfl⟩ := mem_image.mp ha
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd').2,hs.ne'⟩
    have H : p * (∑ d ∈ F, d) ≤ (s.divisors.sum id : ℕ) := by
      rw [mul_sum]
      change (∑ d ∈ F, id (p*d)) ≤ _
      rw [← sum_image inj]
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    unfold w
    rw [← sum_filter,div_mul_eq_mul_div,one_mul,le_div_iff₀ hpR,mul_comm,← Nat.cast_sum]
    exact_mod_cast H
  have bound : (∑ d ∈ s.properDivisors, (d:ℝ)) ≤ δ * (s.divisors.sum id : ℕ) := by
    calc
      _ ≤ ∑ d ∈ s.properDivisors, ∑ p ∈ s.primeFactors, w p d := sum_le_sum cover
      _ = ∑ p ∈ s.primeFactors, ∑ d ∈ s.properDivisors, w p d := sum_comm
      _ ≤ ∑ p ∈ s.primeFactors, (1:ℝ)/p * (s.divisors.sum id : ℕ) := sum_le_sum charge
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
  have he : ((s.divisors.sum id : ℕ):ℝ) = (∑ d ∈ s.properDivisors, (d:ℝ)) + s := by
    simp only [id_eq,Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.cast_add,Nat.cast_sum]
  linarith only [he,bound]

theorem square_support (s : ℕ) (hs : 0 < s) :
    let z := ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2))
    0 < z ∧ z.primeFactors = s.primeFactors := by
  intro z
  have base := Nat.prod_primeFactors_pow_factorization hs.ne'
  have lo : s ∣ z := by
    conv_lhs => rw [base]
    refine prod_dvd_prod_of_dvd _ _ fun q _ => pow_dvd_pow q ?_
    omega
  have hi : z ∣ s^2 := by
    conv_rhs => rw [base,← prod_pow]
    refine prod_dvd_prod_of_dvd _ _ fun q _ => ?_
    rw [← pow_mul]
    apply pow_dvd_pow
    omega
  have pos := Nat.pos_of_dvd_of_pos hi (pow_pos hs 2)
  refine ⟨pos,Subset.antisymm ?_ (Nat.primeFactors_mono lo pos.ne')⟩
  have h := Nat.primeFactors_mono hi (pow_ne_zero 2 hs.ne')
  rwa [Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)] at h

theorem smooth_square_bound (s : ℕ) (hs : 0 < s) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : (∑ p ∈ s.primeFactors, (1:ℝ)/p) ≤ δ) (hd : δ < 1) :
    let z := ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2))
    (1-δ) * (z.divisors.sum id : ℕ) ≤ (z:ℝ) := by
  intro z
  obtain ⟨hz,he⟩ := square_support s hs
  apply smooth_bound z hz δ hδ _ hd
  rwa [show z.primeFactors = s.primeFactors from he]
end Budget9

namespace Budget9
open Finset

theorem recip_divisor (x y B : ℕ) (hd : x ∣ y) (hy : 0 < y)
    (hp : ∀ p ∈ x.primeFactors, B < p) :
    (∑ p ∈ x.primeFactors, (1:ℝ)/p) ≤ ∑ p ∈ y.primeFactors.filter (fun p => B < p), (1:ℝ)/p := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p h
    exact mem_filter.mpr ⟨Nat.primeFactors_mono hd hy.ne' h, hp p h⟩
  · exact fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p)

theorem recip_join (U v w j : ℕ) (hU : 0 < U) (hv : 0 < v) (hw : 0 < w) (_hj : 0 < j)
    (pU : ∀ p ∈ U.primeFactors, j < p) (pv : ∀ p ∈ v.primeFactors, j < p)
    (pw : ∀ p ∈ w.primeFactors, j < p)
    (sU : (∑ p ∈ U.primeFactors, (1:ℝ)/p) < 1/(100*(j:ℝ)))
    (sv : (∑ p ∈ v.primeFactors, (1:ℝ)/p) < 1/(100*(j:ℝ)))
    (sw : (∑ p ∈ w.primeFactors, (1:ℝ)/p) < 1/(100*(j:ℝ))) :
    (∀ p ∈ (U*v*w).primeFactors, j < p) ∧
    (∑ p ∈ (U*v*w).primeFactors, (1:ℝ)/p) ≤ 3/(100*(j:ℝ)) := by
  rw [Nat.primeFactors_mul (Nat.mul_pos hU hv).ne' hw.ne', Nat.primeFactors_mul hU.ne' hv.ne']
  constructor
  · intro p hp
    rcases mem_union.mp hp with h | h
    · exact (mem_union.mp h).elim (pU p) (pv p)
    · exact pw p h
  · have bound (s t : Finset ℕ) :
        (∑ p ∈ s ∪ t, (1:ℝ)/p) ≤ (∑ p ∈ s, (1:ℝ)/p) + ∑ p ∈ t, (1:ℝ)/p := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p))
    apply (bound _ _).trans
    apply (add_le_add (bound _ _) le_rfl).trans
    simp only [div_eq_mul_inv] at sU sv sw ⊢
    linarith only [sU,sv,sw]

end Budget9

namespace Budget9
open Finset

theorem pow_prod_not_dvd {A : Finset ℕ} {q k : ℕ} (hq : q.Prime)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ p ≠ q) : ¬ q ∣ ∏ p ∈ A,p^k := by
  apply hq.coprime_iff_not_dvd.mp
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hpr,hne⟩ := hA p hp
  exact ((Nat.coprime_primes hpr hq).mpr hne).symm.pow_right k

theorem product_geom_pos (x k : ℕ) (hk : 0 < k) :
    0 < ∑ i ∈ range k, x^i := by
  cases k with
  | zero => omega
  | succ k => rw [geom_sum_succ];exact Nat.succ_pos _

theorem product_divisors_geom {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (∑ d ∈ (p^(k-1)).divisors, d) = ∑ i ∈ range k, p^i := by
  rw [Nat.sum_divisors_prime_pow hp,Nat.sub_add_cancel hk]

theorem product_divisors_cyclo (A : Finset ℕ) (L : ℕ) (hL : 0 < L)
    (hA : ∀ p ∈ A, Nat.Prime p) :
    (∑ d ∈ (∏ p ∈ A, p^(L-1)).divisors, d) = cycloProd A L := by
  unfold cycloProd
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hmem ih =>
    have hp := hA p (mem_insert_self _ _)
    have hb (q) (hq : q ∈ A) := hA q (mem_insert_of_mem hq)
    have hc : Nat.Coprime (p^(L-1)) (∏ q ∈ A, q^(L-1)) := by
      apply Nat.Coprime.pow_left
      apply hp.coprime_iff_not_dvd.mpr
      apply pow_prod_not_dvd hp
      intro q hq
      exact ⟨hb q hq,by intro e;exact hmem (e ▸ hq)⟩
    rw [prod_insert hmem,prod_insert hmem,hc.sum_divisors_mul,ih hb,product_divisors_geom hp hL]


end Budget9

namespace Budget9
open Finset

theorem product_data10 {A : Finset ℕ} {D L Q e v w : ℕ}
    (hD : D.Prime) (hL : L.Prime) (hQ : Q.Prime) (he : e.Prime)
    (hDL : D < L) (hLQ : L < Q) (hQe : Q < e)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ D < p ∧ p < L)
    (hQpay : (∑ i ∈ range D,Q^i) = (∏ p ∈ A,p^(L-1))*v)
    (hepay : e+1=2*Q^(D-1)*w)
    (hCQ : cycloProd A L < Q) (hve : v < e)
    (hv : ∀ p ∈ v.primeFactors,L < p) (hw : ∀ p ∈ w.primeFactors,p < D ∨ Q < p) :
    let n := e*Q^(D-1)*(∏ p ∈ A,p^(L-1))
    let s := cycloProd A L*v*w
    n.divisors.sum id = (e+1)*(∑ i ∈ range D,Q^i)*cycloProd A L ∧
    n.divisors.sum id = 2*(n/e)*s ∧ n ∣ e*n.divisors.sum id ∧ s.Coprime n := by
  intro n s
  let B := ∏ p ∈ A,p^(L-1)
  have hB (r : ℕ) (hr : r.Prime) (hl : L < r) : r.Coprime B := by
    apply hr.coprime_iff_not_dvd.mpr
    apply pow_prod_not_dvd hr
    exact fun p hp => ⟨(hA p hp).1,((hA p hp).2.2.trans hl).ne⟩
  have h1 : e.Coprime (Q^(D-1)) :=
    ((Nat.coprime_primes he hQ).mpr hQe.ne').pow_right _
  have h2 : Nat.Coprime (e*Q^(D-1)) B :=
    (hB e he (hLQ.trans hQe)).mul_left ((hB Q hQ hLQ).pow_left _)
  have hE : ∑ d ∈ e.divisors, d = e+1 := by
    simpa only [Nat.reduceSub,pow_one,geom_sum_two] using
      (product_divisors_geom he (by decide : 0 < 2))
  have hsig : n.divisors.sum id = (e+1)*(∑ i ∈ range D,Q^i)*cycloProd A L := by
    change (∑ d ∈ (e*Q^(D-1)*B).divisors, d) = _
    rw [h2.sum_divisors_mul,h1.sum_divisors_mul,hE,product_divisors_geom hQ hD.pos]
    rw [show (∑ d ∈ B.divisors, d) = cycloProd A L from
          product_divisors_cyclo A L hL.pos (fun p hp => (hA p hp).1)]
  have hdiv : n/e = Q^(D-1)*B := by
    change (e*Q^(D-1)*B)/e = _
    rw [mul_assoc,Nat.mul_div_cancel_left _ he.pos]
  have hsig' : n.divisors.sum id = 2*(n/e)*s := by
    rw [hsig,hdiv,hepay,hQpay]
    unfold B s
    ring
  refine ⟨hsig,hsig',?_,?_⟩
  · rw [hsig',hdiv]
    exact ⟨2*s,by change e * (2 * (Q^(D-1)*B)*s) = e*Q^(D-1)*B*(2*s); ring⟩
  have hcpos : 0 < cycloProd A L :=
    prod_pos fun p _ => product_geom_pos p L hL.pos
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hQpay
    exact (product_geom_pos Q D hD.pos).ne' hQpay
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hepay
    omega
  have hQv : ¬ Q ∣ v := by
    intro hd
    have h : Q ∣ (∑ i ∈ range D,Q^i) := hQpay.symm ▸ dvd_mul_of_dvd_right hd B
    have hds : D = (D-1)+1 := (Nat.sub_add_cancel hD.one_le).symm
    rw [hds,geom_sum_succ,Nat.dvd_add_right (Nat.dvd_mul_right _ _)] at h
    exact hQ.not_dvd_one h
  have hew : ¬ e ∣ w := by
    intro hd
    have h : e ∣ e+1 := by rw [hepay];exact dvd_mul_of_dvd_right hd _
    exact he.not_dvd_one ((Nat.dvd_add_right (dvd_refl e)).mp h)
  have hC (p : ℕ) (hp : p.Prime) (hgt : D < p) (hlt : p < L) : s.Coprime p := by
    apply Nat.Coprime.symm
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.mul_right
      · exact hp.coprime_iff_not_dvd.mpr fun h =>
          hlt.not_ge (cyclo_lower hL p (hp.mem_primeFactors h hcpos.ne'))
      · exact hp.coprime_iff_not_dvd.mpr fun h =>
          hlt.not_ge (hv p (hp.mem_primeFactors h hv0)).le
    · exact hp.coprime_iff_not_dvd.mpr fun h =>
        (hw p (hp.mem_primeFactors h hw0)).elim hgt.not_gt (hlt.trans hLQ).not_gt
  have hse : s.Coprime e := by
    apply Nat.Coprime.symm
    exact ((he.coprime_iff_not_dvd.mpr (fun h => (hCQ.trans hQe).not_ge (Nat.le_of_dvd hcpos h))).mul_right
        (he.coprime_iff_not_dvd.mpr (fun h => hve.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) h)))).mul_right
      (he.coprime_iff_not_dvd.mpr hew)
  have hsQ : s.Coprime Q := by
    apply Nat.Coprime.symm
    exact ((hQ.coprime_iff_not_dvd.mpr (fun h => hCQ.not_ge (Nat.le_of_dvd hcpos h))).mul_right
        (hQ.coprime_iff_not_dvd.mpr hQv)).mul_right
      (hQ.coprime_iff_not_dvd.mpr (fun h => (hw Q (hQ.mem_primeFactors h hw0)).elim (hDL.trans hLQ).not_gt (lt_irrefl Q)))
  exact (hse.mul_right (hsQ.pow_right _)).mul_right (Nat.coprime_prod_right_iff.mpr
    (fun p hp => (hC p (hA p hp).1 (hA p hp).2.1 (hA p hp).2.2).pow_right _))
end Budget9

namespace Budget9
open Finset

theorem num_finish10 (j n e s t : ℕ) (hj : 0 < j) (ht : 10*j < t)
    (hn : 0 < n) (he : 0 < e) (hs : 0 < s)
    (hed : e ∣ n) (hsig : n.divisors.sum id = 2*(n/e)*s)
    (hlo : 2/(1+1/(t:ℝ)+7/(8*(t:ℝ)^2)) < ((n.divisors.sum id : ℕ):ℝ)/n)
    (hhi : ((n.divisors.sum id : ℕ):ℝ)/n < 2/(1+1/(t:ℝ)+1/(4*(t:ℝ)^2)))
    (hsmall : ((s.divisors.sum id : ℕ):ℝ) ≤ (1+1/(t:ℝ)+1/(4*(t:ℝ)^2))*s)
    (hbig : let z := ∏ q ∈ s.primeFactors, q ^ (2*((s.factorization q + 1)/2))
            0 < z ∧ (1+1/(t:ℝ)+1/(t:ℝ)^2)*(z:ℝ) ≤ (z.divisors.sum id : ℕ)) :
    let z := ∏ q ∈ s.primeFactors, q ^ (2*((s.factorization q + 1)/2))
    n < n.divisors.sum id ∧ n.divisors.sum id < 2*n ∧ j*(2*n-n.divisors.sum id) < n ∧
      s.divisors.sum id < e ∧ e*z < z.divisors.sum id*s := by
  intro z
  let N := n.divisors.sum id
  let U := 1+1/(t:ℝ)+7/(8*(t:ℝ)^2)
  let V := 1+1/(t:ℝ)+1/(4*(t:ℝ)^2)
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have ep : (0:ℝ) < e := by exact_mod_cast he
  have sp : (0:ℝ) < s := by exact_mod_cast hs
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have htr : 10*(j:ℝ) < t := by exact_mod_cast ht
  have up : 0 < U := by unfold U; positivity
  have vp : 0 < V := by unfold V; positivity
  change 2/U < (N:ℝ)/n at hlo
  change (N:ℝ)/n < 2/V at hhi
  have h1 : (1:ℝ)/(j:ℝ) ≤ 1 := (div_le_iff₀ jp).mpr (by simpa)
  have hU : U ≤ 1+2/(t:ℝ) := by
    unfold U
    field_simp
    linarith only [htr,hjr]
  have hV : 1 < V := by
    unfold V
    linarith only [show 0 < 1/(t:ℝ) by positivity,show 0 < 1/(4*(t:ℝ)^2) by positivity]
  have hl : 2-1/(j:ℝ) < (N:ℝ)/n := by
    apply lt_trans _ hlo
    apply (lt_div_iff₀ up).mpr
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hU (by linarith only [h1] : 0 ≤ 2-1/(j:ℝ)))
    field_simp
    linarith only [htr,hjr]
  have ha : (n:ℝ) < N := by
    have h : (1:ℝ) < (N:ℝ)/n := by linarith only [hl,h1]
    simpa only [one_mul] using (lt_div_iff₀ np).mp h
  have hb : (N:ℝ) < 2*n := by
    apply (div_lt_iff₀ np).mp
    exact hhi.trans ((div_lt_iff₀ vp).mpr (by linarith only [hV]))
  have hbn : N < 2*n := by exact_mod_cast hb
  have hc : j*(2*n-N) < n := by
    have h : (j:ℝ)*(2*n-N) < n := by
      field_simp at hl
      linarith only [hl]
    have h' : (j:ℝ)*((2*n-N:ℕ):ℝ) < n := by
      rw [Nat.cast_sub hbn.le,Nat.cast_mul,Nat.cast_ofNat]
      exact h
    exact_mod_cast h'
  refine ⟨show n < N by exact_mod_cast ha,hbn,hc,?_⟩
  have hmul : N * e = 2 * s * n := by
    dsimp [N]
    rw [hsig]
    calc
      _ = 2*s*((n/e)*e) := by ring
      _ = 2*s*n := by rw [Nat.div_mul_cancel hed]
  have hrat : (N:ℝ)/n = 2*(s:ℝ)/e :=
    (div_eq_div_iff np.ne' ep.ne').mpr (by exact_mod_cast hmul)
  rw [hrat] at hhi hlo
  have hvs : V*(s:ℝ) < e := by linarith only [(div_lt_div_iff₀ ep vp).mp hhi]
  have hes : (e:ℝ) < U*s := by linarith only [(div_lt_div_iff₀ up ep).mp hlo]
  constructor
  · exact_mod_cast (hsmall.trans_lt hvs)
  have hz : 0 < z := hbig.1
  have hzr : (0:ℝ) < z := by exact_mod_cast hz
  have hUz : U*z ≤ ((z.divisors.sum id : ℕ):ℝ) := by
    apply le_trans _ hbig.2
    apply mul_le_mul_of_nonneg_right _ hzr.le
    unfold U
    apply add_le_add_right
    field_simp
    norm_num
  have hf : (e:ℝ)*z < ((z.divisors.sum id : ℕ):ℝ)*s := by
    linarith only [mul_lt_mul_of_pos_right hes hzr,mul_le_mul_of_nonneg_right hUz sp.le]
  exact_mod_cast hf

end Budget9

namespace Budget9
open Finset Conjectures.OddPerfect.SingleDeficitSeeds_aux

-- The support and factorization computations follow SingleDeficitSeeds.
-- The two exceptional targets are kept, and the ordinary targets are
-- excluded using the rough cofactor, the order of Q, and cyclo_lower.
set_option maxHeartbeats 1800000 in
theorem seed_of_data10 (j D L Q e w n : ℕ) (A : Finset ℕ)
    (_hj : 0 < j) (hD : D.Prime) (hL : L.Prime) (hQprime : Q.Prime) (heprime : e.Prime)
    (hD2 : 2 < D) (hjD : j < D) (hDL : D < L) (hLQ : L < Q) (hQe : Q < e)
    (he4 : e % 4 = 1) (hA : ∀ p ∈ A, p.Prime ∧ D < p ∧ p < L)
    (hc : 6 * (j + 1) ≤ A.card)
    (hord : ∀ p ∈ A, ∀ k : ℕ, 0 < k → k < D → Q ^ k % p ≠ 1)
    (heq : e + 1 = 2 * Q ^ (D-1) * w) (hw : ∀ p ∈ w.primeFactors, p < D ∨ Q < p)
    (hn : n = e * Q ^ (D-1) * (∏ p ∈ A, p ^ (L-1)))
    (hlo : n < sig n) (hhi : sig n < 2*n) (hgap : j*(2*n - sig n) < n)
    (hdvd : n ∣ e * sig n) : seed j n e := by
  classical
  have hnndvd : ¬ n ∣ sig n := by
    rintro ⟨k,hk⟩
    have hk2 : 2 ≤ k := by
      by_contra! hk2
      have hle := Nat.mul_le_mul_left n (show k ≤ 1 by omega)
      rw [mul_one,← hk] at hle
      exact Nat.not_le.mpr hlo hle
    have hle := Nat.mul_le_mul_left n hk2
    rw [← hk, mul_comm n 2] at hle
    exact Nat.not_le.mpr hhi hle
  subst n
  let mA : ℕ := ∏ p ∈ A, p ^ (L - 1)
  let n : ℕ := e * Q ^ (D - 1) * mA
  change seed j n e
  have hAprime : ∀ p ∈ A, p.Prime := fun p hp => (hA p hp).1
  have hQgtA : ∀ p ∈ A, p < Q := fun p hp => lt_trans (hA p hp).2.2 hLQ
  have hegtA : ∀ p ∈ A, p < e := fun p hp => lt_trans (hQgtA p hp) hQe
  have hAodd : ∀ p ∈ A, Odd p := fun p hp =>
    (hAprime p hp).odd_of_ne_two (ne_of_gt (hD2.trans (hA p hp).2.1))
  have he_odd := heprime.odd_of_ne_two (by omega)
  have hQodd := hQprime.odd_of_ne_two (by omega)
  have hMeven : Even (D - 1) := by
    obtain ⟨k,hk⟩ := hD.odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  have hL1even : Even (L - 1) := by
    obtain ⟨k,hk⟩ := hL.odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  have hM1ne : D - 1 ≠ 0 := by omega
  have he_ne_Q : e ≠ Q := ne_of_gt hQe
  have hmAne : mA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hAprime p hp).ne_zero
  have hnne : n ≠ 0 := by
    dsimp only [n]
    exact mul_ne_zero (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne
  have hpf : n.primeFactors = insert e (insert Q A) := by
    have h1 : n.primeFactors = (e * Q ^ (D - 1)).primeFactors ∪ mA.primeFactors :=
      Nat.primeFactors_mul (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne
    have h2 : (e * Q ^ (D - 1)).primeFactors = e.primeFactors ∪ (Q ^ (D - 1)).primeFactors :=
      Nat.primeFactors_mul heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)
    rw [h1, h2, heprime.primeFactors, Nat.primeFactors_pow Q hM1ne, hQprime.primeFactors]
    have h3 : mA.primeFactors = A := by
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨p, hp, hqp⟩ := prime_dvd_prod_exists hq hdvd
        have hqp' : q ∣ p := prime_dvd_pow_imp hq hqp
        have hq1 : q ≠ 1 := by have := hq.one_lt; omega
        have hpeq : p = q := ((hAprime p hp).dvd_iff_eq hq1).mp hqp'
        exact hpeq ▸ hp
      · intro hq
        refine ⟨hAprime q hq, ?_, hmAne⟩
        exact (dvd_pow_self q (by omega : L - 1 ≠ 0)).trans
          (Finset.dvd_prod_of_mem (fun p => p ^ (L - 1)) hq)
    rw [h3]
    ext q
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfac : n.factorization = e.factorization + (Q ^ (D - 1)).factorization + mA.factorization := by
    dsimp only [n]
    rw [Nat.factorization_mul (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne,
        Nat.factorization_mul heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)]
  have hfac_e : n.factorization e = 1 := by
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization e = 1 := heprime.factorization_self
    have h2 : (Q ^ (D - 1)).factorization e = 0 := by
      rw [factorization_pow_apply]
      have h0 : Q.factorization e = 0 := by
        by_contra h
        exact he_ne_Q (hQprime.eq_of_factorization_pos h).symm
      rw [h0, mul_zero]
    have h3 : mA.factorization e = 0 := by
      dsimp only [mA]
      rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hAprime p hp).ne_zero)]
      apply Finset.sum_eq_zero
      intro p hp
      rw [factorization_pow_apply]
      have hne : p ≠ e := by have := hegtA p hp; omega
      have h0 : p.factorization e = 0 := by
        by_contra h
        exact hne ((hAprime p hp).eq_of_factorization_pos h)
      rw [h0, mul_zero]
    omega
  have hfac_p : ∀ p ∈ A, n.factorization p = L - 1 := by
    intro p hp
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization p = 0 := by
      by_contra h
      have := heprime.eq_of_factorization_pos h
      have := hegtA p hp
      omega
    have h2 : (Q ^ (D - 1)).factorization p = 0 := by
      rw [factorization_pow_apply]
      have hne : Q ≠ p := by have := hQgtA p hp; omega
      have h0 : Q.factorization p = 0 := by
        by_contra h
        exact hne (hQprime.eq_of_factorization_pos h)
      rw [h0, mul_zero]
    have h3 : mA.factorization p = L - 1 := by
      dsimp only [mA]
      rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hAprime q hq).ne_zero)]
      have hsum : ∑ q ∈ A, (q ^ (L - 1)).factorization p = ∑ q ∈ A, (L - 1) * q.factorization p := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [factorization_pow_apply]
      rw [hsum, ← Finset.mul_sum]
      have hsum2 : ∑ q ∈ A, q.factorization p = 1 := by
        have hsum3 : ∑ q ∈ A, q.factorization p = ∑ q ∈ A, (if q = p then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          by_cases hqp : q = p
          · subst hqp
            rw [ite_eq_left rfl]
            exact (hAprime q hq).factorization_self
          · rw [ite_eq_right hqp]
            by_contra h
            exact hqp ((hAprime q hq).eq_of_factorization_pos h)
        rw [hsum3, Finset.sum_ite_eq' A p (fun _ => 1)]
        simp [hp]
      rw [hsum2, mul_one]
    omega
  have hodd_n : Odd n := by
    dsimp only [n]
    exact (he_odd.mul hQodd.pow).mul (odd_prod fun p hp => (hAodd p hp).pow)
  have heuler : ∃ e' a s : ℕ, e'.Prime ∧ e' % 4 = 1 ∧ e'.Coprime s ∧ n = e' ^ (4 * a + 1) * s ^ 2 := by
    refine ⟨e, 0, Q ^ ((D - 1) / 2) * ∏ p ∈ A, p ^ ((L - 1) / 2), heprime, he4, ?_, ?_⟩
    · apply Nat.Coprime.mul_right
      · apply Nat.Coprime.pow_right
        rw [Nat.Prime.coprime_iff_not_dvd heprime]
        intro h
        have := Nat.le_of_dvd hQprime.pos h
        omega
      · apply Nat.Coprime.prod_right
        intro p hp
        apply Nat.Coprime.pow_right
        rw [Nat.Prime.coprime_iff_not_dvd heprime]
        intro h
        have := Nat.le_of_dvd (hAprime p hp).pos h
        have := hegtA p hp
        omega
    · dsimp only [n]
      have h1 : (D - 1) / 2 * 2 = D - 1 := by obtain ⟨k, hk⟩ := hMeven; omega
      have h2 : (L - 1) / 2 * 2 = L - 1 := by obtain ⟨k, hk⟩ := hL1even; omega
      have hs : (Q ^ ((D - 1) / 2) * ∏ p ∈ A, p ^ ((L - 1) / 2)) ^ 2 =
          Q ^ (D - 1) * ∏ p ∈ A, p ^ (L - 1) := by
        rw [mul_pow]
        have hA2 : (∏ p ∈ A, p ^ ((L - 1) / 2)) ^ 2 = ∏ p ∈ A, p ^ (L - 1) := by
          rw [← Finset.prod_pow]
          apply Finset.prod_congr rfl
          intro p hp
          rw [← pow_mul, h2]
        have hQ2 : (Q ^ ((D - 1) / 2)) ^ 2 = Q ^ (D - 1) := by rw [← pow_mul, h1]
        rw [hA2, hQ2]
      have he1 : e ^ (4 * 0 + 1) = e := by norm_num
      rw [hs, he1]
      ring
  have he_dvd : e ∣ n := by
    dsimp only [n]
    rw [Nat.mul_assoc]
    exact dvd_mul_right e _
  have hjn : j < n :=
    lt_of_lt_of_le (by omega : j < e) (Nat.le_of_dvd (Nat.pos_of_ne_zero hnne) he_dvd)
  have hwne : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at heq
    omega
  have hcapcard : captured j n ≤ 2 := by
    have hsub : (n.primeFactors.filter fun q =>
        ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
          ∃ k ∈ Finset.Icc 1 j, p ^ k % q = 1) ⊆ {e,Q} := by
      intro q hq
      simp only [Finset.mem_filter] at hq
      obtain ⟨hq,p,hp,_,hdiv,k,hk,hpow⟩ := hq
      rw [hpf,mem_insert,mem_insert] at hq hp
      rcases hq with rfl | rfl | hqA
      · simp
      · simp
      exfalso
      obtain ⟨qprime,hqD,hqL⟩ := hA q hqA
      rcases hp with rfl | rfl | hpA
      · rw [hfac_e,sig_prime_pow heprime,show (1:ℕ)+1=2 from rfl,
            Finset.sum_range_succ,Finset.sum_range_one,pow_zero,pow_one,add_comm,heq] at hdiv
        rcases qprime.dvd_mul.mp hdiv with hd|hd
        · rcases qprime.dvd_mul.mp hd with hd|hd
          · have := Nat.le_of_dvd (by decide : 0 < 2) hd
            omega
          · have hd' := prime_dvd_pow_imp qprime hd
            have := (Nat.prime_dvd_prime_iff_eq qprime hQprime).mp hd'
            omega
        · have := hw q ((Nat.mem_primeFactors_of_ne_zero hwne).mpr ⟨qprime,hd⟩)
          omega
      · obtain ⟨hk1,hkj⟩ := Finset.mem_Icc.mp hk
        exact hord q hqA k hk1 (lt_of_le_of_lt hkj hjD) hpow
      · rw [hfac_p p hpA,sig_prime_pow (hAprime p hpA),Nat.sub_add_cancel hL.one_le] at hdiv
        have hprod : cycloProd {p} L = ∑ i ∈ range L, p^i := by simp [cycloProd]
        have hpos : 0 < ∑ i ∈ range L, p^i := by
          exact Finset.sum_pos (fun i _ => pow_pos (hAprime p hpA).pos i)
            ⟨0,Finset.mem_range.mpr hL.pos⟩
        have hmem : q ∈ (cycloProd {p} L).primeFactors := by
          rw [hprod]
          exact (Nat.mem_primeFactors_of_ne_zero hpos.ne').mpr ⟨qprime,hdiv⟩
        exact Nat.not_le.mpr hqL (cyclo_lower hL q hmem)
    unfold captured
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  have hsub : A ⊆ n.primeFactors := by
    rw [hpf]
    exact (subset_insert Q A).trans (subset_insert e _)
  have bound : 2*(j+1)*(captured j n + 1) ≤ n.primeFactors.card := by
    apply le_trans _ (hc.trans (card_le_card hsub))
    apply le_trans (Nat.mul_le_mul_left _ (show captured j n + 1 ≤ 3 by omega))
    omega
  exact ⟨hjn,hodd_n,heuler,heprime,by omega,he_dvd,hdvd,hnndvd,hlo,hhi,hgap,bound⟩

end Budget9

namespace Budget9
open Finset

theorem square_floor10 (t s : ℕ) (ht : t.Prime) (hs : 0 < s) (hd : t ∣ s) :
    let z := ∏ q ∈ s.primeFactors, q ^ (2*((s.factorization q + 1)/2))
    (1+1/(t:ℝ)+1/(t:ℝ)^2)*(z:ℝ) ≤ (z.divisors.sum id : ℕ) := by
  intro z
  have hz : 0 < z := (square_support s hs).1
  have hmem := ht.mem_primeFactors hd hs.ne'
  have ht2 : t^2 ∣ z := by
    have hf := ht.factorization_pos_of_dvd hs.ne' hd
    exact dvd_trans (pow_dvd_pow t (show 2 ≤ 2*((s.factorization t + 1)/2) by omega))
      (dvd_prod_of_mem (fun q => q ^ (2*((s.factorization q + 1)/2))) hmem)
  obtain ⟨k,hk⟩ := ht2
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hk;exact hz.ne' hk)
  have h1 : k < t*k := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right ht.one_lt hk0
  have h2 : t*k < z := by
    rw [hk,sq,mul_assoc]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right ht.one_lt (Nat.mul_pos ht.pos hk0)
  have htk : t*k ∣ z := by
    rw [hk,sq,mul_assoc]
    exact dvd_mul_left _ _
  have hsub : ({z,t*k,k} : Finset ℕ) ⊆ z.divisors := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hz.ne'⟩
    rcases ha with h|h|h
    · rw [h]
    · exact h.symm ▸ htk
    · rw [h,hk]
      exact dvd_mul_left _ _
  have hn : z + (t*k+k) ≤ (z.divisors.sum id : ℕ) := by
    have he : z ∉ ({t*k,k} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨h2.ne',(h1.trans h2).ne'⟩
    have hne : t*k ∉ ({k} : Finset ℕ) := by simpa only [mem_singleton] using h1.ne'
    have h := sum_le_sum_of_subset_of_nonneg (f:=id) hsub (fun _ _ _ => Nat.zero_le _)
    rwa [sum_insert he,sum_insert hne,sum_singleton] at h
  have htR : (0:ℝ) < t := by exact_mod_cast ht.pos
  calc
    _ = ((z + (t*k+k) : ℕ):ℝ) := by
      rw [hk]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
      field_simp
      ring
    _ ≤ _ := by exact_mod_cast hn
end Budget9

namespace Budget9
open Finset

theorem upper10 (t y : ℕ) (ht : t.Prime) (hy : 0<y) (hc : t.Coprime y)
    (hsmall : (∑ p ∈ y.primeFactors, (1:ℝ)/p) ≤ 3/(100*(t:ℝ)^2)) :
    (((t*y).divisors.sum id : ℕ):ℝ) ≤ (1+1/(t:ℝ)+1/(4*(t:ℝ)^2))*((t*y:ℕ):ℝ) := by
  have ht' : (1:ℝ) < t := by exact_mod_cast ht.one_lt
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht.pos
  have hsig : (∑ d ∈ t.divisors, d) = 1+t := by
    have h : (∑ d ∈ (t^1).divisors, d) = ∑ i ∈ range (1+1), t^i := by rw [Nat.sum_divisors_prime_pow ht]
    simpa [sum_range_succ] using h
  have hd : 3/(100*(t:ℝ)^2) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hs := smooth_bound y hy _ (by positivity : 0 ≤ 3/(100*(t:ℝ)^2)) hsmall hd
  let C : ℝ := 1+1/(t:ℝ)+1/(4*(t:ℝ)^2)
  have hmul : 1+(t:ℝ) ≤ C*t*(1-3/(100*(t:ℝ)^2)) := by
    unfold C
    field_simp
    nlinarith
  change ((∑ d ∈ (t*y).divisors, d : ℕ):ℝ) ≤ C*((t*y:ℕ):ℝ)
  rw [hc.sum_divisors_mul,hsig,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc (C*(t:ℝ)),← mul_assoc C]
  exact mul_le_mul_of_nonneg_left hs (by unfold C;positivity)
end Budget9

namespace Budget9
open Finset Conjectures.OddPerfect.SingleDeficitSeeds_aux

theorem threshold9 (ε : ℝ) (hε : 0 < ε) (D M : ℕ) :
    ∃ B : ℕ, M ≤ B ∧ 0 < B ∧ 8*(D:ℝ)*(1/B) ≤ ε/4 := by
  obtain ⟨a,ha⟩ := exists_nat_gt (8*(D:ℝ)/(ε/4))
  let B := a+M+1
  have hp : (0:ℝ)<B := by unfold B;positivity
  have hh : (a:ℝ) ≤ B := by exact_mod_cast (show a ≤ B by unfold B;omega)
  refine ⟨B,by unfold B;omega,by unfold B;omega,?_⟩
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,mul_comm (ε/4)]
  exact (div_le_iff₀ (by positivity : 0 < ε/4)).mp (ha.le.trans hh)

set_option maxHeartbeats 2000000 in
theorem solve10 (ap : UniformMass)
    (lower : ∀ (q b : ℕ), 0 < q → b < q → b.Coprime q →
      ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → X / 250 ≤ H → H ≤ 2 * X →
        (H : ℝ) / (2 * (q.totient : ℝ) * Real.log (3 * (X : ℝ))) ≤
          (((Ico X (X + H)).filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ))
    (j : ℕ) (hj : 0 < j) :
    ∃ n e s : ℕ, seed j n e ∧ s.Coprime n ∧ sig n = 2*(n/e)*s ∧
    (∀ p ∈ s.primeFactors, j < p) ∧
    let z := ∏ q ∈ s.primeFactors, q ^ (2*((s.factorization q + 1)/2))
    sig s < e ∧ e*z < sig z*s := by
  classical
  obtain ⟨t,htg,ht⟩ := Nat.exists_infinite_primes (10*j+1)
  have htj : 10*j < t := by omega
  have htt : 10 < t := by omega
  have ht2 : t ≤ t^2 := le_self_pow₀ ht.one_lt.le (by decide)
  let ε : ℝ := 1/(100*((t^2:ℕ):ℝ))
  have hε : 0 < ε := by unfold ε;positivity
  obtain ⟨D,hDg,hD⟩ := Nat.exists_infinite_primes (t^2+3)
  have hd : 2 < D := by omega
  have hjd : j < D := by omega
  obtain ⟨A,hA,hc,lo,hi⟩ := cross_primes10 j D D t hj htj (progression_diverges_of_ap lower D hD)
  have hAp : ∀ p ∈ A, Nat.Prime p := fun p h => (hA p h).1
  obtain ⟨N,hN⟩ := cyclo_room10 A hAp t D htt hd lo hi
  obtain ⟨G,hG⟩ := cyclo_small A hAp (t^2) ε hε
  obtain ⟨L,hLg,hL⟩ := Nat.exists_infinite_primes (A.sup id+D+G+N+1)
  have hDL : D < L := by omega
  have hAL : ∀ p ∈ A, p < L := by
    intro p h
    have : p ≤ A.sup id := le_sup (f:=id) h
    omega
  obtain ⟨hjL,hup,hus⟩ := hG L hL (by omega)
  obtain ⟨B,hLB,hB,hBD⟩ := threshold9 ε hε D L
  obtain ⟨m,b,hm,hb,hmco,hmf,hpay⟩ := pay_select A D L B hD hd hL hLB hA hAL
  obtain ⟨Q,hQt,hQ,hQm,hQs⟩ := select_prime ap (fun k => ∑ i ∈ range D,k^i) D B m b
    (B+cycloProd A L) ε hε hB hBD hm hb hmco hmf (geom_roots D (by omega)) (geom_growth D (by omega))
  have hBQ : B < Q := by omega
  have hLQ : L < Q := by omega
  obtain ⟨v,hvEq,hvP,hord⟩ := hpay Q hBQ hQ hQm
  have hgs := (geom_growth D (by omega) Q).1
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero] at hvEq;omega)
  have hvs := lt_of_le_of_lt (recip_divisor v _ B ⟨_,hvEq.trans (Nat.mul_comm _ _)⟩ hgs hvP) hQs
  obtain ⟨C,hQC,hC,hC1⟩ := threshold9 ε hε 1 Q
  obtain ⟨m',b',hm',hb',hco',hf',heul⟩ := euler_class10 D Q C t hd hQ (by omega) hQC ht (by omega) (by omega)
  obtain ⟨e,het,he,hem,hes⟩ := select_prime ap (fun k => k+1) 1 C m' b' (C+v) ε hε hC hC1
    hm' hb' hco' hf' succ_roots succ_growth
  obtain ⟨he4,w,hwEq,hwP⟩ := heul e hem
  have hQe : Q < e := by omega
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero,mul_zero] at hwEq;omega)
  have hws := lt_of_le_of_lt (recip_divisor w (e+1) C (by rw [hwEq];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    (by omega) hwP) hes
  have hvL : ∀ p ∈ v.primeFactors, L < p := fun p hp => hLB.trans_lt (hvP p hp)
  have hwQ : ∀ p ∈ w.primeFactors, Q < p := fun p hp => hQC.trans_lt (hwP p hp)
  have hU : 0 < cycloProd A L := prod_pos fun p _ => (geom_growth L (by omega) p).1
  obtain ⟨hrough,hsum⟩ := recip_join _ v w (t^2) hU hv0 hw0 (by positivity)
    (fun p hp => hjL.trans_le (hup p hp)) (fun p hp => hjL.trans (hvL p hp))
    (fun p hp => hjL.trans (hLQ.trans (hwQ p hp))) hus hvs hws
  let n := e*Q^(D-1)*(∏ p ∈ A,p^(L-1))
  let y := cycloProd A L*v*w
  let s := t*y
  have hy : 0 < y := Nat.mul_pos (Nat.mul_pos hU hv0) hw0
  have htc : t.Coprime y := ht.coprime_iff_not_dvd.mpr (fun h =>
    ht2.not_gt (hrough t (ht.mem_primeFactors h hy.ne')))
  have htD : t < D := by omega
  have htw : ∀ p ∈ (t*w).primeFactors, p < D ∨ Q < p := by
    intro p hp
    rw [Nat.primeFactors_mul ht.ne_zero hw0.ne',ht.primeFactors,mem_union,mem_singleton] at hp
    exact hp.elim (fun h => Or.inl (h.symm ▸ htD)) (fun h => Or.inr (hwQ p h))
  have hsP : ∀ p ∈ s.primeFactors, j < p := by
    intro p hp
    unfold s at hp
    rw [Nat.primeFactors_mul ht.ne_zero hy.ne',ht.primeFactors,mem_union,mem_singleton] at hp
    rcases hp with rfl|h
    · omega
    · have := hrough p h
      omega
  have hn0 : 0 < n := Nat.mul_pos (Nat.mul_pos he.pos (pow_pos hQ.pos _))
    (prod_pos fun p hp => pow_pos (hAp p hp).pos _)
  have hs0 : 0 < s := Nat.mul_pos ht.pos hy
  have hed : e ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨hraw,hsig,hdiv,hcop⟩ := product_data10 (A:=A) hD hL hQ he hDL hLQ hQe
    (fun p hp => ⟨hAp p hp,(hA p hp).2.1,hAL p hp⟩) hvEq hwEq (by omega) (by omega) hvL htw
  have hsEq : cycloProd A L*v*(t*w) = s := by unfold s y;ring
  rw [hsEq] at hsig hcop
  have hx : ((n.divisors.sum id : ℕ):ℝ)/n =
      ((cycloProd A L : ℝ) / ((∏ p ∈ A, p^(L-1) : ℕ) : ℝ)) *
      (((∑ i ∈ range D, Q^i : ℕ) : ℝ) / ((Q^(D-1) : ℕ) : ℝ)) * (((e:ℝ)+1)/e) := by
    unfold n
    rw [hraw,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  obtain ⟨hl,hh⟩ := hN L Q e (by omega) (by omega) (by omega)
  rw [← hx] at hl hh
  rw [Nat.cast_pow] at hsum
  have hsmall := upper10 t y ht hy htc hsum
  have hbig := square_floor10 t s ht hs0 (dvd_mul_right _ _)
  obtain ⟨ha,hb1,hgap,hfinal⟩ := num_finish10 j n e s t hj htj hn0 he.pos hs0 hed hsig hl hh hsmall
    ⟨(square_support s hs0).1,hbig⟩
  have hseed := seed_of_data10 j D L Q e (t*w) n A hj hD hL hQ he hd hjd hDL hLQ hQe he4
    (fun p hp => ⟨hAp p hp,(hA p hp).2.1,hAL p hp⟩) hc hord hwEq htw rfl ha hb1 hgap hdiv
  exact ⟨n,e,s,hseed,hcop,hsig,hsP,hfinal⟩
end Budget9

theorem Conjectures.OddPerfect.RedAForcedSquareExcess : (by
  classical
  exact
    let sigma := fun n : ℕ => n.divisors.sum id
    let captured := fun D n : ℕ => (n.primeFactors.filter fun q =>
      ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sigma (p ^ n.factorization p) ∧
        ∃ h ∈ Finset.Icc 1 D, p ^ h % q = 1).card
    let seed := fun j n r : ℕ =>
      j < n ∧ Odd n ∧ (∃ e a s : ℕ, e.Prime ∧ e % 4 = 1 ∧ e.Coprime s ∧ n = e^(4*a+1)*s^2) ∧
      r.Prime ∧ j < r ∧ r ∣ n ∧ n ∣ r * sigma n ∧ ¬n ∣ sigma n ∧
      n < sigma n ∧ sigma n < 2*n ∧ j * (2*n - sigma n) < n ∧
      2*(j+1)*(captured j n + 1) ≤ n.primeFactors.card
    let squareMultiple := fun s : ℕ => ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2))

    ∀ j : ℕ, 0 < j → ∃ n r s : ℕ,
      seed j n r ∧ s.Coprime n ∧ sigma n = 2 * (n / r) * s ∧
      (∀ q ∈ s.primeFactors, j < q) ∧
      sigma s < r ∧ r * squareMultiple s < sigma (squareMultiple s) * s) := by
  exact Budget9.solve10 Conjectures.Goldbach.CosetLograngeAp
    Task0ca92a344cd3bff02389c0efAux.primes_in_ap_Ico_lower
