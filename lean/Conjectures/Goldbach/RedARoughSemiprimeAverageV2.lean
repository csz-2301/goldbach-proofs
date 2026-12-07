import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Filter Finset ArithmeticFunction
open ErdosStraus.PrimeEstimates.Mertens
open scoped Topology

noncomputable section
namespace SemiprimeMean

/- Count the central region by rows and again by diagonals N = p + b. -/
def band (X : ℕ) := Ioc (X/4) (2*X)

def row (X p : ℕ) := (band X).filter (fun b => X < p+b ∧ p+b ≤ 2*X ∧ p < 2*b ∧ b < 2*p)

def win (N : ℕ) := (range N).filter (fun p => N < 3*p ∧ 3*p < 2*N)

def region (X : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ band X, f p * ∑ b ∈ row X p, g b

def ones : ℕ → ℝ := fun _ => 1

theorem row_eq (X p : ℕ) :
    row X p = Ioc (max (X/4) (max (X-p) (p/2))) (min (2*X) (min (2*X-p) (2*p-1))) := by
  ext b
  simp only [row, band, mem_filter, mem_Ioc]
  omega

theorem region_comm (X : ℕ) (f g : ℕ → ℝ) : region X f g = region X g f := by
  unfold region row
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun p _ => ?_
  simp only [mul_comm (g b), add_comm b p, and_comm]

theorem region_eq (X : ℕ) (f g : ℕ → ℝ) :
    region X f g = ∑ N ∈ Ioc X (2*X), ∑ p ∈ win N, f p * g (N-p) := by
  simp only [region, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.1+z.2,z.1⟩) (fun z _ => ⟨z.2,z.1-z.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p,b⟩ h
    simp only [mem_sigma, row, band, win, mem_Ioc, mem_filter, mem_range] at h ⊢
    omega
  · rintro ⟨N,p⟩ h
    simp only [mem_sigma, row, band, win, mem_Ioc, mem_filter, mem_range] at h ⊢
    omega
  · rintro ⟨p,b⟩ _
    simp
  · rintro ⟨N,p⟩ h
    have hp := mem_range.mp (mem_filter.mp (mem_sigma.mp h).2).1
    simp [Nat.add_sub_of_le hp.le]
  · rintro ⟨p,b⟩ _
    simp

theorem win_size (N : ℕ) : |((win N).card:ℝ) - N/3| ≤ 1 := by
  have he : win N = Ioc (N/3) ((2*N-1)/3) := by
    ext p
    simp only [win, mem_filter, mem_range, mem_Ioc]
    omega
  rw [he, Nat.card_Ioc]
  generalize hk : (2*N-1)/3-N/3 = k
  have h1 : (N:ℝ) ≤ 3*k+3 := by exact_mod_cast (show N ≤ 3*k+3 by omega)
  have h2 : 3*(k:ℝ) ≤ N+3 := by exact_mod_cast (show 3*k ≤ N+3 by omega)
  rw [abs_le]
  constructor <;> linarith

theorem interval_sum (X : ℕ) :
    (∑ n ∈ Ioc X (2*X), (n:ℝ)/3) = (X:ℝ)^2/2 + X/6 := by
  let s := Ioc X (2*X)
  have hreflect : (∑ n ∈ s, ((3*X+1-n:ℕ):ℝ)/3) = ∑ n ∈ s, (n:ℝ)/3 := by
    refine sum_bij' (fun n _ => 3*X+1-n) (fun n _ => 3*X+1-n) ?_ ?_ ?_ ?_ (by intros; rfl)
    all_goals intro n hn; simp only [s, mem_Ioc] at hn ⊢; omega
  have hboth : (∑ n ∈ s, ((3*X+1-n:ℕ):ℝ)/3) + (∑ n ∈ s, (n:ℝ)/3) =
      (X:ℝ) * ((3*X+1)/3) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _n ∈ s, (3*(X:ℝ)+1)/3 := by
        refine sum_congr rfl fun n hn => ?_
        have hn' : n ≤ 3*X+1 := by have := mem_Ioc.mp hn; omega
        rw [Nat.cast_sub hn']
        push_cast
        ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, show s.card = X by unfold s; rw [Nat.card_Ioc]; omega]
  rw [hreflect] at hboth
  unfold s at hboth
  linarith

theorem area (X : ℕ) : |region X ones ones - (X:ℝ)^2/2| ≤ 2*(X:ℝ) := by
  rw [region_eq]
  simp only [ones, sum_const, nsmul_eq_mul, mul_one]
  have h : |(∑ n ∈ Ioc X (2*X), ((win n).card:ℝ)) - ∑ n ∈ Ioc X (2*X), (n:ℝ)/3| ≤ X := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Ioc X (2*X), (1:ℝ) := sum_le_sum fun n _ => win_size n
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*X-X=X by omega, mul_one]
  rw [interval_sum, abs_le] at h
  rw [abs_le]
  constructor <;> linarith

/-- Uniform interval counts, with intervals restricted to the central scale. -/
def regular (X : ℕ) (f : ℕ → ℝ) (a η : ℝ) : Prop :=
  ∀ l u : ℕ, X/4 ≤ l → u ≤ 2*X →
    |(Real.log X) * (∑ p ∈ Ioc l u, f p) - a * ((Ioc l u).card:ℝ)| ≤ η * X

theorem compare_rows {X : ℕ} {f g : ℕ → ℝ} {a η : ℝ} (hf : ∀ p, 0 ≤ f p) (hg : regular X g a η) :
    |Real.log X * region X f g - a * region X f ones| ≤
      (∑ p ∈ band X, f p) * (η*X) := by
  rw [region, region, mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have h : |Real.log X * (∑ b ∈ row X p, g b) - a * ((row X p).card:ℝ)| ≤ η*X := by
    rw [row_eq]
    exact hg _ _ (le_max_left _ _) (min_le_left _ _)
  simp only [ones, sum_const, nsmul_eq_mul, mul_one]
  rw [mul_left_comm (Real.log X), mul_left_comm a, ← mul_sub, abs_mul, abs_of_nonneg (hf p)]
  exact mul_le_mul_of_nonneg_left h (hf p)

theorem estimate_region {X : ℕ} {f g : ℕ → ℝ} {a η : ℝ}
    (hx : 2 ≤ X) (hf : ∀ p, 0 ≤ f p) (hf' : regular X f 1 η) (hg : regular X g a η)
    (ha : 0 ≤ a) (ha' : a ≤ 4) (he : 0 ≤ η) (he' : η ≤ 1) :
    |(Real.log X)^2 * region X f g - a * ((X:ℝ)^2/2)| ≤ 11*η*X^2 + 8*X := by
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hc : ((band X).card:ℝ) ≤ 2*X := by
    unfold band
    rw [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le (2*X) (X/4)
  have heX : 0 ≤ η*X := by positivity
  have hcount : Real.log X * (∑ p ∈ band X, f p) ≤ 3*X := by
    have h := (abs_le.mp (hf' (X/4) (2*X) le_rfl le_rfl)).2
    unfold band at hc ⊢
    linarith only [h,hc,mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg X (α := ℝ))]
  have h₁ := mul_le_mul_of_nonneg_left (compare_rows hf hg) hL
  have haL (x : ℝ) : Real.log X * |x| = |Real.log X * x| := by rw [abs_mul, abs_of_nonneg hL]
  rw [haL] at h₁
  rw [← mul_assoc (Real.log X) (∑ p ∈ band X, f p)] at h₁
  have h₁' := abs_le.mp (h₁.trans (mul_le_mul_of_nonneg_right hcount heX))
  have h₂ := compare_rows (f := ones) (fun _ => zero_le_one) hf'
  rw [region_comm X ones f, one_mul] at h₂
  have hone : (∑ p ∈ band X, ones p) = ((band X).card:ℝ) := by simp [ones]
  rw [hone] at h₂
  have h₂' := abs_le.mp (h₂.trans (mul_le_mul_of_nonneg_right hc heX))
  have h₃ := abs_le.mp (area X)
  have ht := mul_le_mul_of_nonneg_right ha' (show 0 ≤ 2*(X:ℝ)*(η*X) by positivity)
  have hu := mul_le_mul_of_nonneg_right ha' (show 0 ≤ 2*(X:ℝ) by positivity)
  rw [abs_le]
  constructor
  · linarith only [h₁'.1, mul_le_mul_of_nonneg_left h₂'.1 ha, mul_le_mul_of_nonneg_left h₃.1 ha, ht, hu]
  · linarith only [h₁'.2, mul_le_mul_of_nonneg_left h₂'.2 ha, mul_le_mul_of_nonneg_left h₃.2 ha, ht, hu]

/- Logarithmic weights let the two orders of a pair give log (pq).
   A square needs one extra copy of log p. -/
def pmark (n : ℕ) : ℝ := if Nat.Prime n then 1 else 0

def semi (t n : ℕ) : ℝ := if t < n.minFac ∧ cardFactors n = 2 then 1 else 0

def segment (t y : ℕ) := y.primesLE.filter (fun p => t < p)

def ordered (t y : ℕ) : Finset (ℕ × ℕ) :=
  let u := segment t (y/t)
  (u ×ˢ u).filter fun z => z.1 * z.2 ≤ y

def pairLog (z : ℕ × ℕ) : ℝ :=
  Real.log z.2 + if z.1 = z.2 then Real.log z.2 else 0

def wsum (f : ℕ → ℝ) (y : ℕ) := ∑ n ∈ Icc 1 y, f n * Real.log n

theorem mem_segment {t y p : ℕ} : p ∈ segment t y ↔ p.Prime ∧ t < p ∧ p ≤ y := by
  rw [segment, mem_filter, Nat.mem_primesLE]
  tauto

theorem mem_ordered {t y u v : ℕ} (ht : 0 < t) : (u,v) ∈ ordered t y ↔
    u.Prime ∧ v.Prime ∧ t < u ∧ t < v ∧ u*v ≤ y := by
  simp only [ordered, mem_filter, mem_product, mem_segment]
  constructor
  · rintro ⟨⟨⟨hu,htu,_⟩,hv,htv,_⟩,h⟩
    exact ⟨hu,hv,htu,htv,h⟩
  · rintro ⟨hu,hv,htu,htv,h⟩
    exact ⟨⟨⟨hu,htu,(Nat.le_div_iff_mul_le ht).mpr ((Nat.mul_le_mul_left _ htv.le).trans h)⟩,
      hv,htv,(Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm]; exact (Nat.mul_le_mul_right _ htu.le).trans h)⟩,h⟩

theorem of_ordered {t y u v : ℕ} (ht : 0 < t) (h : (u,v) ∈ ordered t y) :
    t < (u*v).minFac ∧ cardFactors (u*v) = 2 := by
  obtain ⟨hu,hv,htu,htv,_⟩ := (mem_ordered ht).mp h
  have hc : cardFactors (u*v) = 2 := by
    rw [cardFactors_mul hu.ne_zero hv.ne_zero, cardFactors_apply_prime hu, cardFactors_apply_prime hv]
  have hp := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors (u*v) by omega)
  have hd := (Nat.minFac_prime hp.ne').dvd_mul.mp (Nat.minFac_dvd (u*v))
  refine ⟨?_,hc⟩
  rcases hd with ha | ha
  · rwa [((Nat.dvd_prime hu).mp ha).resolve_left (Nat.minFac_prime hp.ne').ne_one]
  · rwa [((Nat.dvd_prime hv).mp ha).resolve_left (Nat.minFac_prime hp.ne').ne_one]

theorem factor_two {t b : ℕ} (h : t < b.minFac ∧ cardFactors b = 2) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ t < u ∧ t < v ∧ b = u*v := by
  have hb := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors b by omega)
  let u := b.minFac
  let v := b/u
  have hu : u.Prime := Nat.minFac_prime hb.ne'
  have he : u*v = b := Nat.mul_div_cancel' (Nat.minFac_dvd b)
  have hv0 : v ≠ 0 := by intro hv; rw [hv,mul_zero] at he; omega
  have hc := cardFactors_mul hu.ne_zero hv0
  rw [he, h.2, cardFactors_apply_prime hu] at hc
  have hv : v.Prime := cardFactors_eq_one_iff_prime.mp (by omega)
  have huv : u ≤ v := Nat.minFac_le_of_dvd hv.two_le (he ▸ dvd_mul_left _ _)
  exact ⟨u,v,hu,hv,h.1,lt_of_lt_of_le h.1 huv,he.symm⟩

private theorem fiber {t y b : ℕ} (ht : 0 < t) (hb : b ≤ y) :
    (∑ z ∈ (ordered t y).filter (fun z => z.1*z.2=b), pairLog z) = semi t b * Real.log b := by
  by_cases h : t < b.minFac ∧ cardFactors b = 2
  · rw [semi, ite_eq_left h, one_mul]
    obtain ⟨u,v,hu,hv,htu,htv,rfl⟩ := factor_two h
    have he : (ordered t y).filter (fun z => z.1*z.2=u*v) = {(u,v),(v,u)} := by
      ext ⟨a,c⟩
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hm,heq⟩
        obtain ⟨ha,hc,_⟩ := (mem_ordered ht).mp hm
        change a*c = u*v at heq
        have had : a ∣ u*v := heq ▸ dvd_mul_right _ _
        rcases ha.dvd_mul.mp had with h' | h'
        · have ha' := ((Nat.dvd_prime hu).mp h').resolve_left ha.ne_one
          subst a
          exact Or.inl (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hu.pos heq))
        · have ha' := ((Nat.dvd_prime hv).mp h').resolve_left ha.ne_one
          subst a
          rw [mul_comm u v] at heq
          exact Or.inr (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hv.pos heq))
      · rintro (e|e)
        · rw [e]
          exact ⟨(mem_ordered ht).mpr ⟨hu,hv,htu,htv,hb⟩,rfl⟩
        · rw [e]
          exact ⟨(mem_ordered ht).mpr ⟨hv,hu,htv,htu,by rwa [mul_comm]⟩,mul_comm _ _⟩
    rw [he, Nat.cast_mul, Real.log_mul (by exact_mod_cast hu.ne_zero) (by exact_mod_cast hv.ne_zero)]
    by_cases huv : u = v
    · subst v
      simp [pairLog]
    · rw [sum_insert (by simp [huv]), sum_singleton]
      simp [pairLog,huv,Ne.symm huv,add_comm]
  · rw [semi, ite_eq_right h, zero_mul]
    apply sum_eq_zero
    rintro ⟨a,c⟩ hz
    obtain ⟨hm,heq⟩ := mem_filter.mp hz
    change a*c = b at heq
    exact (h (heq ▸ of_ordered ht hm)).elim

theorem weighted_pairs {t : ℕ} (ht : 0 < t) (y : ℕ) :
    wsum (semi t) y = ∑ z ∈ ordered t y, pairLog z := by
  have hm : ∀ z ∈ ordered t y, z.1*z.2 ∈ Icc 1 y := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_,_,hle⟩ := (mem_ordered ht).mp h
    exact mem_Icc.mpr ⟨Nat.mul_pos ha.pos hb.pos,hle⟩
  rw [← sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => z.1*z.2) hm pairLog]
  exact sum_congr rfl fun _ hn => (fiber ht (mem_Icc.mp hn).2).symm

theorem segment_diff {t y : ℕ} (h : t ≤ y) (f : ℕ → ℝ) :
    (∑ p ∈ segment t y, f p) = (∑ p ∈ y.primesLE, f p) - ∑ p ∈ t.primesLE, f p := by
  have he : (y.primesLE.filter (fun p => ¬ t < p)) = t.primesLE := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesLE, not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun hp => ⟨⟨hp.1.trans h,hp.2⟩,hp.1⟩⟩
  rw [eq_sub_iff_add_eq, ← he]
  exact sum_filter_add_sum_filter_not _ _ _

theorem log_segment {t y : ℕ} (h : t ≤ y) :
    (∑ p ∈ segment t y, Real.log p) = Chebyshev.theta y - Chebyshev.theta t := by
  rw [segment_diff h, Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]

theorem theta_div (y u : ℕ) : Chebyshev.theta ((y:ℝ)/u) = Chebyshev.theta (y/u:ℕ) := by
  rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_div_natCast, Nat.floor_natCast,
    Chebyshev.theta_eq_sum_primesLE_log]

def extra (t y u : ℕ) : ℝ :=
  if u ∈ segment t (y/u) then Real.log u else 0

theorem extra_bounds {t y u : ℕ} (h : u ∈ segment t (y/t)) :
    0 ≤ extra t y u ∧ extra t y u ≤ Real.log u := by
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast (mem_segment.mp h).1.one_le)
  unfold extra
  split_ifs <;> constructor <;> linarith

theorem weighted_rows {t : ℕ} (ht : 0 < t) (y : ℕ) :
    wsum (semi t) y = ∑ u ∈ segment t (y/t),
      (Chebyshev.theta ((y:ℝ)/u) - Chebyshev.theta t + extra t y u) := by
  let U := segment t (y/t)
  rw [weighted_pairs ht, ordered]
  change (∑ z ∈ (U ×ˢ U).filter (fun z => z.1*z.2 ≤ y), pairLog z) = _
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hp,hpt,hpy⟩ := mem_segment.mp hu
  have hty : t ≤ y/u := (Nat.le_div_iff_mul_le hp.pos).mpr (by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le ht).mp hpy)
  have hv : U.filter (fun v => u*v ≤ y) = segment t (y/u) := by
    ext v
    rw [mem_filter, mem_segment, mem_segment, Nat.le_div_iff_mul_le hp.pos, mul_comm v u]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,(Nat.le_div_iff_mul_le ht).mpr
        (by rw [mul_comm]; exact (Nat.mul_le_mul_right _ hpt.le).trans h.2.2)⟩,h.2.2⟩⟩
  change (∑ v ∈ U, if u*v ≤ y then pairLog (u,v) else 0) = _
  rw [← sum_filter, hv, theta_div, ← log_segment hty]
  simp only [pairLog, sum_add_distrib, sum_ite_eq, extra]

theorem wsum_prime (y : ℕ) : wsum pmark y = Chebyshev.theta y := by
  unfold wsum pmark
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, Chebyshev.theta_eq_sum_primesLE_log]
  congr 1
  ext p
  rw [mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩

theorem seg_recip {t y : ℕ} (h : t ≤ y) :
    (∑ p ∈ segment t y, 1/(p:ℝ)) = primeReciprocalSum y - primeReciprocalSum t := by
  have he (m : ℕ) : m.primesLE = primesUpTo m := by
    ext p
    rw [Nat.mem_primesLE, mem_primesUpTo, and_comm]
  rw [segment_diff h, he, he]
  rfl

/- Remove logarithmic weights uniformly on each subinterval of the band. -/
def nearPrefix (X : ℕ) (f : ℕ → ℝ) (a δ : ℝ) : Prop :=
  ∀ y : ℕ, X/4 ≤ y → y ≤ 2*X → |wsum f y - a*y| ≤ δ*X

theorem sum_win {l u : ℕ} (h : l ≤ u) (f : ℕ → ℝ) :
    ∑ b ∈ Ioc l u, f b * Real.log b = wsum f u - wsum f l := by
  have hu : Icc 1 l ∪ Ioc l u = Icc 1 u := by
    ext b
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 l) (Ioc l u) := by
    exact disjoint_left.mpr fun _ hl hu => (not_lt.mpr (mem_Icc.mp hl).2) (mem_Ioc.mp hu).1
  unfold wsum
  rw [← hu, sum_union hd, add_sub_cancel_left]

theorem log_band {X l u b : ℕ} (hx : 0 < X) (hl : X/4 ≤ l) (hu : u ≤ 2*X) (h : b ∈ Ioc l u) :
    |Real.log X - Real.log b| ≤ 4 := by
  obtain ⟨hb,hb'⟩ := mem_Ioc.mp h
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have h₁ := Real.log_le_log hx' (by exact_mod_cast (show X ≤ 4*b by omega) : (X:ℝ) ≤ 4*b)
  have h₂ := Real.log_le_log hp (by exact_mod_cast (show b ≤ 4*X by omega) : (b:ℝ) ≤ 4*X)
  rw [Real.log_mul (by norm_num) hp.ne'] at h₁
  rw [Real.log_mul (by norm_num) hx'.ne'] at h₂
  have h4 := Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)
  rw [abs_le]
  constructor <;> linarith

theorem strip_weight {X : ℕ} {f : ℕ → ℝ} {a δ : ℝ} (hx : 0 < X) (hf : ∀ b, 0 ≤ f b)
    (_ha : 0 ≤ a) (ha' : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hL : 4 + 10/δ ≤ Real.log X) (hw : nearPrefix X f a δ) :
    regular X f a (6*δ) := by
  intro l u hl hu
  by_cases hlu : l ≤ u
  · let S := ∑ b ∈ Ioc l u, f b
    let W := ∑ b ∈ Ioc l u, f b * Real.log b
    let B : ℝ := ((Ioc l u).card:ℝ)
    have hS : 0 ≤ S := sum_nonneg fun b _ => hf b
    have hW : |W - a*B| ≤ 2*δ*X := by
      have h₁ := abs_le.mp (hw u (hl.trans hlu) hu)
      have h₂ := abs_le.mp (hw l hl (hlu.trans hu))
      unfold W B
      rw [sum_win hlu, Nat.card_Ioc, Nat.cast_sub hlu, abs_le]
      constructor <;> linarith
    have hdiff : |Real.log X * S - W| ≤ 4*S := by
      unfold S W
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun b hb => ?_
      rw [mul_comm (f b), ← sub_mul, abs_mul, abs_of_nonneg (hf b)]
      exact mul_le_mul_of_nonneg_right (log_band hx hl hu hb) (hf b)
    have hB : B ≤ 2*(X:ℝ) := by
      unfold B
      rw [Nat.card_Ioc]
      exact_mod_cast (Nat.sub_le u l).trans hu
    have h₀ : (10/δ)*S ≤ 10*X := by
      have hplus := mul_le_mul_of_nonneg_right hL hS
      have hmain := mul_le_mul ha' hB (by unfold B; positivity) (by norm_num)
      linarith only [hplus,hmain,(abs_le.mp hW).2,(abs_le.mp hdiff).2,
        mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg X (α := ℝ))]
    have hsc : S ≤ δ*X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd] at h₀
      linarith
    change |Real.log X * S - a*B| ≤ _
    rw [abs_le] at hW hdiff ⊢
    constructor <;> linarith
  · have he : Ioc l u = ∅ := by ext b; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    rw [he, sum_empty, card_empty, Nat.cast_zero, mul_zero, mul_zero, sub_zero, abs_zero]
    positivity

theorem theta_est {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, |Chebyshev.theta y - y| ≤ δ*y := by
  filter_upwards [Chebyshev.isEquivalent_theta_id.isLittleO.bound hd, eventually_ge_atTop (0:ℝ)] with y h hy
  simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg hy] using h

theorem prime_prefix {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, nearPrefix X pmark 1 δ := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (theta_est (by positivity : 0 < δ/2)))
  filter_upwards [eventually_ge_atTop (4*k:ℕ)] with X hX
  intro y hy hy'
  rw [wsum_prime, one_mul]
  have h : (y:ℝ) ≤ 2*X := by exact_mod_cast hy'
  exact (hk y (by omega)).trans (by nlinarith)

/- The two endpoints for the reciprocal sum grow like t and a constant times t^4. -/
theorem ratio_limit {C : ℝ} (hc : 0 < C) :
    Tendsto (fun x : ℝ => Real.log (Real.log (C*x^4)) - Real.log (Real.log x))
      atTop (𝓝 (Real.log 4)) := by
  have h : Tendsto (fun x : ℝ => Real.log C / Real.log x + 4) atTop (𝓝 4) := by
    simpa using (((tendsto_const_nhds (x := Real.log C)).div_atTop
      Real.tendsto_log_atTop).add_const 4)
  apply ((Real.continuousAt_log (by norm_num : (4:ℝ) ≠ 0)).tendsto.comp h).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (-Real.log C))] with x hx hx'
  have hl := Real.log_pos hx
  have he : Real.log (C*x^4) = Real.log C + 4*Real.log x := by
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow]
    norm_num
  change Real.log (Real.log C / Real.log x + 4) = _
  rw [he, ← Real.log_div (by linarith : Real.log C + 4*Real.log x ≠ 0) hl.ne']
  congr 1
  field_simp

theorem mertens_est {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ δ := by
  obtain ⟨C,_,h⟩ := mertensSecond
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_const_nhds (x := C) |>.div_atTop Real.tendsto_log_atTop).eventually
      (gt_mem_nhds hd)] with x hx hx'
  exact (h x hx).trans (le_of_lt hx')

theorem low_pow {t : ℕ} (ht : 4 ≤ t) : (t:ℝ) ≤ 1/16 * (t:ℝ)^4 := by
  have h : (4:ℝ) ≤ t := by exact_mod_cast ht
  have h' := pow_le_pow_left₀ (by norm_num) h 3
  nlinarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg t (α := ℝ))]

theorem y_bound {t y : ℕ} (ht : 4 ≤ t) (hy : t^5 ≤ 16*y) :
    1/16 * (t:ℝ)^4 ≤ (y:ℝ)/t := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [show (t:ℝ)^5 ≤ 16*y by exact_mod_cast hy]

theorem y_floor {t y : ℕ} (ht : 4 ≤ t) (hy : t^5 ≤ 16*y) : t ≤ y/t := by
  have h := (low_pow ht).trans (y_bound ht hy)
  rw [le_div_iff₀ (by positivity)] at h
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by exact_mod_cast h)

theorem harmonic_good {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, ∀ y : ℕ, t^5 ≤ 16*y → y ≤ 64*t^5 →
      |(∑ p ∈ segment t (y/t), 1/(p:ℝ)) - Real.log 4| ≤ δ := by
  have hd' : 0 < δ/3 := by positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp (mertens_est hd')
  have ha := (ratio_limit (by norm_num : (0:ℝ) < 1/16)).eventually
    (lt_mem_nhds (show Real.log 4 - δ/3 < Real.log 4 by linarith))
  have hb := (ratio_limit (by norm_num : (0:ℝ) < 64)).eventually
    (gt_mem_nhds (show Real.log 4 < Real.log 4 + δ/3 by linarith))
  filter_upwards [eventually_ge_atTop (4:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T),
    tendsto_natCast_atTop_atTop.eventually ha, tendsto_natCast_atTop_atTop.eventually hb]
    with t ht ht' ha' hb'
  intro y hy hy'
  have h₁ := y_bound ht hy
  have h₂ : (y:ℝ)/t ≤ 64*(t:ℝ)^4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [show (y:ℝ) ≤ 64*(t:ℝ)^5 by exact_mod_cast hy']
  have h₀ : 1 < (t:ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hmono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
      Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    Real.log_le_log (Real.log_pos ha) (Real.log_le_log (by linarith) hab)
  have hh₁ := hmono (h₀.trans_le (low_pow ht)) h₁
  have hh₂ := hmono (h₀.trans_le ((low_pow ht).trans h₁)) h₂
  have he₁ := hT t ht'
  have he₂ := hT _ (ht'.trans ((low_pow ht).trans h₁))
  rw [Nat.floor_natCast, abs_le] at he₁
  rw [Nat.floor_div_natCast, Nat.floor_natCast, abs_le] at he₂
  rw [seg_recip (y_floor ht hy), abs_le]
  constructor <;> linarith only [ha',hb',hh₁,hh₂,he₁.1,he₁.2,he₂.1,he₂.2]

/- Apply the prime number theorem to each row. The total weight of squares
   and the common lower endpoint both have lower order. -/
theorem theta_sum {t y : ℕ} {δ : ℝ} (ht : 4 ≤ t)
    (hθ : ∀ x : ℝ, (t:ℝ) ≤ x → |Chebyshev.theta x - x| ≤ δ*x) :
    |(∑ u ∈ segment t (y/t), Chebyshev.theta ((y:ℝ)/u)) -
      y*(∑ u ∈ segment t (y/t), 1/(u:ℝ))| ≤
      δ * (y*(∑ u ∈ segment t (y/t), 1/(u:ℝ))) := by
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun u hu => ?_
  obtain ⟨hp,_,huy⟩ := mem_segment.mp hu
  rw [← mul_div_assoc, mul_one]
  apply hθ
  rw [le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < u)]
  rw [mul_comm]
  exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < t)).mp huy

theorem corrections {t y : ℕ} {δ : ℝ} (ht : 4 ≤ t) (hy : t^5 ≤ 16*y)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 2/δ ≤ Real.log t) (ht' : 1/δ ≤ (t:ℝ))
    (hθ : ∀ x : ℝ, (t:ℝ) ≤ x → |Chebyshev.theta x - x| ≤ δ*x) :
    let U := segment t (y/t)
    ((U.card:ℝ) * Chebyshev.theta t ≤ 2*δ*y) ∧
      (∑ u ∈ U, extra t y u) ≤ 2*δ*y := by
  intro U
  have htp : (0:ℝ) < t := by positivity
  have hc (x : ℝ) (h : (t:ℝ) ≤ x) : Chebyshev.theta x ≤ 2*x := by
    linarith only [(abs_le.mp (hθ x h)).2, mul_le_mul_of_nonneg_right hd' (htp.le.trans h)]
  have hlog : (∑ u ∈ U, Real.log u) ≤ 2 * ((y:ℝ)/t) := by
    unfold U
    rw [log_segment (y_floor ht hy), ← theta_div]
    exact (sub_le_self _ (Chebyshev.theta_nonneg _)).trans (hc _ ((low_pow ht).trans (y_bound ht hy)))
  constructor
  · have hsum : (U.card:ℝ) * (2/δ) ≤ 2 * ((y:ℝ)/t) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun u hu => ?_).trans hlog
      exact hl.trans (Real.log_le_log htp (by exact_mod_cast (mem_segment.mp hu).2.1.le))
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hd htp] at hsum
    have ht₂ := mul_le_mul_of_nonneg_left (hc _ le_rfl) (Nat.cast_nonneg U.card (α := ℝ))
    linarith only [hsum,ht₂]
  · apply (sum_le_sum fun u hu => (extra_bounds hu).2).trans
    apply hlog.trans
    rw [← mul_div_assoc, div_le_iff₀ htp]
    rw [div_le_iff₀ hd] at ht'
    linarith only [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg y (α := ℝ))]

theorem semi_weighted {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ t : ℕ in atTop, ∀ y : ℕ, t^5 ≤ 16*y → y ≤ 64*t^5 →
      |wsum (semi t) y - Real.log 4*y| ≤ 8*δ*y := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (theta_est hd)
  filter_upwards [eventually_ge_atTop (4:ℕ), harmonic_good hd,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/δ)),
    tendsto_natCast_atTop_atTop.eventually
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2/δ)))] with t ht hh hT' ht' hl
  intro y hy hy'
  let U := segment t (y/t)
  let H := ∑ p ∈ U, 1/(p:ℝ)
  have hθ (x : ℝ) (hx : (t:ℝ) ≤ x) := hT x (hT'.trans hx)
  have hH : -δ ≤ H - Real.log 4 ∧ H - Real.log 4 ≤ δ := abs_le.mp (hh y hy hy')
  have h₅ : H ≤ 5 := by linarith only [hH.2,hd',Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  have h₁ := theta_sum (y := y) ht hθ
  have h₂ := corrections ht hy hd hd' hl ht' hθ
  have h₃ : 0 ≤ (U.card:ℝ) * Chebyshev.theta t :=
    mul_nonneg (by positivity) (Chebyshev.theta_nonneg _)
  have h₄ : 0 ≤ ∑ u ∈ U, extra t y u := sum_nonneg fun _ hu => (extra_bounds hu).1
  have h₆ : δ * ((y:ℝ)*H) ≤ 5*δ*y := by
    linarith only [mul_le_mul_of_nonneg_left h₅ (show 0 ≤ δ*y by positivity)]
  have hy0 := Nat.cast_nonneg y (α := ℝ)
  rw [weighted_rows (by omega : 0 < t), sum_add_distrib, sum_sub_distrib, sum_const,
    nsmul_eq_mul, abs_le]
  have h₇ := abs_le.mp (h₁.trans h₆)
  constructor
  · linarith only [h₇.1,h₂.1,h₄,mul_le_mul_of_nonneg_left hH.1 hy0]
  · linarith only [h₇.2,h₂.2,h₃,mul_le_mul_of_nonneg_left hH.2 hy0]

/- Bound the moving fifth root by its values at X and 2X. -/
theorem semi_prefix {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ t : ℕ in atTop, ∀ X : ℕ, t^5 ≤ 2*X → X ≤ 32*t^5 →
      nearPrefix X (semi t) (Real.log 4) δ := by
  filter_upwards [eventually_ge_atTop (4:ℕ), semi_weighted (by positivity : 0 < δ/16)
    (by linarith)] with t ht he
  intro X hX hX' y hy hy'
  have ht' := Nat.pow_le_pow_left ht 5
  have h₁ : t^5 ≤ 16*y := by omega
  have h₂ : y ≤ 64*t^5 := by omega
  apply (he y h₁ h₂).trans
  linarith only [mul_le_mul_of_nonneg_left (by exact_mod_cast hy' : (y:ℝ) ≤ 2*X) hd.le]

def cutoff (n : ℕ) := Nat.nthRoot 5 n

theorem cutoff_le (n : ℕ) : (cutoff n)^5 ≤ n :=
  (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mp le_rfl

theorem cutoff_large {n : ℕ} (hn : 32 ≤ n) : 2 ≤ cutoff n :=
  (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mpr hn

theorem cutoff_mono : Monotone cutoff := by
  intro n m h
  exact (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mpr ((cutoff_le n).trans h)

theorem cutoff_lt {n b : ℕ} : cutoff n < b ↔ n < b^5 := Nat.nthRoot_lt_iff (by decide)

theorem cutoff_lower {n : ℕ} (hn : 32 ≤ n) : n ≤ 32*(cutoff n)^5 := by
  have h := cutoff_large hn
  have h₁ := (cutoff_lt (n := n) (b := cutoff n + 1)).mp (by omega)
  have h₂ := Nat.pow_le_pow_left (show cutoff n + 1 ≤ 2*cutoff n by omega) 5
  rw [mul_pow] at h₂
  exact h₁.le.trans h₂

theorem cutoff_tends : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n^5)] with m hm
  exact (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mpr hm

theorem semi_both {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ X : ℕ in atTop,
      nearPrefix X (semi (cutoff X)) (Real.log 4) δ ∧
      nearPrefix X (semi (cutoff (2*X))) (Real.log 4) δ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (semi_prefix hd hd')
  filter_upwards [eventually_ge_atTop (32:ℕ),
    cutoff_tends.eventually (eventually_ge_atTop T)] with X hx h
  exact ⟨hT _ h _ ((cutoff_le X).trans (by omega)) (cutoff_lower hx),
    hT _ (h.trans (cutoff_mono (by omega : X ≤ 2*X))) _ (cutoff_le (2*X))
      ((show X ≤ 2*X by omega).trans (cutoff_lower (by omega)))⟩

/- In the central range, all contributing summands have odd p and odd N - p. -/
def tally (N j : ℕ) : ℝ :=
  (((range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧
    N < (N-p).minFac^5 ∧ cardFactors (N-p) = j)).card : ℝ)

theorem win_large {N p : ℕ} (hn : 32 ≤ N) (hp : p ∈ win N) :
    3 ≤ p ∧ 3 ≤ N-p ∧ N < (N-p)^5 := by
  simp only [win, mem_filter, mem_range] at hp
  have hb : 3 ≤ N-p := by omega
  have hpow : (N-p)^2 ≤ (N-p)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ := Nat.mul_le_mul_right (N-p) hb
  rw [sq] at hpow
  exact ⟨by omega,hb,by omega⟩

theorem tally_eq {N : ℕ} (hn : 32 ≤ N) (j : ℕ) :
    tally N j = ∑ p ∈ win N, pmark p *
      (if cutoff N < (N-p).minFac ∧ cardFactors (N-p) = j then 1 else 0) := by
  let S := (range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧
    N < (N-p).minFac^5 ∧ cardFactors (N-p) = j)
  have he : S = (win N).filter (fun p => p.Prime ∧
      cutoff N < (N-p).minFac ∧ cardFactors (N-p) = j) := by
    ext p
    simp only [S, win, mem_filter, mem_range, cutoff_lt]
    constructor
    · rintro ⟨a,b,c,d,_,e,f⟩
      exact ⟨⟨a,c,d⟩,b,e,f⟩
    · rintro ⟨⟨a,c,d⟩,b,e,f⟩
      exact ⟨a,b,c,d,by omega,e,f⟩
  have hw : tally N j = ∑ _p ∈ S, (1:ℝ) := by simp [tally,S]
  rw [hw,he,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : p.Prime <;> simp [pmark,h]

theorem tally_two {N : ℕ} (hn : 32 ≤ N) :
    tally N 2 = ∑ p ∈ win N, pmark p * semi (cutoff N) (N-p) := tally_eq hn 2

theorem tally_one {N : ℕ} (hn : 32 ≤ N) :
    tally N 1 = ∑ p ∈ win N, pmark p * pmark (N-p) := by
  rw [tally_eq hn]
  refine sum_congr rfl fun p hp => ?_
  have hb := (win_large hn hp).2.2
  by_cases h : (N-p).Prime
  · simp [pmark,h,cutoff_lt,hb]
  · simp [pmark,cardFactors_eq_one_iff_prime,h]

theorem tally_odd {N : ℕ} (hn : 32 ≤ N) (ho : ¬Even N) (j : ℕ) : tally N j = 0 := by
  rw [tally_eq hn]
  refine sum_eq_zero fun p hp => ?_
  by_cases h : p.Prime
  · have hl := win_large hn hp
    have hpo := h.odd_of_ne_two (by omega)
    have hpb : 2 ∣ N-p := by
      rw [Nat.even_iff] at ho
      rw [Nat.odd_iff] at hpo
      omega
    have he := (Nat.minFac_eq_two_iff _).mpr hpb
    have hcut : ¬cutoff N < (N-p).minFac := by
      rw [he]
      exact not_lt.mpr (cutoff_large hn)
    simp [hcut]
  · simp [pmark,h]

def total (X : ℕ) : ℝ :=
  ∑ N ∈ (Ioc X (2*X)).filter (fun m : ℕ => Even m), (tally N 2 - tally N 1)

theorem pmark_nn (p : ℕ) : 0 ≤ pmark p := by unfold pmark; split <;> norm_num

theorem semi_nn (t n : ℕ) : 0 ≤ semi t n := by unfold semi; split <;> norm_num

theorem semi_anti {k r : ℕ} (h : k ≤ r) (b : ℕ) : semi r b ≤ semi k b := by
  by_cases hb : r < b.minFac ∧ cardFactors b = 2
  · simp [semi,hb,h.trans_lt hb.1]
  · simpa [semi,hb] using semi_nn k b

theorem total_bounds {X : ℕ} (hx : 32 ≤ X) :
    region X pmark (semi (cutoff (2*X))) - region X pmark pmark ≤ total X ∧
    total X ≤ region X pmark (semi (cutoff X)) - region X pmark pmark := by
  have he : total X = (∑ N ∈ Ioc X (2*X), tally N 2) - region X pmark pmark := by
    rw [total, sum_filter, region_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun N hN => ?_
    have hn := hx.trans (mem_Ioc.mp hN).1.le
    rw [← tally_one hn]
    split
    · rfl
    · rename_i h
      rw [tally_odd hn h, tally_odd hn h, sub_zero]
  rw [he, sub_le_sub_iff_right, sub_le_sub_iff_right, region_eq, region_eq]
  constructor
  · refine sum_le_sum fun N hN => ?_
    obtain ⟨h,h'⟩ := mem_Ioc.mp hN
    rw [tally_two (hx.trans h.le)]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (semi_anti (cutoff_mono h') _) (pmark_nn p)
  · refine sum_le_sum fun N hN => ?_
    have h := (mem_Ioc.mp hN).1.le
    rw [tally_two (hx.trans h)]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (semi_anti (cutoff_mono h) _) (pmark_nn p)

/- Use the two fixed cutoffs to squeeze the count with a moving cutoff. -/
theorem scaled {ε δ : ℝ} {X : ℕ} (hx : 32 ≤ X) (hε : 0 < ε)
    (he : 32/ε ≤ (X:ℝ)) (hd : 0 < δ) (hd' : δ ≤ 1/6) (hdε : δ ≤ ε/264)
    (hl : 4 + 10/δ ≤ Real.log X)
    (hp : nearPrefix X pmark 1 δ) (hk : nearPrefix X (semi (cutoff X)) (Real.log 4) δ)
    (hr : nearPrefix X (semi (cutoff (2*X))) (Real.log 4) δ) :
    |total X - ((Real.log 4-1)/2)*(X:ℝ)^2/(Real.log X)^2| ≤ ε*(X:ℝ)^2/(Real.log X)^2 := by
  have h0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have h4 := Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)
  have hδ : δ ≤ 1 := by linarith
  have hη : 6*δ ≤ 1 := by linarith
  have hx' : 2 ≤ X := by omega
  have hf := strip_weight (by omega : 0 < X) pmark_nn zero_le_one (by norm_num) hd hδ hl hp
  have reg (t : ℕ) (h : nearPrefix X (semi t) (Real.log 4) δ) :=
    strip_weight (by omega : 0 < X) (semi_nn t) h0 h4 hd hδ hl h
  have hpp := abs_le.mp (estimate_region hx' pmark_nn hf hf zero_le_one (by norm_num)
    (by positivity) hη)
  have hpk := abs_le.mp (estimate_region hx' pmark_nn hf (reg _ hk) h0 h4 (by positivity) hη)
  have hpr := abs_le.mp (estimate_region hx' pmark_nn hf (reg _ hr) h0 h4 (by positivity) hη)
  have hL := Real.log_pos (by exact_mod_cast (show 1 < X by omega) : (1:ℝ) < X)
  have h₁ := mul_le_mul_of_nonneg_left (total_bounds hx).1 (sq_nonneg (Real.log X))
  have h₂ := mul_le_mul_of_nonneg_left (total_bounds hx).2 (sq_nonneg (Real.log X))
  have hshort : 16*(X:ℝ) ≤ ε*X^2/2 := by
    rw [div_le_iff₀ hε] at he
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg X (α := ℝ))]
  have herr : 132*δ*X^2 ≤ ε*X^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right hdε (sq_nonneg (X:ℝ))]
  have hdL : 0 < (Real.log X)^2 := by positivity
  rw [← mul_div_cancel_right₀ (total X) hdL.ne', ← sub_div, abs_div, abs_of_pos hdL]
  apply div_le_div_of_nonneg_right _ hdL.le
  rw [abs_le]
  constructor
  · linarith only [h₁,hpp.2,hpr.1,hshort,herr]
  · linarith only [h₂,hpp.1,hpk.2,hshort,herr]

theorem mean (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X ≥ X₀,
    |total X - ((Real.log 4-1)/2)*(X:ℝ)^2/(Real.log X)^2| ≤ ε*(X:ℝ)^2/(Real.log X)^2 := by
  let δ := min (1/6:ℝ) (ε/264)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/6 := min_le_left _ _
  have he : ∀ᶠ X : ℕ in atTop, 4 ≤ X ∧
      |total X - ((Real.log 4-1)/2)*(X:ℝ)^2/(Real.log X)^2| ≤ ε*(X:ℝ)^2/(Real.log X)^2 := by
    filter_upwards [eventually_ge_atTop (32:ℕ), prime_prefix hd, semi_both hd (by linarith),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (32/ε)),
      tendsto_natCast_atTop_atTop.eventually
        (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 + 10/δ)))]
      with X hx hp hs hX hL
    exact ⟨by omega,scaled hx hε hX hd hd' (min_le_right _ _) hL hp hs.1 hs.2⟩
  obtain ⟨X₀,h⟩ := eventually_atTop.mp he
  exact ⟨X₀,(h _ le_rfl).1,fun X hX => (h X hX).2⟩

end SemiprimeMean
end

theorem Conjectures.Goldbach.RedARoughSemiprimeAverageV2 : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X ≥ X₀,
    let T := fun N j : ℕ => (((Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5 ∧ ArithmeticFunction.cardFactors (N-p)=j)).card : ℝ)
    |(∑ N ∈ (Finset.Ioc X (2*X)).filter (fun n : ℕ => Even n), (T N 2 - T N 1)) - ((Real.log 4-1)/2)*(X:ℝ)^2/(Real.log X)^2| ≤ ε*(X:ℝ)^2/(Real.log X)^2) := by
  exact SemiprimeMean.mean
