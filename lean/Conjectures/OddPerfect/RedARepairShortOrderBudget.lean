import Conjectures.OddPerfect.RedAFirstRepairPrime

namespace RepairShortBudget.Geom

open Finset

def geom (p d : ℕ) : ℕ := ∑ i ∈ range d, p ^ i

private lemma nat_mod_of_lt {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h

private lemma nat_mul_add_mod (m x y : ℕ) : Nat.mod (m * x + y) m = Nat.mod y m :=
  Nat.mul_add_mod m x y

lemma geom_pos {p d : ℕ} (hd : 0 < d) : 0 < geom p d := by
  have h0 : 0 ∈ range d := mem_range.mpr hd
  have h1 : p ^ 0 ≤ ∑ i ∈ range d, p ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  change 0 < ∑ i ∈ range d, p ^ i
  simp only [pow_zero] at h1
  omega

lemma geom_eq_sigma {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    geom p d = (p ^ (d - 1)).divisors.sum id := by
  change ∑ i ∈ range d, p ^ i = ∑ x ∈ (p ^ (d - 1)).divisors, x
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Nat.sub_add_cancel hd]

lemma geom_mul_sub_one {p d : ℕ} (hp : 1 ≤ p) :
    geom p d * (p - 1) = p ^ d - 1 := by
  have h : geom p d * (p - 1) + 1 = p ^ d := by
    induction d with
    | zero => simp [geom]
    | succ n ih =>
      rw [geom, sum_range_succ, add_mul]
      have h1 : p ^ n * (p - 1) + p ^ n = p ^ (n + 1) := by
        rw [pow_succ]
        conv_lhs => rhs; rw [← mul_one (p ^ n)]
        rw [← mul_add, Nat.sub_add_cancel hp]
      have h2 : (∑ i ∈ range n, p ^ i) * (p - 1) + 1 = p ^ n := ih
      omega
  omega

lemma dvd_pow_sub_one_of_dvd_geom {p d q : ℕ} (hp : 1 ≤ p) (h : q ∣ geom p d) :
    q ∣ p ^ d - 1 := by
  rw [← geom_mul_sub_one hp]
  exact h.trans (dvd_mul_right _ _)

lemma geom_mul_factor (x a b : ℕ) :
    geom x (a * b) = geom x a * geom (x ^ a) b := by
  induction b with
  | zero => simp [geom]
  | succ n ih =>
    rw [Nat.mul_succ, geom, sum_range_add, ← geom, ih]
    conv_rhs => rw [show geom (x ^ a) (n + 1) = geom (x ^ a) n + (x ^ a) ^ n by
      rw [geom, sum_range_succ, ← geom], mul_add]
    congr 1
    rw [geom, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul, mul_comm]

lemma geom_mod_one {p d q : ℕ} (hp : p ≡ 1 [MOD q]) : geom p d ≡ d [MOD q] := by
  have h : geom p d ≡ ∑ _i ∈ range d, (1 : ℕ) [MOD q] := by
    unfold geom
    exact Nat.ModEq.sum fun i _ => by simpa only [one_pow] using hp.pow i
  simpa using h

lemma geom_mod_neg_one_of_odd {p d q : ℕ} (hd : Odd d) (hp : q ∣ p + 1) :
    geom p d ≡ 1 [MOD q] := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp [geom]; exact Nat.ModEq.refl 1
  | succ n ih =>
    have hstep : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [hstep, geom, sum_range_succ, sum_range_succ, ← geom]
    have hpair : q ∣ p ^ (2 * n + 1) + p ^ (2 * n + 1 + 1) := by
      have hid : p ^ (2 * n + 1) + p ^ (2 * n + 1 + 1) = p ^ (2 * n + 1) * (p + 1) := by
        rw [pow_succ]; ring
      rw [hid]
      exact dvd_mul_of_dvd_right hp _
    have hzero : p ^ (2 * n + 1) + p ^ (2 * n + 1 + 1) ≡ 0 [MOD q] :=
      Nat.modEq_zero_iff_dvd.mpr hpair
    rw [add_assoc]
    simpa using ih.add hzero

lemma not_dvd_geom_of_modEq_neg_one {p d q : ℕ} (hd : Odd d) (hq : q.Prime) (hp : q ∣ p + 1) :
    ¬ q ∣ geom p d := by
  intro hdiv
  have h1 := geom_mod_neg_one_of_odd hd hp
  have h2 := (h1.dvd_iff (dvd_refl q)).mp hdiv
  exact hq.not_dvd_one h2

lemma not_dvd_geom_of_modEq_one {p d q : ℕ} (hp : p ≡ 1 [MOD q]) (hd : ¬ q ∣ d) :
    ¬ q ∣ geom p d := by
  intro hdiv
  exact hd (((geom_mod_one hp).dvd_iff (dvd_refl q)).mp hdiv)

lemma geom_prime_dvd_cases {p P q : ℕ} (hP : P.Prime) (hq : q.Prime) (hp : 1 ≤ p)
    (hdvd : q ∣ geom p P) :
    q = P ∨ (¬ q ∣ p - 1 ∧ P ∣ q - 1 ∧ ∀ h, 1 ≤ h → h < P → Nat.mod (p ^ h) q ≠ 1) := by
  by_cases h1 : q ∣ p - 1
  · left
    have hmod : p ≡ 1 [MOD q] := by
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp
      rw [← this]
      simpa using (Nat.modEq_zero_iff_dvd.mpr h1).add_right 1
    have hqP : q ∣ P := ((geom_mod_one hmod).dvd_iff (dvd_refl q)).mp hdvd
    exact ((Nat.dvd_prime hP).mp hqP).resolve_left hq.ne_one
  · right
    let : Fact q.Prime := ⟨hq⟩
    let x : ZMod q := p
    have hpow : q ∣ p ^ P - 1 := dvd_pow_sub_one_of_dvd_geom hp hdvd
    have hxP : x ^ P = 1 := by
      have h0 : ((p ^ P - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpow
      have hge : 1 ≤ p ^ P := one_le_pow₀ hp
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have hx1 : x ≠ 1 := by
      intro hx
      apply h1
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hp, Nat.cast_one]
      exact sub_eq_zero.mpr hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow hP.ne_zero] at hxP
      exact zero_ne_one hxP
    have hord : orderOf x = P :=
      ((Nat.dvd_prime hP).mp (orderOf_dvd_of_pow_eq_one hxP)).resolve_left
        (fun h => hx1 (orderOf_eq_one_iff.mp h))
    have hPdvd : P ∣ q - 1 := by
      have hcard := ZMod.orderOf_dvd_card_sub_one hx0
      rwa [hord] at hcard
    refine ⟨h1, hPdvd, ?_⟩
    intro h hh1 hhP hmod1
    have hxh : x ^ h = 1 := by
      have hm : Nat.mod (p ^ h) q = Nat.mod 1 q := by
        rw [hmod1, nat_mod_of_lt hq.one_lt]
      have hcast := (ZMod.natCast_eq_natCast_iff' (p ^ h) 1 q).mpr hm
      simpa [x] using hcast
    exact pow_ne_one_of_lt_orderOf (by omega) (hord ▸ hhP) hxh

lemma geom_prime_no_short_order {p P q j : ℕ} (hP : P.Prime) (hq : q.Prime) (hp : 1 ≤ p)
    (hjP : j < P) (hne : q ≠ P) (hdvd : q ∣ geom p P) :
    ∀ h ∈ Icc 1 j, Nat.mod (p ^ h) q ≠ 1 := by
  have hc := (geom_prime_dvd_cases hP hq hp hdvd).resolve_left hne
  intro h hh
  have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
  have hhj : h ≤ j := (mem_Icc.mp hh).2
  exact hc.2.2 h hh1 (by omega)

lemma geom_prime_coprime_of_not_one_mod {p P r : ℕ} (hP : P.Prime) (hr : r.Prime) (hp : 1 ≤ p)
    (hne : r ≠ P) (hmod : Nat.mod r P ≠ 1) : ¬ r ∣ geom p P := by
  intro hdvd
  have hc := (geom_prime_dvd_cases hP hr hp hdvd).resolve_left hne
  obtain ⟨k, hk⟩ := hc.2.1
  have hr1 : 1 ≤ r := hr.one_lt.le
  have heq : r = P * k + 1 := by omega
  have h1 : Nat.mod r P = 1 := by
    rw [heq, nat_mul_add_mod, nat_mod_of_lt hP.one_lt]
  exact hmod h1

lemma geom_factorization_mul {x a b q : ℕ} (hx : 1 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hqa : q ∣ geom x a) (hqb : ¬ q ∣ b) :
    (geom x (a * b)).factorization q = (geom x a).factorization q := by
  rw [geom_mul_factor, Nat.factorization_mul (geom_pos ha).ne' (geom_pos hb).ne',
    Finsupp.add_apply]
  have hpow : q ∣ x ^ a - 1 := dvd_pow_sub_one_of_dvd_geom hx hqa
  have hmod : x ^ a ≡ 1 [MOD q] := by
    have hge : 1 ≤ x ^ a := one_le_pow₀ hx
    have hsub := Nat.modEq_zero_iff_dvd.mpr hpow
    simpa [Nat.sub_add_cancel hge] using hsub.add_right 1
  have hnot : ¬ q ∣ geom (x ^ a) b := not_dvd_geom_of_modEq_one hmod hqb
  rw [Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]

def geomDeriv (x d : ℕ) : ℕ := ∑ i ∈ range d, i * x ^ (i - 1)

lemma geom_taylor_mod (x t m d q : ℕ) (hm : 1 ≤ m) :
    geom (x + t * q ^ m) d ≡ geom x d + t * q ^ m * geomDeriv x d [MOD q ^ (m + 1)] := by
  have hpow_step : ∀ i : ℕ,
      (x + t * q ^ m) ^ i ≡ x ^ i + t * q ^ m * (i * x ^ (i - 1)) [MOD q ^ (m + 1)] := by
    intro i
    induction i with
    | zero =>
      simp only [pow_zero, zero_mul, mul_zero, add_zero]
      exact Nat.ModEq.refl 1
    | succ n ih =>
      have hsq : q ^ (m + 1) ∣ (t * q ^ m) * (t * q ^ m) := by
        have h2m : m + 1 ≤ m + m := by omega
        have hd : q ^ (m + 1) ∣ q ^ m * q ^ m := by
          rw [← pow_add]
          exact pow_dvd_pow q h2m
        exact hd.trans ⟨t * t, by ring⟩
      have h1 := ih.mul_right (x + t * q ^ m)
      have hexp :
          (x ^ n + t * q ^ m * (n * x ^ (n - 1))) * (x + t * q ^ m) =
            (x ^ (n + 1) + t * q ^ m * ((n + 1) * x ^ n)) +
              (t * q ^ m) * (t * q ^ m) * (n * x ^ (n - 1)) := by
        cases n with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [pow_succ, pow_succ]
          ring
      rw [pow_succ, Nat.add_sub_cancel]
      refine h1.trans ?_
      rw [hexp]
      have hzero : (t * q ^ m) * (t * q ^ m) * (n * x ^ (n - 1)) ≡ 0 [MOD q ^ (m + 1)] :=
        Nat.modEq_zero_iff_dvd.mpr (hsq.trans (dvd_mul_right _ _))
      simpa only [add_zero] using (Nat.ModEq.refl _).add hzero
  have hsum := Nat.ModEq.sum (s := range d) fun i _ => hpow_step i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  exact hsum

lemma geom_deriv_coprime {x d q : ℕ} (hq : q.Prime) (hd0 : 0 < d) (hdq : d < q)
    (hdiv : q ∣ geom x d) : ¬ q ∣ geomDeriv x d := by
  let : Fact q.Prime := ⟨hq⟩
  have hpoly : ∀ n : ℕ, ((geom x n : ZMod q)) + ((x : ZMod q) - 1) * (geomDeriv x n : ZMod q) =
      (n : ZMod q) * (x : ZMod q) ^ (n - 1) := by
    intro n
    induction n with
    | zero => simp [geom, geomDeriv]
    | succ k ih =>
      have hg : (geom x (k + 1) : ZMod q) = (geom x k : ZMod q) + (x : ZMod q) ^ k := by
        rw [geom, sum_range_succ, ← geom]
        push_cast
        rfl
      have hgd : (geomDeriv x (k + 1) : ZMod q) =
          (geomDeriv x k : ZMod q) + (k : ZMod q) * (x : ZMod q) ^ (k - 1) := by
        rw [geomDeriv, sum_range_succ, ← geomDeriv]
        push_cast
        rfl
      rw [hg, hgd, mul_add, ← add_assoc, add_right_comm _ ((x : ZMod q) ^ k), ih]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        push_cast
        rw [pow_succ]
        ring
  have hgid : (geom x d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hrel := hpoly d
  rw [hgid, zero_add] at hrel
  have hxne0 : (x : ZMod q) ≠ 0 := by
    intro hx0
    have hqx : q ∣ x := (ZMod.natCast_eq_zero_iff _ _).mp hx0
    have hgeom1 : geom x d ≡ 1 [MOD q] := by
      cases d with
      | zero => omega
      | succ k =>
        rw [geom, sum_range_succ']
        have h0 : ∑ i ∈ range k, x ^ (i + 1) ≡ 0 [MOD q] := by
          apply Nat.modEq_zero_iff_dvd.mpr
          exact Finset.dvd_sum fun i _ => hqx.trans (dvd_pow_self x (by omega))
        simpa [pow_zero] using h0.add_right 1
    exact hq.not_dvd_one ((hgeom1.dvd_iff (dvd_refl q)).mp hdiv)
  have hdne0 : (d : ZMod q) ≠ 0 := by
    intro hd0z
    have hqd : q ∣ d := (ZMod.natCast_eq_zero_iff _ _).mp hd0z
    have := Nat.le_of_dvd hd0 hqd
    omega
  intro hder
  have hder0 : (geomDeriv x d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hder
  rw [hder0, mul_zero] at hrel
  exact mul_ne_zero hdne0 (pow_ne_zero _ hxne0) hrel.symm

lemma hensel_geom_lift {P q k : ℕ} (hP : P.Prime) (hq : q.Prime) (hPq : P ∣ q - 1) (hk : 1 ≤ k) :
    ∃ u : ℕ, u.Coprime (q ^ (k + 1)) ∧ q ^ k ∣ geom u P ∧ ¬ q ^ (k + 1) ∣ geom u P ∧
      (geom u P).factorization q = k ∧ ∀ h, 1 ≤ h → h < P → Nat.mod (u ^ h) q ≠ 1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  have hg' : orderOf g = q - 1 := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using hg
  have hq2 := hq.two_le
  have hg0 : orderOf g ≠ 0 := by omega
  have hPg : P ∣ orderOf g := hg' ▸ hPq
  let a : (ZMod q)ˣ := g ^ (orderOf g / P)
  have ha : orderOf a = P := orderOf_pow_orderOf_div hg0 hPg
  let x : ZMod q := a
  have hx : orderOf x = P := orderOf_units.trans ha
  have hxP : x ^ P = 1 := hx ▸ pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hx
    exact hP.ne_one hx.symm
  have hgx : (geom x.val P : ZMod q) = 0 := by
    have hmul : (x - 1) * (geom x.val P : ZMod q) = 0 := by
      have hcast : (geom x.val P : ZMod q) = ∑ i ∈ range P, x ^ i := by
        simp [geom, x]
      rw [hcast, mul_comm, geom_sum_mul, hxP, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx1)
  have hbase_dvd : q ∣ geom x.val P := (ZMod.natCast_eq_zero_iff _ _).mp hgx
  have hxpos : 1 ≤ x.val := by
    by_contra h0
    have hxv : x.val = 0 := by omega
    have hx0 : x = 0 := by simpa [hxv] using (ZMod.natCast_zmod_val x).symm
    rw [hx0, zero_pow hP.ne_zero] at hxP
    exact zero_ne_one hxP
  have hPq_lt : P < q := by
    have := Nat.le_of_dvd (by omega : 0 < q - 1) hPq
    omega
  have hstep : ∀ m : ℕ, 1 ≤ m → ∃ u : ℕ, u ≡ x.val [MOD q] ∧ 1 ≤ u ∧ q ^ m ∣ geom u P := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      exact ⟨x.val, Nat.ModEq.refl _, hxpos, by simpa using hbase_dvd⟩
    | succ n hn ih =>
      obtain ⟨u, humod, hu1, hudvd⟩ := ih
      have huq : q ∣ geom u P := (dvd_pow_self q (by omega : n ≠ 0)).trans hudvd
      have hder := geom_deriv_coprime hq hP.pos hPq_lt huq
      obtain ⟨r, hr⟩ := hudvd
      let dz : ZMod q := geomDeriv u P
      have hdz : dz ≠ 0 := fun h0 => hder ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      let t : ℕ := (-(r : ZMod q) * dz⁻¹).val
      refine ⟨u + t * q ^ n, ?_, by omega, ?_⟩
      · have hq0 : t * q ^ n ≡ 0 [MOD q] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
        simpa using humod.add hq0
      · have htay := geom_taylor_mod u t n P q hn
        apply (htay.dvd_iff (dvd_refl _)).mpr
        rw [hr, show q ^ n * r + t * q ^ n * geomDeriv u P = q ^ n * (r + t * geomDeriv u P) by ring,
          pow_succ]
        apply Nat.mul_dvd_mul_left (q ^ n)
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        have htval : (t : ZMod q) = -(r : ZMod q) * dz⁻¹ := ZMod.natCast_zmod_val _
        change (r : ZMod q) + (t : ZMod q) * dz = 0
        rw [htval, mul_assoc, inv_mul_cancel₀ hdz, mul_one, add_neg_cancel]
  obtain ⟨u0, hu0mod, hu01, hu0dvd⟩ := hstep k hk
  have hu0q : q ∣ geom u0 P := (dvd_pow_self q (by omega : k ≠ 0)).trans hu0dvd
  have hder0 := geom_deriv_coprime hq hP.pos hPq_lt hu0q
  have finish (u : ℕ) (humod : u ≡ x.val [MOD q])
      (hd1 : q ^ k ∣ geom u P) (hd2 : ¬ q ^ (k + 1) ∣ geom u P) :
      u.Coprime (q ^ (k + 1)) ∧ q ^ k ∣ geom u P ∧ ¬ q ^ (k + 1) ∣ geom u P ∧
        (geom u P).factorization q = k ∧ ∀ h, 1 ≤ h → h < P → Nat.mod (u ^ h) q ≠ 1 := by
    have hucop : u.Coprime q := by
      apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      intro hqu
      have hqx : q ∣ x.val := (humod.dvd_iff (dvd_refl q)).mp hqu
      have hxlt : x.val < q := x.val_lt
      have := Nat.le_of_dvd hxpos hqx
      omega
    have hfac : (geom u P).factorization q = k := by
      have hge := (hq.pow_dvd_iff_le_factorization (geom_pos hP.pos).ne').mp hd1
      have hlt : ¬ k + 1 ≤ (geom u P).factorization q := fun hh =>
        hd2 ((hq.pow_dvd_iff_le_factorization (geom_pos hP.pos).ne').mpr hh)
      omega
    refine ⟨hucop.pow_right _, hd1, hd2, hfac, ?_⟩
    intro h hh1 hhP hmod1
    have hxmod : Nat.mod (x.val ^ h) q = 1 := by
      have hm := (humod.pow h).symm
      change Nat.mod (x.val ^ h) q = Nat.mod (u ^ h) q at hm
      rwa [hmod1] at hm
    have hxh : x ^ h = 1 := by
      have hm : Nat.mod (x.val ^ h) q = Nat.mod 1 q := by
        rw [hxmod, nat_mod_of_lt hq.one_lt]
      have hcast := (ZMod.natCast_eq_natCast_iff' (x.val ^ h) 1 q).mpr hm
      simpa [x] using hcast
    exact pow_ne_one_of_lt_orderOf (by omega) (hx ▸ hhP) hxh
  by_cases hbad : q ^ (k + 1) ∣ geom u0 P
  · let u := u0 + 1 * q ^ k
    have htay := geom_taylor_mod u0 1 k P q hk
    have humod : u ≡ x.val [MOD q] := by
      have hq0 : 1 * q ^ k ≡ 0 [MOD q] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
      simpa [u] using hu0mod.add hq0
    have hd1 : q ^ k ∣ geom u P := by
      have ht1 := htay.of_dvd (pow_dvd_pow q (Nat.le_succ k))
      apply (ht1.dvd_iff (dvd_refl _)).mpr
      exact dvd_add hu0dvd (by rw [one_mul]; exact dvd_mul_right _ _)
    have hd2 : ¬ q ^ (k + 1) ∣ geom u P := by
      intro hdiv
      have hsum := (htay.dvd_iff (dvd_refl _)).mp hdiv
      have h2 := (Nat.dvd_add_right hbad).mp hsum
      rw [one_mul, pow_succ] at h2
      exact hder0 (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos k) h2)
    exact ⟨u, finish u humod hd1 hd2⟩
  · exact ⟨u0, finish u0 hu0mod hu0dvd hbad⟩

lemma geom_roots_mod_prime_card_le {d q : ℕ} (hq : q.Prime) (hd : 1 ≤ d) :
    ((range q).filter fun r => q ∣ geom r d).card ≤ d - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let f : Polynomial (ZMod q) := ∑ i ∈ range d, Polynomial.X ^ i
  have hdeg : f.natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [Polynomial.natDegree_X_pow]
    have := mem_range.mp hi
    omega
  have hfne : f ≠ 0 := by
    intro h0
    have hev0 : f.eval 0 = 0 := by rw [h0]; simp
    have hev1 : f.eval 0 = 1 := by
      have hev : f.eval 0 = ∑ i ∈ range d, (0 : ZMod q) ^ i := by simp [f]
      rw [hev]
      have h0mem : 0 ∈ range d := mem_range.mpr hd
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        exact zero_pow hi0
      · intro h; exact absurd h0mem h
    exact one_ne_zero (hev1.symm.trans hev0)
  let S := (range q).filter fun r => q ∣ geom r d
  have hinj : Set.InjOn (fun r : ℕ => (r : ZMod q)) (S : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < q := mem_range.mp (mem_filter.mp ha).1
    have hb' : b < q := mem_range.mp (mem_filter.mp hb).1
    have hmod : Nat.mod a q = Nat.mod b q := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
    rwa [nat_mod_of_lt ha', nat_mod_of_lt hb'] at hmod
  have hsub : S.image (fun r : ℕ => (r : ZMod q)) ⊆ f.roots.toFinset := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    have hdiv : q ∣ geom r d := (mem_filter.mp hr).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne, Polynomial.IsRoot.def]
    have heval : f.eval (r : ZMod q) = (geom r d : ZMod q) := by
      simp [f, geom]
    rw [heval]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  calc S.card = (S.image (fun r : ℕ => (r : ZMod q))).card := (card_image_of_injOn hinj).symm
    _ ≤ f.roots.toFinset.card := card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ d - 1 := hdeg

private lemma geom_lift_unique_step {d q m a b : ℕ} (hq : q.Prime) (hd0 : 0 < d) (hdq : d < q)
    (hm : 1 ≤ m) (hab : a ≤ b) (hmod : a ≡ b [MOD q ^ m])
    (ha : q ^ (m + 1) ∣ geom a d) (hb : q ^ (m + 1) ∣ geom b d) :
    a ≡ b [MOD q ^ (m + 1)] := by
  obtain ⟨t, ht⟩ : q ^ m ∣ b - a := by
    have h0 : Nat.mod (b - a) (q ^ m) = 0 := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
    exact Nat.dvd_of_mod_eq_zero h0
  have hbeq : b = a + t * q ^ m := by rw [mul_comm, ← ht]; omega
  have haq : q ∣ geom a d := (dvd_pow_self q (by omega : m + 1 ≠ 0)).trans ha
  have hder := geom_deriv_coprime hq hd0 hdq haq
  have htay := geom_taylor_mod a t m d q hm
  rw [← hbeq] at htay
  have hsum : q ^ (m + 1) ∣ geom a d + t * q ^ m * geomDeriv a d :=
    (htay.dvd_iff (dvd_refl _)).mp hb
  have hterm : q ^ (m + 1) ∣ t * q ^ m * geomDeriv a d := (Nat.dvd_add_right ha).mp hsum
  have hmul : q ^ m * q ∣ q ^ m * (t * geomDeriv a d) := by
    rw [← pow_succ]
    convert hterm using 1
    ring
  have hqt : q ∣ t * geomDeriv a d := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos m) hmul
  have hqt' : q ∣ t := (hq.dvd_mul.mp hqt).resolve_right hder
  obtain ⟨s, rfl⟩ := hqt'
  have hdiv : q ^ (m + 1) ∣ q * s * q ^ m := ⟨s, by rw [pow_succ]; ring⟩
  rw [hbeq]
  simpa using (Nat.ModEq.refl a).add (Nat.modEq_zero_iff_dvd.mpr hdiv).symm

lemma geom_roots_mod_cube_card_le {d q : ℕ} (hq : q.Prime) (hd0 : 0 < d) (hdq : d < q) :
    ((range (q ^ 3)).filter fun r => q ^ 3 ∣ geom r d).card ≤ d - 1 := by
  let S3 := (range (q ^ 3)).filter fun r => q ^ 3 ∣ geom r d
  let S1 := (range q).filter fun r => q ∣ geom r d
  have hmap : ∀ r ∈ S3, Nat.mod r q ∈ S1 := by
    intro r hr
    obtain ⟨_, hdiv⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hq.pos), ?_⟩
    have hq1 : q ∣ geom r d := (dvd_pow_self q (by decide : 3 ≠ 0)).trans hdiv
    have hmod : geom (Nat.mod r q) d ≡ geom r d [MOD q] :=
      Nat.ModEq.sum fun i _ => (Nat.mod_modEq r q).pow i
    exact (hmod.dvd_iff (dvd_refl q)).mpr hq1
  have hinj : Set.InjOn (fun r => Nat.mod r q) (S3 : Set ℕ) := by
    intro a ha b hb hab
    have ha3 : a < q ^ 3 := mem_range.mp (mem_filter.mp ha).1
    have hb3 : b < q ^ 3 := mem_range.mp (mem_filter.mp hb).1
    have had : q ^ 3 ∣ geom a d := (mem_filter.mp ha).2
    have hbd : q ^ 3 ∣ geom b d := (mem_filter.mp hb).2
    have hstep_sym (x y : ℕ) (hxy : x ≤ y) (hmod1 : x ≡ y [MOD q])
        (hxd : q ^ 3 ∣ geom x d) (hyd : q ^ 3 ∣ geom y d) : x ≡ y [MOD q ^ 3] := by
      have hmod2 : x ≡ y [MOD q ^ 2] :=
        geom_lift_unique_step hq hd0 hdq (by decide : 1 ≤ 1) hxy (by simpa using hmod1)
          ((pow_dvd_pow q (by decide : 2 ≤ 3)).trans hxd)
          ((pow_dvd_pow q (by decide : 2 ≤ 3)).trans hyd)
      exact geom_lift_unique_step hq hd0 hdq (by decide : 1 ≤ 2) hxy hmod2 hxd hyd
    have hmod3 : a ≡ b [MOD q ^ 3] := by
      rcases le_total a b with hle | hle
      · exact hstep_sym a b hle hab had hbd
      · exact (hstep_sym b a hle hab.symm hbd had).symm
    change Nat.mod a (q ^ 3) = Nat.mod b (q ^ 3) at hmod3
    rwa [nat_mod_of_lt ha3, nat_mod_of_lt hb3] at hmod3
  exact (card_le_card_of_injOn (fun r => Nat.mod r q) hmap hinj).trans
    (geom_roots_mod_prime_card_le hq hd0)

end RepairShortBudget.Geom

namespace RepairShortBudget.Analytic

open Finset RepairShortBudget.Geom

def GrhBound (C : ℝ) : Prop :=
  ∀ q a X : ℕ, 0 < q → a.Coprime q → 2 ≤ X →
    |(∑ k ∈ FirstRepairPrimeSupply.progression X q a, ArithmeticFunction.vonMangoldt k) -
      (X : ℝ) / (q.totient : ℝ)| ≤ C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

private lemma log_sq_le_eighth_root {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 256 * Real.sqrt (Real.sqrt (Real.sqrt x)) := by
  set a : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x)))
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h1 : Real.sqrt (Real.sqrt (Real.sqrt x)) = a ^ 2 :=
    (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have h2 : Real.sqrt (Real.sqrt x) = a ^ 4 := by
    have := Real.sq_sqrt (Real.sqrt_nonneg (Real.sqrt x))
    rw [h1] at this
    linarith [show (a ^ 2) ^ 2 = a ^ 4 by ring]
  have h3 : Real.sqrt x = a ^ 8 := by
    have := Real.sq_sqrt (Real.sqrt_nonneg x)
    rw [h2] at this
    linarith [show (a ^ 4) ^ 2 = a ^ 8 by ring]
  have h4 : x = a ^ 16 := by
    have := Real.sq_sqrt (by linarith : 0 ≤ x)
    rw [h3] at this
    linarith [show (a ^ 8) ^ 2 = a ^ 16 by ring]
  have hlog : Real.log x ≤ 16 * a := by
    rw [h4, Real.log_pow]
    push_cast
    have := Real.log_le_self ha0
    linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq := pow_le_pow_left₀ hlog0 hlog 2
  rw [h1]
  linarith [show (16 * a) ^ 2 = 256 * a ^ 2 by ring]

private lemma fourth_pow_le_of_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) :
    a ≤ b := by
  by_contra! hlt
  have := pow_lt_pow_left₀ hlt hb (by decide : 4 ≠ 0)
  linarith

private lemma grh_err_le_quarter {C : ℝ} {K : ℕ} (hC : 0 < C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {q U : ℕ} (hq : 0 < q) {R : ℕ} (hRK : K ≤ R) (hqR : q ≤ R) (hUR : R ^ 6 ≤ U) :
    C * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 ≤
      (U : ℝ) / (4 * (q.totient : ℝ)) := by
  have hR10k : (10000 : ℝ) ≤ R := by exact_mod_cast (hK.trans hRK)
  have hRpos : (0 : ℝ) < R := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR' : (q : ℝ) ≤ R := by exact_mod_cast hqR
  have hUR' : (R : ℝ) ^ 6 ≤ U := by exact_mod_cast hUR
  have hUpos : (0 : ℝ) < U := by
    have : (0 : ℝ) < (R : ℝ) ^ 6 := by positivity
    linarith
  have hRU : (R : ℝ) ≤ U := by
    have h1 : (R : ℝ) ^ 1 ≤ (R : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith [pow_one (R : ℝ)]
  have harg_le : 2 * (q : ℝ) * (U : ℝ) ≤ 2 * (U : ℝ) ^ 2 := by nlinarith
  have harg1 : 1 ≤ 2 * (q : ℝ) * (U : ℝ) := by nlinarith
  have hlog_le : Real.log (2 * (q : ℝ) * (U : ℝ)) ≤ Real.log (2 * (U : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) harg_le
  have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) := Real.log_nonneg harg1
  have hlogsq : (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 ≤
      256 * Real.sqrt (Real.sqrt (Real.sqrt (2 * (U : ℝ) ^ 2))) :=
    (pow_le_pow_left₀ hlog0 hlog_le 2).trans (log_sq_le_eighth_root (by nlinarith))
  have hrt_le : Real.sqrt (Real.sqrt (Real.sqrt (2 * (U : ℝ) ^ 2))) ≤
      2 * Real.sqrt (Real.sqrt (U : ℝ)) := by
    have h2 : 2 * (U : ℝ) ^ 2 ≤ (2 * (U : ℝ)) ^ 2 := by nlinarith
    have s1 : Real.sqrt (2 * (U : ℝ) ^ 2) ≤ 2 * (U : ℝ) := by
      calc Real.sqrt (2 * (U : ℝ) ^ 2) ≤ Real.sqrt ((2 * (U : ℝ)) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 2 * (U : ℝ) := Real.sqrt_sq (by positivity)
    have s2 : Real.sqrt (Real.sqrt (2 * (U : ℝ) ^ 2)) ≤ Real.sqrt (2 * (U : ℝ)) :=
      Real.sqrt_le_sqrt s1
    have s3 : Real.sqrt (Real.sqrt (Real.sqrt (2 * (U : ℝ) ^ 2))) ≤
        Real.sqrt (Real.sqrt (2 * (U : ℝ))) := Real.sqrt_le_sqrt s2
    have h2le : Real.sqrt (2 * (U : ℝ)) ≤ 4 * Real.sqrt (U : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (U : ℝ)]
    calc Real.sqrt (Real.sqrt (Real.sqrt (2 * (U : ℝ) ^ 2)))
        ≤ Real.sqrt (Real.sqrt (2 * (U : ℝ))) := s3
      _ ≤ Real.sqrt (4 * Real.sqrt (U : ℝ)) := Real.sqrt_le_sqrt h2le
      _ = 2 * Real.sqrt (Real.sqrt (U : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hstep : C * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 ≤
      512 * C * Real.sqrt (U : ℝ) * Real.sqrt (Real.sqrt (U : ℝ)) := by
    have h1 : (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 ≤ 512 * Real.sqrt (Real.sqrt (U : ℝ)) := by
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C * Real.sqrt (U : ℝ) by positivity)
    linarith
  have hmain : 512 * C * Real.sqrt (U : ℝ) * Real.sqrt (Real.sqrt (U : ℝ)) ≤
      (U : ℝ) / (4 * (R : ℝ)) := by
    apply fourth_pow_le_of_le (by positivity)
    have hsq1 : (Real.sqrt (U : ℝ)) ^ 4 = (U : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hUpos.le]
    have hsq2 : (Real.sqrt (Real.sqrt (U : ℝ))) ^ 4 = (U : ℝ) := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hUpos.le]
    have hlhs : (512 * C * Real.sqrt (U : ℝ) * Real.sqrt (Real.sqrt (U : ℝ))) ^ 4 =
        (512 * C) ^ 4 * (U : ℝ) ^ 3 := by
      calc _ = (512 * C) ^ 4 * (Real.sqrt (U : ℝ)) ^ 4 * (Real.sqrt (Real.sqrt (U : ℝ))) ^ 4 := by
            ring
        _ = (512 * C) ^ 4 * (U : ℝ) ^ 2 * (U : ℝ) := by rw [hsq1, hsq2]
        _ = _ := by ring
    rw [hlhs, div_pow, le_div_iff₀ (by positivity)]
    have hCbound : (512 * C) ^ 4 * (4 : ℝ) ^ 4 ≤ (R : ℝ) ^ 2 := by
      have hK' : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ R := hKC.trans (by exact_mod_cast hRK)
      have h1 : (2048 * C) ^ 2 ≤ (R : ℝ) := by
        have : (2048 * C) ^ 2 ≤ (10 ^ 10 : ℝ) * (C + 1) ^ 2 := by nlinarith
        linarith
      have h2 : ((2048 * C) ^ 2) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have hid : (512 * C) ^ 4 * (4 : ℝ) ^ 4 = ((2048 * C) ^ 2) ^ 2 := by ring
      linarith
    have hR6 : (R : ℝ) ^ 2 * (R : ℝ) ^ 4 ≤ U := by
      have : (R : ℝ) ^ 2 * (R : ℝ) ^ 4 = (R : ℝ) ^ 6 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hCbound (show (0 : ℝ) ≤ (R : ℝ) ^ 4 by positivity)
    have hU3 : 0 ≤ (U : ℝ) ^ 3 := by positivity
    have hmul2 := mul_le_mul_of_nonneg_left (hmul.trans hR6) hU3
    nlinarith
  have hphi : (q.totient : ℝ) ≤ R := (by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ q).trans hqR'
  have hphipos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hdiv : (U : ℝ) / (4 * (R : ℝ)) ≤ (U : ℝ) / (4 * (q.totient : ℝ)) :=
    div_le_div_of_nonneg_left hUpos.le (by positivity) (by linarith)
  exact hstep.trans (hmain.trans hdiv)

theorem dyadic_psi_upper {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {q a U R : ℕ} (hq : 0 < q) (ha : a.Coprime q) (hRK : K ≤ R) (hqR : q ≤ R) (hUR : R ^ 6 ≤ U) :
    (∑ k ∈ (Ioc U (2 * U)).filter (fun k => Nat.mod k q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt k) ≤ 2 * (U : ℝ) / (q.totient : ℝ) := by
  have hU2 : 2 ≤ U := by
    have : 10000 ^ 6 ≤ U := (Nat.pow_le_pow_left (hK.trans hRK) 6).trans hUR
    omega
  have h2U : 2 ≤ 2 * U := by omega
  have hsub : (Ioc U (2 * U)).filter (fun k => Nat.mod k q = Nat.mod a q) =
      FirstRepairPrimeSupply.progression (2 * U) q a \
        FirstRepairPrimeSupply.progression U q a := by
    ext k
    simp only [FirstRepairPrimeSupply.progression, mem_filter, mem_Ioc, mem_sdiff, mem_range]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hmod⟩
      exact ⟨⟨by omega, hmod⟩, fun h => by omega⟩
    · rintro ⟨⟨hk2, hmod⟩, hnot⟩
      refine ⟨⟨?_, by omega⟩, hmod⟩
      by_contra hle
      exact hnot ⟨by omega, hmod⟩
  have hinc : FirstRepairPrimeSupply.progression U q a ⊆
      FirstRepairPrimeSupply.progression (2 * U) q a := by
    intro k hk
    simp only [FirstRepairPrimeSupply.progression, mem_filter, mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  rw [hsub, Finset.sum_sdiff_eq_sub hinc]
  have h1 := (abs_le.mp (hG q a (2 * U) hq ha h2U)).2
  have h2 := (abs_le.mp (hG q a U hq ha hU2)).1
  have he1 := grh_err_le_quarter hC hK hKC hq hRK hqR (hUR.trans (by omega : U ≤ 2 * U))
  have he2 := grh_err_le_quarter hC hK hKC hq hRK hqR hUR
  push_cast at h1 he1
  have hphipos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hUpos : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  have h0 : 0 ≤ (U : ℝ) / (q.totient : ℝ) := by positivity
  have he1' : 2 * (U : ℝ) / (4 * (q.totient : ℝ)) = (1 / 2 : ℝ) * ((U : ℝ) / (q.totient : ℝ)) := by ring
  have he2' : (U : ℝ) / (4 * (q.totient : ℝ)) = (1 / 4 : ℝ) * ((U : ℝ) / (q.totient : ℝ)) := by ring
  have h2u : 2 * (U : ℝ) / (q.totient : ℝ) = 2 * ((U : ℝ) / (q.totient : ℝ)) := by ring
  linarith

theorem dyadic_prime_recip_sum {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {k : ℕ} (hk : K ^ 6 ≤ 2 ^ k) :
    (∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      6 / (k : ℝ) := by
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk
    have : 10000 ^ 6 ≤ 1 := (Nat.pow_le_pow_left hK 6).trans hk
    omega
  have hpsi := dyadic_psi_upper hC hG hK hKC (q := 1) (a := 1) (U := 2 ^ k) (R := K)
    (by decide) (by decide) le_rfl (by omega) hk
  have h2pow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
  rw [h2pow, Nat.totient_one] at hpsi
  simp only [Nat.cast_one, div_one] at hpsi
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hlog_lb : (k : ℝ) / 2 ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow]
    nlinarith
  have hlog_pos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by linarith
  have hterm : ∀ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) - 1) ≤
        (2 / (((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ))) *
          ArithmeticFunction.vonMangoldt p := by
    intro p hp
    obtain ⟨hIoc, hprime⟩ := mem_filter.mp hp
    obtain ⟨hgt, _⟩ := mem_Ioc.mp hIoc
    rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
    have hp_ge : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) - 1 := by
      have hcast : (((2 ^ k : ℕ) : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast (show 2 ^ k + 1 ≤ p by omega)
      linarith
    have hlogp : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hgt.le)
    have h2kpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / ((2 ^ k : ℕ) : ℝ) :=
      one_div_le_one_div_of_le h2kpos hp_ge
    have h2 : (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤
        (1 / (((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ))) * Real.log (p : ℝ) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ h2kpos (by positivity)]
      nlinarith
    have h3 : (1 / (((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ))) * Real.log (p : ℝ) ≤
        (2 / (((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ))) * Real.log (p : ℝ) := by
      have hlogp0 : 0 ≤ Real.log (p : ℝ) := le_trans hlog_pos.le hlogp
      have hfac : 1 / (((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ)) ≤
          2 / (((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right hfac hlogp0
    exact h1.trans (h2.trans h3)
  have hsub : (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime ⊆
      (Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun n => Nat.mod n 1 = Nat.mod 1 1) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (Nat.mod_one p).trans (Nat.mod_one 1).symm⟩
  have hsum1 := sum_le_sum hterm
  rw [← mul_sum] at hsum1
  have hsum2 : (∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt p) ≤ 2 * ((2 ^ k : ℕ) : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans hpsi
  have hsum3 := hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
  have h2kpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hsimp : (2 / (((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ))) * (2 * ((2 ^ k : ℕ) : ℝ)) =
      4 / Real.log ((2 ^ k : ℕ) : ℝ) := by
    field_simp
    ring
  rw [hsimp] at hsum3
  have hlog2_tight : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have hexp : Real.exp (2 / 3 : ℝ) ≤ 2 := by
      have hq := Real.exp_bound (x := (2 / 3 : ℝ)) (n := 4) (by norm_num) (by decide)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hq
      linarith [(abs_le.mp hq).2]
    have hlog_le := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlog_le
  have hlog_lb2 : (2 : ℝ) * (k : ℝ) / 3 ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow]
    nlinarith
  have h6 : 4 / Real.log ((2 ^ k : ℕ) : ℝ) ≤ 6 / (k : ℝ) := by
    rw [div_le_div_iff₀ hlog_pos hkreal]
    linarith
  exact hsum3.trans h6

private lemma prime_recip_sum_pow2_split (m M : ℕ) (hmM : m ≤ M) :
    (∑ p ∈ (Ioc (2 ^ m) (2 ^ M)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) =
      ∑ k ∈ Ico m M,
        ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) := by
  induction M, hmM using Nat.le_induction with
  | base =>
    rw [Ioc_self, filter_empty, sum_empty, Ico_self, sum_empty]
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ← ih]
    have hdisj : Disjoint ((Ioc (2 ^ m) (2 ^ n)).filter Nat.Prime)
        ((Ioc (2 ^ n) (2 ^ (n + 1))).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_Ioc.mp (mem_filter.mp hp1).1).2
      have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
      omega
    have hunion : (Ioc (2 ^ m) (2 ^ (n + 1))).filter Nat.Prime =
        (Ioc (2 ^ m) (2 ^ n)).filter Nat.Prime ∪ (Ioc (2 ^ n) (2 ^ (n + 1))).filter Nat.Prime := by
      ext p
      simp only [mem_filter, mem_Ioc, mem_union]
      have hmn : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      have hn1 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ 2 ^ n
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hn1⟩, hp⟩
        · exact ⟨⟨hmn.trans_lt h1, h2⟩, hp⟩
    rw [hunion, sum_union hdisj]

theorem prime_recip_sum_window {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {m t : ℕ} (hm : K ^ 6 ≤ 2 ^ m) :
    (∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + t))).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      6 * (t : ℝ) / (m : ℝ) := by
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm
    have : 10000 ^ 6 ≤ 1 := (Nat.pow_le_pow_left hK 6).trans hm
    omega
  rw [prime_recip_sum_pow2_split m (m + t) (Nat.le_add_right m t)]
  calc ∑ k ∈ Ico m (m + t),
          ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)
      ≤ ∑ k ∈ Ico m (m + t), 6 / (k : ℝ) := by
        refine sum_le_sum fun k hk => ?_
        have hmk : m ≤ k := (mem_Ico.mp hk).1
        exact dyadic_prime_recip_sum hC hG hK hKC
          (hm.trans (Nat.pow_le_pow_right (by decide) hmk))
    _ ≤ ∑ _k ∈ Ico m (m + t), 6 / (m : ℝ) := by
        refine sum_le_sum fun k hk => ?_
        exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hmpos)
          (by exact_mod_cast (mem_Ico.mp hk).1)
    _ = 6 * (t : ℝ) / (m : ℝ) := by
        rw [sum_const, Nat.card_Ico, show m + t - m = t by omega, nsmul_eq_mul]
        ring

private lemma harmonic_Ico_le_log {m M : ℕ} (hm : 0 < m) (hmM : m ≤ M) :
    (∑ k ∈ Ico m M, (1 : ℝ) / (k : ℝ)) ≤ Real.log ((M : ℝ) / (m : ℝ)) + 1 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have htelescope : ∀ N : ℕ, m ≤ N →
      (∑ k ∈ Ico m N, (1 : ℝ) / (k : ℝ)) ≤
        Real.log ((N : ℝ) / (m : ℝ)) + (1 / (m : ℝ) - 1 / (N : ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      rw [Ico_self, sum_empty, div_self hmpos.ne', Real.log_one, sub_self, add_zero]
    | succ r hr ihr =>
      rw [sum_Ico_succ_top hr]
      have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le hm hr)
      have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((r : ℝ) + 1) / (r : ℝ) by positivity)
      have hid : 1 - (((r : ℝ) + 1) / (r : ℝ))⁻¹ = 1 / ((r : ℝ) + 1) := by field_simp; ring
      have hlogr : Real.log (((r : ℝ) + 1) / (m : ℝ)) =
          Real.log ((r : ℝ) / (m : ℝ)) + Real.log (((r : ℝ) + 1) / (r : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp
      push_cast
      linarith
  have hfin := htelescope M hmM
  have hMpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

theorem prime_recip_sum_log {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {m M : ℕ} (hm : K ^ 6 ≤ 2 ^ m) (hmM : m ≤ M) :
    (∑ p ∈ (Ioc (2 ^ m) (2 ^ M)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      6 * (Real.log ((M : ℝ) / (m : ℝ)) + 1) := by
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm
    have : 10000 ^ 6 ≤ 1 := (Nat.pow_le_pow_left hK 6).trans hm
    omega
  rw [prime_recip_sum_pow2_split m M hmM]
  have h1 : (∑ k ∈ Ico m M,
      ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      ∑ k ∈ Ico m M, 6 * ((1 : ℝ) / (k : ℝ)) := by
    refine sum_le_sum fun k hk => ?_
    have hmk : m ≤ k := (mem_Ico.mp hk).1
    have h := dyadic_prime_recip_sum hC hG hK hKC
      (hm.trans (Nat.pow_le_pow_right (by decide) hmk))
    linarith [show 6 * ((1 : ℝ) / (k : ℝ)) = 6 / (k : ℝ) by ring]
  rw [← mul_sum] at h1
  have h2 := harmonic_Ico_le_log hmpos hmM
  have hm1 : (1 : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hmpos)).mpr (by exact_mod_cast hmpos)
  nlinarith

theorem dyadic_ap_prime_recip_sum {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {q a R : ℕ} (hq : q.Prime) (ha : a.Coprime q) (hRK : K ≤ R) (hqR : q ≤ R) :
    (∑ p ∈ (Ioc (R ^ 6) (R ^ 10)).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q),
      (1 : ℝ) / (p : ℝ)) ≤ 16 / (q.totient : ℝ) := by
  have hR10k : 10000 ≤ R := hK.trans hRK
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  let T := Nat.log 2 (R ^ 4) + 1
  have hcover : R ^ 10 ≤ 2 ^ T * R ^ 6 := by
    have hlt : R ^ 4 < 2 ^ T := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (R ^ 4)
    have hmul := Nat.mul_le_mul_right (R ^ 6) hlt.le
    calc R ^ 10 = R ^ 4 * R ^ 6 := by ring
      _ ≤ 2 ^ T * R ^ 6 := hmul
  have hsub : (Ioc (R ^ 6) (R ^ 10)).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q) ⊆
      (range T).biUnion fun k =>
        (Ioc (2 ^ k * R ^ 6) (2 ^ (k + 1) * R ^ 6)).filter
          (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q) := by
    intro p hp
    obtain ⟨hIoc, hpr, hmod⟩ := mem_filter.mp hp
    obtain ⟨hgt, hle⟩ := mem_Ioc.mp hIoc
    have hex : ∃ k < T, 2 ^ k * R ^ 6 < p ∧ p ≤ 2 ^ (k + 1) * R ^ 6 := by
      have hbase : ∀ n : ℕ, R ^ 6 < p → p ≤ 2 ^ n * R ^ 6 →
          ∃ k < n, 2 ^ k * R ^ 6 < p ∧ p ≤ 2 ^ (k + 1) * R ^ 6 := by
        intro n
        induction n with
        | zero => intro h1 h2; simp at h2; omega
        | succ m ih =>
          intro h1 h2
          by_cases hmid : p ≤ 2 ^ m * R ^ 6
          · obtain ⟨k, hkm, hk1, hk2⟩ := ih h1 hmid
            exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
          · exact ⟨m, Nat.lt_succ_self m, by omega, h2⟩
      exact hbase T hgt (hle.trans hcover)
    obtain ⟨k, hkT, hk1, hk2⟩ := hex
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hkT, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk1, hk2⟩, hpr, hmod⟩⟩
  have hlogR : 1 ≤ Real.log (R : ℝ) := by
    have h4 : (4 : ℝ) ≤ R := by linarith [show (10000 : ℝ) ≤ R by exact_mod_cast hR10k]
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) h4)
  have hshell : ∀ k ∈ range T,
      (∑ p ∈ (Ioc (2 ^ k * R ^ 6) (2 ^ (k + 1) * R ^ 6)).filter
        (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q), (1 : ℝ) / (p : ℝ)) ≤
        2 / (6 * Real.log (R : ℝ) * (q.totient : ℝ)) := by
    intro k _
    let U := 2 ^ k * R ^ 6
    have hUge : R ^ 6 ≤ U := Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) k)
    have h2U : 2 ^ (k + 1) * R ^ 6 = 2 * U := by dsimp [U]; rw [pow_succ]; ring
    rw [h2U]
    have hpsi := dyadic_psi_upper hC hG hK hKC hq.pos ha hRK hqR hUge
    have hlogU : 6 * Real.log (R : ℝ) ≤ Real.log (U : ℝ) := by
      have hcast : ((R : ℝ) ^ 6) ≤ (U : ℝ) := by exact_mod_cast hUge
      have := Real.log_le_log (by positivity) hcast
      rwa [Real.log_pow] at this
    have hUpos : (0 : ℝ) < U := by exact_mod_cast (lt_of_lt_of_le (pow_pos (by omega : 0 < R) 6) hUge)
    have hterm : ∀ p ∈ (Ioc U (2 * U)).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q),
        (1 : ℝ) / (p : ℝ) ≤
          (1 / ((U : ℝ) * (6 * Real.log (R : ℝ)))) * ArithmeticFunction.vonMangoldt p := by
      intro p hp
      obtain ⟨hIoc, hpr, _⟩ := mem_filter.mp hp
      obtain ⟨hgt, _⟩ := mem_Ioc.mp hIoc
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / (U : ℝ) :=
        one_div_le_one_div_of_le hUpos (by exact_mod_cast hgt.le)
      have hlogp : 6 * Real.log (R : ℝ) ≤ Real.log (p : ℝ) :=
        hlogU.trans (Real.log_le_log hUpos (by exact_mod_cast hgt.le))
      have h2 : (1 : ℝ) / (U : ℝ) ≤
          (1 / ((U : ℝ) * (6 * Real.log (R : ℝ)))) * Real.log (p : ℝ) := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ hUpos (by positivity)]
        nlinarith
      exact h1.trans h2
    have hsub' : (Ioc U (2 * U)).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q) ⊆
        (Ioc U (2 * U)).filter (fun n => Nat.mod n q = Nat.mod a q) := by
      intro p hp
      obtain ⟨h1, _, h3⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨h1, h3⟩
    have hs1 := sum_le_sum hterm
    rw [← mul_sum] at hs1
    have hs2 : (∑ p ∈ (Ioc U (2 * U)).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt p) ≤ 2 * (U : ℝ) / (q.totient : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg hsub'
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans hpsi
    have hs3 := hs1.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
    have hphipos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq.pos
    have hsimp : (1 / ((U : ℝ) * (6 * Real.log (R : ℝ)))) * (2 * (U : ℝ) / (q.totient : ℝ)) =
        2 / (6 * Real.log (R : ℝ) * (q.totient : ℝ)) := by
      field_simp
    rwa [hsimp] at hs3
  have hsum1 := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    hsub (fun _ _ _ => by positivity)
  have hsum2 : (∑ p ∈ (range T).biUnion (fun k =>
      (Ioc (2 ^ k * R ^ 6) (2 ^ (k + 1) * R ^ 6)).filter
        (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q)), (1 : ℝ) / (p : ℝ)) ≤
      ∑ k ∈ range T, ∑ p ∈ (Ioc (2 ^ k * R ^ 6) (2 ^ (k + 1) * R ^ 6)).filter
        (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q), (1 : ℝ) / (p : ℝ) := by
    let g := fun k => (Ioc (2 ^ k * R ^ 6) (2 ^ (k + 1) * R ^ 6)).filter
      (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q)
    change ∑ p ∈ (range T).biUnion g, (1 : ℝ) / (p : ℝ) ≤
      ∑ k ∈ range T, ∑ p ∈ g k, (1 : ℝ) / (p : ℝ)
    have haux : ∀ s : Finset ℕ, ∑ p ∈ s.biUnion g, (1 : ℝ) / (p : ℝ) ≤
        ∑ k ∈ s, ∑ p ∈ g k, (1 : ℝ) / (p : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [biUnion_insert, sum_insert hx]
        have hu := sum_union_inter (s₁ := g x) (s₂ := s.biUnion g) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        have hi : 0 ≤ ∑ p ∈ g x ∩ s.biUnion g, (1 : ℝ) / (p : ℝ) := sum_nonneg fun _ _ => by positivity
        linarith
    exact haux (range T)
  have hsum3 : (∑ k ∈ range T, ∑ p ∈ (Ioc (2 ^ k * R ^ 6) (2 ^ (k + 1) * R ^ 6)).filter
      (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q), (1 : ℝ) / (p : ℝ)) ≤
      (T : ℝ) * (2 / (6 * Real.log (R : ℝ) * (q.totient : ℝ))) := by
    calc _ ≤ ∑ _k ∈ range T, 2 / (6 * Real.log (R : ℝ) * (q.totient : ℝ)) := sum_le_sum hshell
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hT_bound : (T : ℝ) ≤ 10 * Real.log (R : ℝ) := by
    have h2log : 2 ^ Nat.log 2 (R ^ 4) ≤ R ^ 4 :=
      Nat.pow_log_le_self 2 (pow_ne_zero 4 (by omega : R ≠ 0))
    have hcast : ((2 : ℝ) ^ Nat.log 2 (R ^ 4)) ≤ (R : ℝ) ^ 4 := by exact_mod_cast h2log
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hnat : (Nat.log 2 (R ^ 4) : ℝ) ≤ 8 * Real.log (R : ℝ) := by
      push_cast at hlog
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (R ^ 4))]
    dsimp [T]
    push_cast
    linarith
  have hphipos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hfinal : (T : ℝ) * (2 / (6 * Real.log (R : ℝ) * (q.totient : ℝ))) ≤ 16 / (q.totient : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hT_bound
      (show 0 ≤ 2 / (6 * Real.log (R : ℝ) * (q.totient : ℝ)) by positivity)
    have hsimp : 10 * Real.log (R : ℝ) * (2 / (6 * Real.log (R : ℝ) * (q.totient : ℝ))) =
        (10 / 3 : ℝ) / (q.totient : ℝ) := by
      field_simp
      ring
    rw [hsimp] at hmul
    have : (10 / 3 : ℝ) / (q.totient : ℝ) ≤ 16 / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hphipos.le
    exact hmul.trans this
  exact hsum1.trans (hsum2.trans (hsum3.trans hfinal))

theorem ap_prime_lower_high {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a : ℕ} (hD : 0 < D) (ha : a.Coprime D) :
    let R := K * D
    let X := R ^ 16
    (X : ℝ) / (3 * (D.totient : ℝ)) ≤
      (((Ioc (Nat.sqrt X) X).filter (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D)).card : ℝ) *
        Real.log (X : ℝ) := by
  dsimp only
  let R := K * D
  let X := R ^ 16
  have hRK : K ≤ R := Nat.le_mul_of_pos_right K hD
  have hDR : D ≤ R := Nat.le_mul_of_pos_left D (by omega : 0 < K)
  have hR10k : 10000 ≤ R := hK.trans hRK
  have hX2 : 2 ≤ X := by
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    omega
  have hXR6 : R ^ 6 ≤ X := Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide)
  have hpsi := (abs_le.mp (hG D a X hD ha hX2)).1
  have herr := grh_err_le_quarter hC hK hKC hD hRK hDR hXR6
  have hlower : (X : ℝ) / (D.totient : ℝ) - (X : ℝ) / (4 * (D.totient : ℝ)) ≤
      ∑ k ∈ FirstRepairPrimeSupply.progression X D a, ArithmeticFunction.vonMangoldt k := by
    linarith
  have hmass := FirstRepairPrimeSupply.progressionMassUpper X D a (by omega)
  have hsplit : ((FirstRepairPrimeSupply.progression X D a).filter Nat.Prime).card ≤
      ((Ioc (Nat.sqrt X) X).filter (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D)).card +
        (Nat.sqrt X + 1) := by
    have hsub : (FirstRepairPrimeSupply.progression X D a).filter Nat.Prime ⊆
        (Ioc (Nat.sqrt X) X).filter (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D) ∪
          range (Nat.sqrt X + 1) := by
      intro p hp
      obtain ⟨hprog, hpr⟩ := mem_filter.mp hp
      obtain ⟨hrng, hmod⟩ := mem_filter.mp hprog
      have hpX : p ≤ X := by have := mem_range.mp hrng; omega
      by_cases hgt : Nat.sqrt X < p
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, hpX⟩, hpr, hmod⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hsqrt_le : (Nat.sqrt X : ℝ) ≤ (R : ℝ) ^ 8 := by
    have hsq : X = (R ^ 8) ^ 2 := by dsimp [X]; ring
    rw [hsq, Nat.sqrt_eq']
    exact_mod_cast le_rfl
  have hsqrtX : Real.sqrt (X : ℝ) = (R : ℝ) ^ 8 := by
    have hsq : (X : ℝ) = ((R : ℝ) ^ 8) ^ 2 := by dsimp [X]; push_cast; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hlogX : Real.log (X : ℝ) ≤ 16 * (R : ℝ) := by
    have hcast : (X : ℝ) = (R : ℝ) ^ 16 := by dsimp [X]; push_cast; rfl
    rw [hcast, Real.log_pow]
    push_cast
    linarith [Real.log_le_self (show (0 : ℝ) ≤ R by positivity)]
  have hRreal : (10000 : ℝ) ≤ R := by exact_mod_cast hR10k
  have hsmall : (3 * Real.sqrt (X : ℝ) + 1) * Real.log (X : ℝ) ≤ (X : ℝ) / (4 * (D.totient : ℝ)) := by
    rw [hsqrtX]
    have h1 : (3 * (R : ℝ) ^ 8 + 1) * Real.log (X : ℝ) ≤ (4 * (R : ℝ) ^ 8) * (16 * (R : ℝ)) := by
      have hR8 : (1 : ℝ) ≤ (R : ℝ) ^ 8 := one_le_pow₀ (by linarith)
      exact mul_le_mul (by linarith) hlogX hlogX0 (by positivity)
    have hphi : (D.totient : ℝ) ≤ R := by exact_mod_cast ((Nat.totient_le D).trans hDR)
    have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
    have h2 : (4 * (R : ℝ) ^ 8) * (16 * (R : ℝ)) ≤ (X : ℝ) / (4 * (R : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hcast : (X : ℝ) = (R : ℝ) ^ 16 := by dsimp [X]; push_cast; rfl
      rw [hcast]
      have hpow : (R : ℝ) ^ 10 ≤ (R : ℝ) ^ 15 := pow_le_pow_right₀ (by linarith) (by decide)
      have h16 : (R : ℝ) ^ 16 = (R : ℝ) * (R : ℝ) ^ 15 := by ring
      nlinarith [show (0 : ℝ) ≤ (R : ℝ) ^ 10 by positivity,
        show (0 : ℝ) ≤ (R : ℝ) ^ 15 by positivity]
    have h3 : (X : ℝ) / (4 * (R : ℝ)) ≤ (X : ℝ) / (4 * (D.totient : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact h1.trans (h2.trans h3)
  have hsplit' : (((FirstRepairPrimeSupply.progression X D a).filter Nat.Prime).card : ℝ) ≤
      (((Ioc (Nat.sqrt X) X).filter (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D)).card : ℝ) +
        (Real.sqrt (X : ℝ) + 1) := by
    have hc : (((FirstRepairPrimeSupply.progression X D a).filter Nat.Prime).card : ℝ) ≤
        (((Ioc (Nat.sqrt X) X).filter (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D)).card : ℝ) +
          ((Nat.sqrt X : ℝ) + 1) := by exact_mod_cast hsplit
    rw [hsqrtX]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsplit' hlogX0
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hquarter : (X : ℝ) / (3 * (D.totient : ℝ)) ≤
      (X : ℝ) / (D.totient : ℝ) - (X : ℝ) / (4 * (D.totient : ℝ)) -
        (X : ℝ) / (4 * (D.totient : ℝ)) := by
    have hid : (X : ℝ) / (D.totient : ℝ) - (X : ℝ) / (4 * (D.totient : ℝ)) -
        (X : ℝ) / (4 * (D.totient : ℝ)) = (X : ℝ) / (2 * (D.totient : ℝ)) := by ring
    rw [hid]
    exact div_le_div_of_nonneg_left hXpos.le (by positivity) (by linarith)
  linarith

theorem ap_prime_upper_submod {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a m b : ℕ} (hD : 0 < D) (ha : a.Coprime D) (hm : 0 < m)
    (hcop : m.Coprime D) (hb : b.Coprime m) (hmle : m ≤ (K * D) ^ 6) :
    let R := K * D
    let X := R ^ 16
    (((Ioc (Nat.sqrt X) X).filter
      (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ Nat.mod p m = Nat.mod b m)).card : ℝ) *
        Real.log (X : ℝ) ≤
      4 * (X : ℝ) / ((D.totient : ℝ) * (m.totient : ℝ)) := by
  dsimp only
  let R := K * D
  let X := R ^ 16
  obtain ⟨c, hcD, hcm⟩ := Nat.chineseRemainder hcop.symm a b
  have hc_cop : c.Coprime (D * m) :=
    Nat.coprime_mul_iff_right.mpr ⟨hcD.gcd_eq.trans ha, hcm.gcd_eq.trans hb⟩
  have hRK : K ≤ R := Nat.le_mul_of_pos_right K hD
  have hDR : D ≤ R := Nat.le_mul_of_pos_left D (by omega : 0 < K)
  have hR10k : 10000 ≤ R := hK.trans hRK
  have hX2 : 2 ≤ X := by
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    omega
  have hDm_le : D * m ≤ R ^ 7 := by
    calc D * m ≤ R * R ^ 6 := Nat.mul_le_mul hDR hmle
      _ = R ^ 7 := by ring
  have hDm_pos : 0 < D * m := Nat.mul_pos hD hm
  have hpsi := (abs_le.mp (hG (D * m) c X hDm_pos hc_cop hX2)).2
  have herr_le : C * Real.sqrt (X : ℝ) * (Real.log (2 * ((D * m : ℕ) : ℝ) * (X : ℝ))) ^ 2 ≤
      (X : ℝ) / ((D * m).totient : ℝ) := by
    have hsqrtX : Real.sqrt (X : ℝ) = (R : ℝ) ^ 8 := by
      have hsq : (X : ℝ) = ((R : ℝ) ^ 8) ^ 2 := by dsimp [X]; push_cast; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have harg : 2 * ((D * m : ℕ) : ℝ) * (X : ℝ) ≤ (2 * (R : ℝ)) ^ 24 := by
      have h1 : ((D * m : ℕ) : ℝ) ≤ (R : ℝ) ^ 7 := by exact_mod_cast hDm_le
      have h2 : (X : ℝ) = (R : ℝ) ^ 16 := by dsimp [X]; push_cast; rfl
      rw [h2]
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
      have h23 : (R : ℝ) ^ 23 ≤ (R : ℝ) ^ 24 := pow_le_pow_right₀ hR1 (by decide)
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ 24 := by norm_num
      calc 2 * ((D * m : ℕ) : ℝ) * (R : ℝ) ^ 16 ≤ 2 * (R : ℝ) ^ 7 * (R : ℝ) ^ 16 := by nlinarith
        _ = 2 * (R : ℝ) ^ 23 := by ring
        _ ≤ (2 : ℝ) ^ 24 * (R : ℝ) ^ 24 := mul_le_mul hpow2 h23 (by positivity) (by positivity)
        _ = (2 * (R : ℝ)) ^ 24 := by ring
    have hlog_le : Real.log (2 * ((D * m : ℕ) : ℝ) * (X : ℝ)) ≤ 24 * Real.log (2 * (R : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) harg
      rwa [Real.log_pow] at h1
    have hlog2R_sq : (Real.log (2 * (R : ℝ))) ^ 2 ≤ 16 * Real.sqrt (2 * (R : ℝ)) := by
      set s := Real.sqrt (Real.sqrt (2 * (R : ℝ)))
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : Real.sqrt (2 * (R : ℝ)) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hs4 : 2 * (R : ℝ) = s ^ 4 := by
        have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * R)
        rw [hs2] at this
        linarith [show (s ^ 2) ^ 2 = s ^ 4 by ring]
      have hlog : Real.log (2 * (R : ℝ)) ≤ 4 * s := by
        rw [hs4, Real.log_pow]
        push_cast
        linarith [Real.log_le_self hs0]
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by
        have : (10000 : ℝ) ≤ R := by exact_mod_cast hR10k
        linarith)) hlog 2
      rw [hs2]
      linarith [show (4 * s) ^ 2 = 16 * s ^ 2 by ring]
    have hlog0 : 0 ≤ Real.log (2 * ((D * m : ℕ) : ℝ) * (X : ℝ)) :=
      Real.log_nonneg (by
        have : (1 : ℝ) ≤ ((D * m : ℕ) : ℝ) := by exact_mod_cast hDm_pos
        have : (2 : ℝ) ≤ X := by exact_mod_cast hX2
        nlinarith)
    have hlogsq : (Real.log (2 * ((D * m : ℕ) : ℝ) * (X : ℝ))) ^ 2 ≤
        20000 * Real.sqrt (R : ℝ) := by
      have hsq := (pow_le_pow_left₀ hlog0 hlog_le 2)
      have hrt2 : Real.sqrt (2 * (R : ℝ)) ≤ 2 * Real.sqrt (R : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (R : ℝ)]
      have : (24 * Real.log (2 * (R : ℝ))) ^ 2 = 576 * (Real.log (2 * (R : ℝ))) ^ 2 := by ring
      nlinarith
    have hRbound : 20000 * C * Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
      have hK' : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ R := hKC.trans (by exact_mod_cast hRK)
      have h1 : (20000 * C) ^ 2 ≤ (R : ℝ) := by nlinarith
      have h2 : 20000 * C ≤ Real.sqrt (R : ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr h1
      calc 20000 * C * Real.sqrt (R : ℝ) ≤ Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
        _ = (R : ℝ) := Real.mul_self_sqrt (by positivity)
    have hmain : C * Real.sqrt (X : ℝ) * (Real.log (2 * ((D * m : ℕ) : ℝ) * (X : ℝ))) ^ 2 ≤
        (R : ℝ) ^ 9 := by
      rw [hsqrtX]
      calc _ ≤ C * (R : ℝ) ^ 8 * (20000 * Real.sqrt (R : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogsq (by positivity)
        _ = (20000 * C * Real.sqrt (R : ℝ)) * (R : ℝ) ^ 8 := by ring
        _ ≤ (R : ℝ) * (R : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hRbound (by positivity)
        _ = (R : ℝ) ^ 9 := by ring
    have hphi_le : ((D * m).totient : ℝ) ≤ (R : ℝ) ^ 7 := by
      exact_mod_cast ((Nat.totient_le (D * m)).trans hDm_le)
    have hphipos : (0 : ℝ) < (D * m).totient := by exact_mod_cast Nat.totient_pos.mpr hDm_pos
    have hR9 : (R : ℝ) ^ 9 ≤ (X : ℝ) / ((D * m).totient : ℝ) := by
      rw [le_div_iff₀ hphipos]
      have hXcast : (X : ℝ) = (R : ℝ) ^ 16 := by dsimp [X]; push_cast; rfl
      rw [hXcast]
      calc (R : ℝ) ^ 9 * ((D * m).totient : ℝ) ≤ (R : ℝ) ^ 9 * (R : ℝ) ^ 7 :=
            mul_le_mul_of_nonneg_left hphi_le (by positivity)
        _ = (R : ℝ) ^ 16 := by ring
    exact hmain.trans hR9
  have htot : ((D * m).totient : ℝ) = (D.totient : ℝ) * (m.totient : ℝ) := by
    exact_mod_cast Nat.totient_mul hcop.symm
  have hpsi_ub : (∑ k ∈ FirstRepairPrimeSupply.progression X (D * m) c,
      ArithmeticFunction.vonMangoldt k) ≤ 2 * (X : ℝ) / ((D.totient : ℝ) * (m.totient : ℝ)) := by
    rw [← htot]
    have hid : 2 * (X : ℝ) / ((D * m).totient : ℝ) =
        (X : ℝ) / ((D * m).totient : ℝ) + (X : ℝ) / ((D * m).totient : ℝ) := by ring
    linarith
  let S := (Ioc (Nat.sqrt X) X).filter
    (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ Nat.mod p m = Nat.mod b m)
  have hsub : S ⊆ FirstRepairPrimeSupply.progression X (D * m) c := by
    intro p hp
    obtain ⟨hIoc, _, hpD, hpm⟩ := mem_filter.mp hp
    obtain ⟨_, hpX⟩ := mem_Ioc.mp hIoc
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mp
      ⟨hpD.trans hcD.symm, hpm.trans hcm.symm⟩
  have hlb : (S.card : ℝ) * (Real.log (X : ℝ) / 2) ≤
      ∑ p ∈ S, ArithmeticFunction.vonMangoldt p := by
    calc (S.card : ℝ) * (Real.log (X : ℝ) / 2)
        = ∑ _p ∈ S, Real.log (X : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, ArithmeticFunction.vonMangoldt p := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hIoc, hpr, _, _⟩ := mem_filter.mp hp
          obtain ⟨hgt, _⟩ := mem_Ioc.mp hIoc
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
          have hsq : X ≤ p ^ 2 := by
            have h1 : Nat.sqrt X + 1 ≤ p := hgt
            have h2 := Nat.lt_succ_sqrt X
            nlinarith
          have hlog : Real.log (X : ℝ) ≤ 2 * Real.log (p : ℝ) := by
            have := Real.log_le_log (by positivity) (by exact_mod_cast hsq : (X : ℝ) ≤ (p : ℝ) ^ 2)
            rwa [Real.log_pow] at this
          linarith
  have hsum_le := (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans hpsi_ub
  change (S.card : ℝ) * Real.log (X : ℝ) ≤ 4 * (X : ℝ) / ((D.totient : ℝ) * (m.totient : ℝ))
  have h4 : 4 * (X : ℝ) / ((D.totient : ℝ) * (m.totient : ℝ)) =
      2 * (2 * (X : ℝ) / ((D.totient : ℝ) * (m.totient : ℝ))) := by ring
  linarith

theorem ap_poly_hits_upper {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a d q : ℕ} (hD : 0 < D) (ha : a.Coprime D) (hd : 1 ≤ d)
    (hq : q.Prime) (hqD : ¬ q ∣ D) (hqle : q ≤ (K * D) ^ 6) :
    let R := K * D
    let X := R ^ 16
    (((Ioc (Nat.sqrt X) X).filter
      (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ q ∣ geom p d)).card : ℝ) *
        Real.log (X : ℝ) ≤
      4 * ((d - 1 : ℕ) : ℝ) * (X : ℝ) / ((D.totient : ℝ) * ((q : ℝ) - 1)) := by
  dsimp only
  let R := K * D
  let X := R ^ 16
  let roots := (range q).filter fun r => q ∣ geom r d
  have hsub : (Ioc (Nat.sqrt X) X).filter
      (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ q ∣ geom p d) ⊆
      roots.biUnion fun r =>
        (Ioc (Nat.sqrt X) X).filter
          (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ Nat.mod p q = Nat.mod r q) := by
    intro p hp
    obtain ⟨hIoc, hpr, hpD, hdiv⟩ := mem_filter.mp hp
    let r := Nat.mod p q
    have hr_lt : r < q := Nat.mod_lt p hq.pos
    have hrmod : geom r d ≡ geom p d [MOD q] :=
      Nat.ModEq.sum fun i _ => (Nat.mod_modEq p q).pow i
    have hr_mem : r ∈ roots :=
      mem_filter.mpr ⟨mem_range.mpr hr_lt, (hrmod.dvd_iff (dvd_refl q)).mpr hdiv⟩
    refine mem_biUnion.mpr ⟨r, hr_mem, mem_filter.mpr ⟨hIoc, hpr, hpD, ?_⟩⟩
    exact (Nat.mod_eq_of_lt hr_lt).symm
  have hcard : (((Ioc (Nat.sqrt X) X).filter
      (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ q ∣ geom p d)).card : ℝ) ≤
      ∑ r ∈ roots, (((Ioc (Nat.sqrt X) X).filter
        (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ Nat.mod p q = Nat.mod r q)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := by
    apply Real.log_nonneg
    have h1 : 1 ≤ K * D := Nat.mul_pos (by omega) hD
    have : 1 ≤ X := one_le_pow₀ h1
    exact_mod_cast this
  have hmul := mul_le_mul_of_nonneg_right hcard hlogX0
  rw [sum_mul] at hmul
  have hqcop : q.Coprime D := hq.coprime_iff_not_dvd.mpr hqD
  have hqtot : (q.totient : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  have heach : ∀ r ∈ roots,
      (((Ioc (Nat.sqrt X) X).filter
        (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ Nat.mod p q = Nat.mod r q)).card : ℝ) *
        Real.log (X : ℝ) ≤
        4 * (X : ℝ) / ((D.totient : ℝ) * ((q : ℝ) - 1)) := by
    intro r hr
    obtain ⟨hrlt, hrdiv⟩ := mem_filter.mp hr
    have hrne0 : r ≠ 0 := by
      intro h0
      rw [h0] at hrdiv
      have hg0 : geom 0 d = 1 := by
        cases d with
        | zero => omega
        | succ k => rw [geom, sum_range_succ']; simp
      rw [hg0] at hrdiv
      exact hq.not_dvd_one hrdiv
    have hrcop : r.Coprime q := by
      apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      intro hqr
      have := Nat.le_of_dvd (by omega : 0 < r) hqr
      have := mem_range.mp hrlt
      omega
    have h := ap_prime_upper_submod hC hG hK hKC hD ha hq.pos hqcop hrcop hqle
    rwa [hqtot] at h
  have hsum_le := hmul.trans (sum_le_sum heach)
  rw [sum_const, nsmul_eq_mul] at hsum_le
  have hrcard : (roots.card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast geom_roots_mod_prime_card_le hq hd
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    linarith
  have hfin := hsum_le.trans (mul_le_mul_of_nonneg_right hrcard (by positivity))
  linarith [show ((d - 1 : ℕ) : ℝ) * (4 * (X : ℝ) / ((D.totient : ℝ) * ((q : ℝ) - 1))) =
      4 * ((d - 1 : ℕ) : ℝ) * (X : ℝ) / ((D.totient : ℝ) * ((q : ℝ) - 1)) by ring]

theorem residue_hits_card_le (X D a M r : ℕ) (hc : D.Coprime M) :
    ((range (X + 1)).filter fun e => Nat.mod e D = Nat.mod a D ∧ Nat.mod e M = Nat.mod r M).card ≤
      X / (D * M) + 1 := by
  let Q := D * M
  have hcard :
      ((range (X + 1)).filter fun e => Nat.mod e D = Nat.mod a D ∧ Nat.mod e M = Nat.mod r M).card ≤
        (range (X / Q + 1)).card := by
    refine card_le_card_of_injOn (fun e : ℕ => e / Q) ?_ ?_
    · intro e he
      have heX := mem_range.mp (mem_filter.mp he).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro e he f hf hef
      obtain ⟨_, heD, heM⟩ := mem_filter.mp he
      obtain ⟨_, hfD, hfM⟩ := mem_filter.mp hf
      have hD : e ≡ f [MOD D] := heD.trans hfD.symm
      have hM : e ≡ f [MOD M] := heM.trans hfM.symm
      have hmod : Nat.mod e Q = Nat.mod f Q :=
        (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hD, hM⟩
      have heq : Nat.mod e Q + Q * (e / Q) = e := Nat.mod_add_div e Q
      have hfq : Nat.mod f Q + Q * (f / Q) = f := Nat.mod_add_div f Q
      change e / Q = f / Q at hef
      rw [hmod, hef] at heq
      exact heq.symm.trans hfq
  simpa only [card_range] using hcard

theorem ap_poly_cube_sieve {D a d Y L X : ℕ} (hd0 : 0 < d) (hdY : d < Y) (hYL : Y ≤ L) :
    (((range (X + 1)).filter fun p =>
        Nat.mod p D = Nat.mod a D ∧
          ∃ q ∈ Ioc Y L, q.Prime ∧ ¬ q ∣ D ∧ q ^ 3 ∣ geom p d).card : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / (D : ℝ) * (1 / (Y : ℝ) ^ 2) + (L : ℝ)) := by
  let T := (Ioc Y L).filter fun q => q.Prime ∧ ¬ q ∣ D
  have hsub : ((range (X + 1)).filter fun p =>
      Nat.mod p D = Nat.mod a D ∧
        ∃ q ∈ Ioc Y L, q.Prime ∧ ¬ q ∣ D ∧ q ^ 3 ∣ geom p d) ⊆
      T.biUnion fun q =>
        ((range (q ^ 3)).filter fun r => q ^ 3 ∣ geom r d).biUnion fun r =>
          (range (X + 1)).filter fun p =>
            Nat.mod p D = Nat.mod a D ∧ Nat.mod p (q ^ 3) = Nat.mod r (q ^ 3) := by
    intro p hp
    obtain ⟨hpR, hpD, q, hqIoc, hqpr, hqD, hdiv⟩ := mem_filter.mp hp
    let r := Nat.mod p (q ^ 3)
    have hr_lt : r < q ^ 3 := Nat.mod_lt p (pow_pos hqpr.pos 3)
    have hrmod : geom r d ≡ geom p d [MOD q ^ 3] :=
      Nat.ModEq.sum fun i _ => (Nat.mod_modEq p (q ^ 3)).pow i
    refine mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hqIoc, hqpr, hqD⟩,
      mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr hr_lt,
        (hrmod.dvd_iff (dvd_refl _)).mpr hdiv⟩,
        mem_filter.mpr ⟨hpR, hpD, (Nat.mod_eq_of_lt hr_lt).symm⟩⟩⟩
  have hnat : ((range (X + 1)).filter fun p =>
      Nat.mod p D = Nat.mod a D ∧
        ∃ q ∈ Ioc Y L, q.Prime ∧ ¬ q ∣ D ∧ q ^ 3 ∣ geom p d).card ≤
      ∑ q ∈ T, (d - 1) * (X / (D * q ^ 3) + 1) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun q hq => ?_))
    obtain ⟨hqIoc, hqpr, hqD⟩ := mem_filter.mp hq
    have hqY : Y < q := (mem_Ioc.mp hqIoc).1
    have hcop : D.Coprime (q ^ 3) := ((hqpr.coprime_iff_not_dvd.mpr hqD).symm).pow_right 3
    let Rq := (range (q ^ 3)).filter fun r => q ^ 3 ∣ geom r d
    have hinner : (Rq.biUnion fun r => (range (X + 1)).filter fun p =>
        Nat.mod p D = Nat.mod a D ∧ Nat.mod p (q ^ 3) = Nat.mod r (q ^ 3)).card ≤
        ∑ _r ∈ Rq, (X / (D * q ^ 3) + 1) :=
      card_biUnion_le.trans (sum_le_sum fun r _ => residue_hits_card_le X D a (q ^ 3) r hcop)
    rw [sum_const, smul_eq_mul] at hinner
    exact hinner.trans (Nat.mul_le_mul_right _ (geom_roots_mod_cube_card_le hqpr hd0 (by omega)))
  have hreal : (((range (X + 1)).filter fun p =>
      Nat.mod p D = Nat.mod a D ∧
        ∃ q ∈ Ioc Y L, q.Prime ∧ ¬ q ∣ D ∧ q ^ 3 ∣ geom p d).card : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * ∑ q ∈ T, (((X / (D * q ^ 3) : ℕ) : ℝ) + 1) := by
    have hc : (((range (X + 1)).filter fun p =>
        Nat.mod p D = Nat.mod a D ∧
          ∃ q ∈ Ioc Y L, q.Prime ∧ ¬ q ∣ D ∧ q ^ 3 ∣ geom p d).card : ℝ) ≤
        ∑ q ∈ T, ((d - 1 : ℕ) : ℝ) * (((X / (D * q ^ 3) : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    rwa [← mul_sum] at hc
  have hTsub : T ⊆ Ioc Y L := filter_subset _ _
  have hsum_cube : (∑ q ∈ T, (1 : ℝ) / (q : ℝ) ^ 3) ≤ 1 / (Y : ℝ) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => by positivity)).trans
      (FirstRepairPrimeSupply.reciprocalCubeTail (by omega) hYL)
  have hTcard : (T.card : ℝ) ≤ (L : ℝ) := by
    have : T.card ≤ L := (card_le_card hTsub).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast this
  have hinner_real : (∑ q ∈ T, (((X / (D * q ^ 3) : ℕ) : ℝ) + 1)) ≤
      (X : ℝ) / (D : ℝ) * (1 / (Y : ℝ) ^ 2) + (L : ℝ) := by
    calc _ ≤ ∑ q ∈ T, ((X : ℝ) / (D : ℝ) * (1 / (q : ℝ) ^ 3) + 1) := by
          refine sum_le_sum fun q _ => add_le_add_left ?_ 1
          calc ((X / (D * q ^ 3) : ℕ) : ℝ) ≤ (X : ℝ) / ((D * q ^ 3 : ℕ) : ℝ) := Nat.cast_div_le
            _ = (X : ℝ) / (D : ℝ) * (1 / (q : ℝ) ^ 3) := by push_cast; ring
      _ = (X : ℝ) / (D : ℝ) * (∑ q ∈ T, (1 : ℝ) / (q : ℝ) ^ 3) + (T.card : ℝ) := by
          rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (X : ℝ) / (D : ℝ) * (1 / (Y : ℝ) ^ 2) + (L : ℝ) :=
          (add_le_add (mul_le_mul_of_nonneg_left hsum_cube (by positivity)) hTcard)
  exact hreal.trans (mul_le_mul_of_nonneg_left hinner_real (Nat.cast_nonneg _))

theorem large_prime_factors_card_le {v B k : ℕ} (hv : 0 < v) (hB : 1 < B) (hvk : v ≤ B ^ k) :
    (v.primeFactors.filter fun q => B < q).card ≤ k := by
  let S := v.primeFactors.filter fun q => B < q
  have hprod : B ^ S.card ≤ v := by
    calc B ^ S.card = ∏ _q ∈ S, B := (prod_const B).symm
      _ ≤ ∏ q ∈ S, q := prod_le_prod fun q hq => (mem_filter.mp hq).2.le
      _ ≤ ∏ q ∈ v.primeFactors, q :=
          prod_le_prod_of_subset_of_one_le (filter_subset _ _)
            (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_lt.le)
      _ ≤ v := Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
  exact (Nat.pow_le_pow_iff_right hB).mp (hprod.trans hvk)

theorem geom_power_free_of_cube_free {R d Y E p D : ℕ}
    (hR : 2 ≤ R) (hd : 1 ≤ d) (hdR : d ≤ R ^ 16) (hp : p ≤ R ^ 16) (hE : 4 * (d + 1) ≤ E)
    (hcube : ∀ q ∈ Ioc Y (R ^ 4), q.Prime → ¬ q ∣ D → ¬ q ^ 3 ∣ geom p d)
    {q : ℕ} (hq : q.Prime) (hqY : Y < q) (hqD : ¬ q ∣ D) :
    (geom p d).factorization q < E := by
  by_contra! hge
  have hqE : q ^ E ∣ geom p d :=
    (hq.pow_dvd_iff_le_factorization (geom_pos (by omega)).ne').mpr hge
  have hgeom_le : geom p d ≤ (R ^ 16) ^ (d + 1) := by
    have h1 : geom p d ≤ d * (R ^ 16) ^ d := by
      calc geom p d = ∑ i ∈ range d, p ^ i := rfl
        _ ≤ ∑ _i ∈ range d, (R ^ 16) ^ d := by
            refine sum_le_sum fun i hi => ?_
            exact (Nat.pow_le_pow_left hp i).trans
              (Nat.pow_le_pow_right (pow_pos (by omega : 0 < R) 16) (mem_range.mp hi).le)
        _ = d * (R ^ 16) ^ d := by rw [sum_const, card_range, smul_eq_mul]
    calc geom p d ≤ d * (R ^ 16) ^ d := h1
      _ ≤ R ^ 16 * (R ^ 16) ^ d := Nat.mul_le_mul_right _ hdR
      _ = (R ^ 16) ^ (d + 1) := (pow_succ' (R ^ 16) d).symm
  by_cases hq4 : q ≤ R ^ 4
  · exact hcube q (mem_Ioc.mpr ⟨hqY, hq4⟩) hq hqD ((pow_dvd_pow q (by omega : 3 ≤ E)).trans hqE)
  · have hqgt : R ^ 4 < q := by omega
    have hpow : (R ^ 16) ^ (d + 1) < q ^ E := by
      calc (R ^ 16) ^ (d + 1) = (R ^ 4) ^ (4 * (d + 1)) := by rw [← pow_mul, ← pow_mul]; ring_nf
        _ < q ^ (4 * (d + 1)) := Nat.pow_lt_pow_left hqgt (by omega)
        _ ≤ q ^ E := Nat.pow_le_pow_right hq.one_lt.le hE
    have hle := Nat.le_of_dvd (geom_pos (by omega)) hqE
    omega

theorem ap_harmonic_sum {q r Y M : ℕ} (hq : 2 ≤ q) (hY : 1 ≤ Y) (hM : 1 ≤ M) :
    (∑ n ∈ (Ioc Y M).filter (fun n => Nat.mod n q = r), (1 : ℝ) / (n : ℝ)) ≤
      1 / (Y : ℝ) + (Real.log (M : ℝ) + 1) / (q : ℝ) := by
  let S := (Ioc Y M).filter (fun n => Nat.mod n q = r)
  let S0 := S.filter fun n => n < q
  let S1 := S.filter fun n => q ≤ n
  have hpart : (∑ n ∈ S, (1 : ℝ) / (n : ℝ)) =
      (∑ n ∈ S0, (1 : ℝ) / (n : ℝ)) + ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) := by
    rw [← sum_filter_add_sum_filter_not S (fun n => n < q)]
    congr 1
    refine sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [S1, mem_filter, not_lt]
  rw [hpart]
  have hS0_card : S0.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have ha' := mem_filter.mp ha
    have hb' := mem_filter.mp hb
    have hma := (mem_filter.mp ha'.1).2
    have hmb := (mem_filter.mp hb'.1).2
    have h1 : a = r := by rw [← Nat.mod_eq_of_lt ha'.2]; exact hma
    have h2 : b = r := by rw [← Nat.mod_eq_of_lt hb'.2]; exact hmb
    exact h1.trans h2.symm
  have h0 : (∑ n ∈ S0, (1 : ℝ) / (n : ℝ)) ≤ 1 / (Y : ℝ) := by
    calc _ ≤ ∑ _n ∈ S0, (1 : ℝ) / (Y : ℝ) := by
          refine sum_le_sum fun n hn => ?_
          have hgt : Y < n := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
          exact one_div_le_one_div_of_le (by exact_mod_cast hY) (by exact_mod_cast hgt.le)
      _ = (S0.card : ℝ) * (1 / (Y : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / (Y : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS0_card) (by positivity)
      _ = 1 / (Y : ℝ) := one_mul _
  have h1 : (∑ n ∈ S1, (1 : ℝ) / (n : ℝ)) ≤ (Real.log (M : ℝ) + 1) / (q : ℝ) := by
    have hinj : Set.InjOn (fun n => n / q) (S1 : Set ℕ) := by
      intro a ha b hb hab
      have hma : Nat.mod a q = r := (mem_filter.mp (mem_filter.mp ha).1).2
      have hmb : Nat.mod b q = r := (mem_filter.mp (mem_filter.mp hb).1).2
      have hae : q * (a / q) + Nat.mod a q = a := Nat.div_add_mod a q
      have hbe : q * (b / q) + Nat.mod b q = b := Nat.div_add_mod b q
      change a / q = b / q at hab
      rw [hab, hma, ← hmb] at hae
      exact hae.symm.trans hbe
    have himg : S1.image (fun n => n / q) ⊆ Ico 1 (M + 1) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
      have hn1 := mem_filter.mp hn
      have hnM : n ≤ M := (mem_Ioc.mp (mem_filter.mp hn1.1).1).2
      refine mem_Ico.mpr ⟨Nat.div_pos hn1.2 (by omega), ?_⟩
      have : n / q ≤ M := (Nat.div_le_self n q).trans hnM
      omega
    have hsum1 : (∑ n ∈ S1, (1 : ℝ) / (n : ℝ)) ≤
        (1 / (q : ℝ)) * ∑ n ∈ S1, (1 : ℝ) / ((n / q : ℕ) : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hnq : q ≤ n := (mem_filter.mp hn).2
      have hkpos : 0 < n / q := Nat.div_pos hnq (by omega)
      have hle : q * (n / q) ≤ n := Nat.mul_div_le n q
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
    have hsum2 : (∑ n ∈ S1, (1 : ℝ) / ((n / q : ℕ) : ℝ)) =
        ∑ k ∈ S1.image (fun n => n / q), (1 : ℝ) / (k : ℝ) :=
      (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
    have hsum3 : (∑ k ∈ S1.image (fun n => n / q), (1 : ℝ) / (k : ℝ)) ≤
        ∑ k ∈ Ico 1 (M + 1), (1 : ℝ) / (k : ℝ) :=
      sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have hharm : (∑ k ∈ Ico 1 (M + 1), (1 : ℝ) / (k : ℝ)) ≤ Real.log (M : ℝ) + 1 := by
      have haux : ∀ N : ℕ, 1 ≤ N →
          (∑ k ∈ Ico 1 (N + 1), (1 : ℝ) / (k : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
        intro N hN
        induction N, hN using Nat.le_induction with
        | base => simp
        | succ r hr ih =>
          rw [sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
          have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
          have hstep := Real.one_sub_inv_le_log_of_pos
            (show (0 : ℝ) < ((r : ℝ) + 1) / (r : ℝ) by positivity)
          have hid : 1 - (((r : ℝ) + 1) / (r : ℝ))⁻¹ = 1 / ((r : ℝ) + 1) := by field_simp; ring
          have hlog : Real.log ((r : ℝ) + 1) =
              Real.log (r : ℝ) + Real.log (((r : ℝ) + 1) / (r : ℝ)) := by
            rw [← Real.log_mul hrpos.ne' (by positivity)]
            congr 1; field_simp
          push_cast
          linarith
      exact haux M hM
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    calc (∑ n ∈ S1, (1 : ℝ) / (n : ℝ))
        ≤ (1 / (q : ℝ)) * (Real.log (M : ℝ) + 1) :=
          hsum1.trans (mul_le_mul_of_nonneg_left (hsum2.le.trans (hsum3.trans hharm)) (by positivity))
      _ = (Real.log (M : ℝ) + 1) / (q : ℝ) := by ring
  linarith

theorem rough_totient_ratio {m X Y : ℕ} (hm : 0 < m) (hY : 2 ≤ Y) (hmX : m ≤ X)
    (hrough : ∀ ℓ ∈ m.primeFactors, Y < ℓ) :
    (m : ℝ) / (m.totient : ℝ) ≤ Real.exp (2 * (Real.log (X : ℝ) / Real.log (Y : ℝ)) / (Y : ℝ)) := by
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hcard : (m.primeFactors.card : ℝ) ≤ Real.log (X : ℝ) / Real.log (Y : ℝ) := by
    have hpow : Y ^ m.primeFactors.card ≤ X := by
      calc Y ^ m.primeFactors.card = ∏ _ℓ ∈ m.primeFactors, Y := (prod_const Y).symm
        _ ≤ ∏ ℓ ∈ m.primeFactors, ℓ := prod_le_prod fun ℓ hℓ => (hrough ℓ hℓ).le
        _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
        _ ≤ X := hmX
    have hcast : ((Y : ℝ) ^ m.primeFactors.card) ≤ (X : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlogY).mpr hlog
  have hratio : (m : ℝ) / (m.totient : ℝ) =
      ∏ ℓ ∈ m.primeFactors, (1 + 1 / ((ℓ : ℝ) - 1)) := by
    have htot_r : (m.totient : ℝ) = (m : ℝ) * ∏ ℓ ∈ m.primeFactors, (1 - ((ℓ : ℝ))⁻¹) := by
      have hcast := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors m)
      simpa using hcast
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [htot_r, div_mul_eq_div_div, div_self hm_ne, one_div, ← prod_inv_distrib]
    refine prod_congr rfl fun ℓ hℓ => ?_
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).two_le
    have hne1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have hne0 : (ℓ : ℝ) ≠ 0 := by linarith
    have hsub : 1 - ((ℓ : ℝ))⁻¹ = ((ℓ : ℝ) - 1) / (ℓ : ℝ) := by field_simp
    rw [hsub, inv_div]
    field_simp
    ring
  rw [hratio]
  calc ∏ ℓ ∈ m.primeFactors, (1 + 1 / ((ℓ : ℝ) - 1))
      ≤ ∏ ℓ ∈ m.primeFactors, Real.exp (1 / ((ℓ : ℝ) - 1)) := by
        refine prod_le_prod₀ (fun ℓ hℓ => ?_) (fun ℓ _ => ?_)
        · have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).two_le
          have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
          positivity
        · linarith [Real.add_one_le_exp (1 / ((ℓ : ℝ) - 1))]
    _ = Real.exp (∑ ℓ ∈ m.primeFactors, 1 / ((ℓ : ℝ) - 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2 * (Real.log (X : ℝ) / Real.log (Y : ℝ)) / (Y : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hsum : (∑ ℓ ∈ m.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 1)) ≤
            (m.primeFactors.card : ℝ) * (2 / (Y : ℝ)) := by
          calc _ ≤ ∑ _ℓ ∈ m.primeFactors, 2 / (Y : ℝ) := by
                refine sum_le_sum fun ℓ hℓ => ?_
                have hgt := hrough ℓ hℓ
                have h1 : (Y : ℝ) ≤ (ℓ : ℝ) - 1 := by
                  have hc : (((Y : ℝ) + 1)) ≤ ℓ := by exact_mod_cast (show Y + 1 ≤ ℓ by omega)
                  linarith
                calc (1 : ℝ) / ((ℓ : ℝ) - 1) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le hYpos h1
                  _ ≤ 2 / (Y : ℝ) := div_le_div_of_nonneg_right (by norm_num) hYpos.le
            _ = _ := by rw [sum_const, nsmul_eq_mul]
        have h2 := mul_le_mul_of_nonneg_right hcard (show (0 : ℝ) ≤ 2 / (Y : ℝ) by positivity)
        linarith [show Real.log (X : ℝ) / Real.log (Y : ℝ) * (2 / (Y : ℝ)) =
            2 * (Real.log (X : ℝ) / Real.log (Y : ℝ)) / (Y : ℝ) by ring]

end RepairShortBudget.Analytic

namespace RepairShortBudget.Selection

open Finset RepairShortBudget.Geom RepairShortBudget.Analytic

private lemma geom_le_R4_pow {R d p : ℕ} (hR : 1 ≤ R)
    (hdR : d ≤ R ^ 16) (hp : p ≤ R ^ 16) :
    geom p d ≤ (R ^ 4) ^ (4 * (d + 1)) := by
  have h1 : geom p d ≤ d * (R ^ 16) ^ d := by
    calc geom p d = ∑ i ∈ range d, p ^ i := rfl
      _ ≤ ∑ _i ∈ range d, (R ^ 16) ^ d := by
          refine sum_le_sum fun i hi => ?_
          exact (Nat.pow_le_pow_left hp i).trans
            (Nat.pow_le_pow_right (pow_pos hR 16) (mem_range.mp hi).le)
      _ = d * (R ^ 16) ^ d := by rw [sum_const, card_range, smul_eq_mul]
  calc geom p d ≤ d * (R ^ 16) ^ d := h1
    _ ≤ R ^ 16 * (R ^ 16) ^ d := Nat.mul_le_mul_right _ hdR
    _ = (R ^ 16) ^ (d + 1) := (pow_succ' (R ^ 16) d).symm
    _ = (R ^ 4) ^ (4 * (d + 1)) := by rw [← pow_mul, ← pow_mul]; ring_nf

private lemma recip_pred_mul_tail {Z L : ℕ} (hZ : 2 ≤ Z) (hZL : Z ≤ L) :
    (∑ q ∈ Ioc Z L, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤ 1 / (Z : ℝ) := by
  have htel : ∀ N : ℕ, Z ≤ N →
      (∑ q ∈ Ioc Z N, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) = 1 / (Z : ℝ) - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rw [Ioc_self, sum_empty, sub_self]
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, ih]
      have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast (hZ.trans hn)
      have hZ1 : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
      push_cast
      have hne1 : (n : ℝ) ≠ 0 := by linarith
      have hne2 : (n : ℝ) + 1 ≠ 0 := by linarith
      have hneZ : (Z : ℝ) ≠ 0 := by linarith
      have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
      rw [hsub]
      field_simp
      ring
  rw [htel L hZL]
  have : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  linarith

private lemma swap_weight_sum (S Q : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (w : ℕ → ℝ) :
    (∑ p ∈ S, ∑ q ∈ Q.filter (fun q => P p q), w q) =
      ∑ q ∈ Q, ((S.filter (fun p => P p q)).card : ℝ) * w q := by
  calc (∑ p ∈ S, ∑ q ∈ Q.filter (fun q => P p q), w q)
      = ∑ p ∈ S, ∑ q ∈ Q, if P p q then w q else 0 := by
          refine sum_congr rfl fun p _ => ?_
          rw [sum_filter]
    _ = ∑ q ∈ Q, ∑ p ∈ S, if P p q then w q else 0 := sum_comm
    _ = ∑ q ∈ Q, ((S.filter (fun p => P p q)).card : ℝ) * w q := by
          refine sum_congr rfl fun q _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]

private lemma exists_le_avg {S : Finset ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hne : S.Nonempty) (hsum : ∑ p ∈ S, f p ≤ (S.card : ℝ) * B) :
    ∃ p ∈ S, f p ≤ B := by
  by_contra! hall
  have hgt : (S.card : ℝ) * B < ∑ p ∈ S, f p := by
    calc (S.card : ℝ) * B = ∑ _p ∈ S, B := by rw [sum_const, nsmul_eq_mul]
      _ < ∑ p ∈ S, f p := sum_lt_sum_of_nonempty hne hall
  linarith

private lemma markov_card_le {S : Finset ℕ} {f : ℕ → ℝ} {B : ℝ} [DecidablePred fun p => B < f p]
    (hnon : ∀ p ∈ S, 0 ≤ f p) :
    ((S.filter fun p => B < f p).card : ℝ) * B ≤ ∑ p ∈ S, f p := by
  calc ((S.filter fun p => B < f p).card : ℝ) * B
      = ∑ _p ∈ S.filter (fun p => B < f p), B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S.filter (fun p => B < f p), f p :=
        sum_le_sum fun p hp => (mem_filter.mp hp).2.le
    _ ≤ ∑ p ∈ S, f p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => hnon p hp)

private lemma frac_rearrange_q (a b c d e : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    a * b / (c * d) / e = (a * (b / (c * e))) * (1 / d) := by
  field_simp

private lemma frac_rearrange_q2 (a b c d e q : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hq : q ≠ 0) :
    a * b / (c * d) / e * (1 / q) = (a * (b / (c * e))) * (1 / (q * d)) := by
  field_simp

private lemma cube_sieve_bad_le {K D a d m c : ℕ}
    (hK : 10000 ≤ K) (hD : 0 < D) (hd : 1 ≤ d) (hc : 1 ≤ c) (hc48 : c ≤ 48)
    (hdY : d < 2 ^ m) (hYR4 : 2 ^ m ≤ (K * D) ^ 4)
    (hcube_small : (2 * (c : ℝ)) * (d : ℝ) * Real.log (((K * D) ^ 16 : ℕ) : ℝ) ≤
      ((2 ^ m : ℕ) : ℝ) ^ 2) :
    let R := K * D
    let X := R ^ 16
    (((range (X + 1)).filter fun p =>
        Nat.mod p D = Nat.mod a D ∧
          ∃ q ∈ Ioc (2 ^ m) (R ^ 4), q.Prime ∧ ¬ q ∣ D ∧ q ^ 3 ∣ geom p d).card : ℝ) ≤
      (X : ℝ) / ((c : ℝ) * (D.totient : ℝ) * Real.log (X : ℝ)) := by
  dsimp only
  let R := K * D
  let X := R ^ 16
  have hRK : K ≤ R := Nat.le_mul_of_pos_right K hD
  have hDR : D ≤ R := Nat.le_mul_of_pos_left D (by omega : 0 < K)
  have hR10k : 10000 ≤ R := hK.trans hRK
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hcube := ap_poly_cube_sieve (D := D) (a := a) (d := d) (Y := 2 ^ m) (L := R ^ 4) (X := X)
    hd hdY hYR4
  have hphiD : (D.totient : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hterm1 : ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / (D : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2)) ≤
      (X : ℝ) / ((2 * (c : ℝ)) * (D : ℝ) * Real.log (X : ℝ)) := by
    have hd1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have h2mpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ 2 := by positivity
    have h1 : (d : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2) ≤ 1 / ((2 * (c : ℝ)) * Real.log (X : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ h2mpos (by positivity)]
      change (2 * (c : ℝ)) * (d : ℝ) * Real.log (X : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ 2 at hcube_small
      linarith only [hcube_small]
    calc ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / (D : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2))
        ≤ (d : ℝ) * ((X : ℝ) / (D : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hd1 (by positivity)
      _ = ((X : ℝ) / (D : ℝ)) * ((d : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2)) := by ring
      _ ≤ ((X : ℝ) / (D : ℝ)) * (1 / ((2 * (c : ℝ)) * Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (X : ℝ) / ((2 * (c : ℝ)) * (D : ℝ) * Real.log (X : ℝ)) := by ring
  have hterm2 : ((d - 1 : ℕ) : ℝ) * ((R ^ 4 : ℕ) : ℝ) ≤
      (X : ℝ) / ((2 * (c : ℝ)) * (D : ℝ) * Real.log (X : ℝ)) := by
    have hlogX : Real.log (X : ℝ) ≤ 16 * (R : ℝ) := by
      have hcast : (X : ℝ) = (R : ℝ) ^ 16 := by dsimp [X]; push_cast; rfl
      rw [hcast, Real.log_pow]
      push_cast
      linarith [Real.log_le_self (show (0 : ℝ) ≤ R by positivity)]
    have hdR4 : ((d - 1 : ℕ) : ℝ) ≤ (R : ℝ) ^ 4 := by
      have : d - 1 ≤ R ^ 4 := (by omega : d - 1 ≤ 2 ^ m).trans hYR4
      exact_mod_cast this
    have hDR' : (D : ℝ) ≤ R := by exact_mod_cast hDR
    have hRreal : (10000 : ℝ) ≤ R := by exact_mod_cast hR10k
    have hc48' : (c : ℝ) ≤ 48 := by exact_mod_cast hc48
    rw [le_div_iff₀ (by positivity)]
    have hcastX : (X : ℝ) = (R : ℝ) ^ 16 := by dsimp [X]; push_cast; rfl
    have hcastR4 : ((R ^ 4 : ℕ) : ℝ) = (R : ℝ) ^ 4 := by push_cast; rfl
    rw [hcastR4]
    have h1 : ((d - 1 : ℕ) : ℝ) * (R : ℝ) ^ 4 * ((2 * (c : ℝ)) * (D : ℝ) * Real.log (X : ℝ)) ≤
        (R : ℝ) ^ 4 * (R : ℝ) ^ 4 * (96 * (R : ℝ) * (16 * (R : ℝ))) := by
      have ha1 : ((d - 1 : ℕ) : ℝ) * (R : ℝ) ^ 4 ≤ (R : ℝ) ^ 4 * (R : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hdR4 (by positivity)
      have ha2 : (2 * (c : ℝ)) * (D : ℝ) ≤ 96 * (R : ℝ) := by nlinarith only [hc48', hDR', hDpos, hcpos]
      have ha3 : (2 * (c : ℝ)) * (D : ℝ) * Real.log (X : ℝ) ≤ 96 * (R : ℝ) * (16 * (R : ℝ)) :=
        mul_le_mul ha2 hlogX hlogXpos.le (by positivity)
      exact mul_le_mul ha1 ha3 (by positivity) (by positivity)
    have hpow : (R : ℝ) ^ 10 ≤ (R : ℝ) ^ 15 := pow_le_pow_right₀ (by linarith) (by decide)
    have h16 : (R : ℝ) ^ 16 = (R : ℝ) * (R : ℝ) ^ 15 := by ring
    have hmid : (R : ℝ) ^ 4 * (R : ℝ) ^ 4 * (96 * (R : ℝ) * (16 * (R : ℝ))) = 1536 * (R : ℝ) ^ 10 := by ring
    have hfin : 1536 * (R : ℝ) ^ 10 ≤ (R : ℝ) ^ 16 := by
      nlinarith only [hRreal, hpow, h16, show (0 : ℝ) ≤ (R : ℝ) ^ 10 by positivity,
        show (0 : ℝ) ≤ (R : ℝ) ^ 15 by positivity]
    linarith only [h1, hmid, hfin, hcastX]
  have hD_le : (X : ℝ) / ((c : ℝ) * (D : ℝ) * Real.log (X : ℝ)) ≤
      (X : ℝ) / ((c : ℝ) * (D.totient : ℝ) * Real.log (X : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphiD hcpos.le) hlogXpos.le)
  have hsum_terms : ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / (D : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2) + ((R ^ 4 : ℕ) : ℝ)) ≤
      (X : ℝ) / ((c : ℝ) * (D : ℝ) * Real.log (X : ℝ)) := by
    have hid : (X : ℝ) / ((2 * (c : ℝ)) * (D : ℝ) * Real.log (X : ℝ)) +
        (X : ℝ) / ((2 * (c : ℝ)) * (D : ℝ) * Real.log (X : ℝ)) =
        (X : ℝ) / ((c : ℝ) * (D : ℝ) * Real.log (X : ℝ)) := by ring
    linarith only [hterm1, hterm2, hid,
      mul_add ((d - 1 : ℕ) : ℝ) ((X : ℝ) / (D : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2)) ((R ^ 4 : ℕ) : ℝ)]
  exact hcube.trans (hsum_terms.trans hD_le)

theorem avg_omega_geom_bound {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a d m M : ℕ} (hD : 0 < D) (ha : a.Coprime D) (hd : 1 ≤ d)
    (hm : K ^ 6 ≤ 2 ^ m) (hmM : m ≤ M) (hR4M : (K * D) ^ 4 ≤ 2 ^ M) (hdR : d ≤ (K * D) ^ 16)
    {S : Finset ℕ}
    (hS : S ⊆ (Ioc (Nat.sqrt ((K * D) ^ 16)) ((K * D) ^ 16)).filter
      (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D)) :
    let R := K * D
    let X := R ^ 16
    (∑ p ∈ S, (((geom p d).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D).card : ℝ)) ≤
      (S.card : ℝ) * (4 * ((d + 1 : ℕ) : ℝ)) +
        24 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
          (Real.log ((M : ℝ) / (m : ℝ)) + 1) := by
  classical
  dsimp only
  let R := K * D
  let X := R ^ 16
  have hR10k : 10000 ≤ R := hK.trans (Nat.le_mul_of_pos_right K hD)
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  let Qmed := (Ioc (2 ^ m) (R ^ 4)).filter fun q => q.Prime ∧ ¬ q ∣ D
  have hsplit : ∀ p ∈ S,
      (((geom p d).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D).card : ℝ) ≤
        (4 * ((d + 1 : ℕ) : ℝ)) + ((Qmed.filter fun q => q ∣ geom p d).card : ℝ) := by
    intro p hp
    have hpX : p ≤ X := (mem_Ioc.mp (mem_filter.mp (hS hp)).1).2
    have hsub : ((geom p d).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D) ⊆
        ((geom p d).primeFactors.filter fun q => R ^ 4 < q) ∪
          (Qmed.filter fun q => q ∣ geom p d) := by
      intro q hq
      obtain ⟨hqpf, hqm, hqD⟩ := mem_filter.mp hq
      obtain ⟨hqpr, hqdiv, _⟩ := Nat.mem_primeFactors.mp hqpf
      by_cases hgt : R ^ 4 < q
      · exact mem_union_left _ (mem_filter.mpr ⟨hqpf, hgt⟩)
      · exact mem_union_right _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqm, by omega⟩, hqpr, hqD⟩, hqdiv⟩)
    have hlarge : ((geom p d).primeFactors.filter fun q => R ^ 4 < q).card ≤ 4 * (d + 1) :=
      large_prime_factors_card_le (geom_pos (by omega))
        (by have : 2 ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega)
        (geom_le_R4_pow (by omega) hdR hpX)
    have hnat : ((geom p d).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D).card ≤
        4 * (d + 1) + (Qmed.filter fun q => q ∣ geom p d).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hlarge _))
    exact_mod_cast hnat
  have hsum1 : (∑ p ∈ S, (((geom p d).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D).card : ℝ)) ≤
      (S.card : ℝ) * (4 * ((d + 1 : ℕ) : ℝ)) +
        ∑ p ∈ S, ((Qmed.filter fun q => q ∣ geom p d).card : ℝ) := by
    calc _ ≤ ∑ p ∈ S, ((4 * ((d + 1 : ℕ) : ℝ)) + ((Qmed.filter fun q => q ∣ geom p d).card : ℝ)) :=
          sum_le_sum hsplit
      _ = (S.card : ℝ) * (4 * ((d + 1 : ℕ) : ℝ)) +
            ∑ p ∈ S, ((Qmed.filter fun q => q ∣ geom p d).card : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hswap : (∑ p ∈ S, ((Qmed.filter fun q => q ∣ geom p d).card : ℝ)) =
      ∑ q ∈ Qmed, ((S.filter fun p => q ∣ geom p d).card : ℝ) := by
    have h := swap_weight_sum S Qmed (fun p q => q ∣ geom p d) (fun _ => (1 : ℝ))
    simpa only [sum_const, nsmul_eq_mul, mul_one] using h
  have hmed : (∑ q ∈ Qmed, ((S.filter fun p => q ∣ geom p d).card : ℝ)) ≤
      24 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
        (Real.log ((M : ℝ) / (m : ℝ)) + 1) := by
    have heach : ∀ q ∈ Qmed, ((S.filter fun p => q ∣ geom p d).card : ℝ) ≤
        (4 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
          ((1 : ℝ) / ((q : ℝ) - 1)) := by
      intro q hq
      obtain ⟨hqIoc, hqpr, hqD⟩ := mem_filter.mp hq
      have hqle : q ≤ R ^ 6 := (mem_Ioc.mp hqIoc).2.trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide))
      have hsubS : S.filter (fun p => q ∣ geom p d) ⊆
          (Ioc (Nat.sqrt X) X).filter
            (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ q ∣ geom p d) := by
        intro p hp
        obtain ⟨hpS, hdiv⟩ := mem_filter.mp hp
        obtain ⟨hIoc, hpr, hmod⟩ := mem_filter.mp (hS hpS)
        exact mem_filter.mpr ⟨hIoc, hpr, hmod, hdiv⟩
      have hhit := ap_poly_hits_upper hC hG hK hKC hD ha hd hqpr hqD hqle
      have hcard : ((S.filter fun p => q ∣ geom p d).card : ℝ) * Real.log (X : ℝ) ≤
          4 * ((d - 1 : ℕ) : ℝ) * (X : ℝ) / ((D.totient : ℝ) * ((q : ℝ) - 1)) :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsubS) hlogXpos.le).trans hhit
      have hdiv := (le_div_iff₀ hlogXpos).mpr hcard
      have hq1ne : (q : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hqpr.two_le
        linarith
      have hid := frac_rearrange_q (4 * ((d - 1 : ℕ) : ℝ)) (X : ℝ) (D.totient : ℝ) ((q : ℝ) - 1)
        (Real.log (X : ℝ)) hphipos.ne' hq1ne hlogXpos.ne'
      linarith only [hdiv, hid]
    have hQsub : Qmed ⊆ (Ioc (2 ^ m) (2 ^ M)).filter Nat.Prime := by
      intro q hq
      obtain ⟨hqIoc, hqpr, _⟩ := mem_filter.mp hq
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hqIoc
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2.trans hR4M⟩, hqpr⟩
    have hsum_q : (∑ q ∈ Qmed, (1 : ℝ) / ((q : ℝ) - 1)) ≤
        6 * (Real.log ((M : ℝ) / (m : ℝ)) + 1) := by
      refine (sum_le_sum_of_subset_of_nonneg hQsub fun q hq _ => ?_).trans
        (prime_recip_sum_log hC hG hK hKC hm hmM)
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
      have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
    calc ∑ q ∈ Qmed, ((S.filter fun p => q ∣ geom p d).card : ℝ)
        ≤ ∑ q ∈ Qmed,
            (4 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
              ((1 : ℝ) / ((q : ℝ) - 1)) := sum_le_sum heach
      _ = (4 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
            ∑ q ∈ Qmed, (1 : ℝ) / ((q : ℝ) - 1) := (mul_sum _ _ _).symm
      _ ≤ (4 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
            (6 * (Real.log ((M : ℝ) / (m : ℝ)) + 1)) :=
          mul_le_mul_of_nonneg_left hsum_q (by positivity)
      _ = _ := by ring
  linarith only [hsum1, hswap, hmed]

theorem avg_mass_geom_bound {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a d Z : ℕ} (hD : 0 < D) (ha : a.Coprime D) (hd : 1 ≤ d)
    (hZ : 2 ≤ Z) (hZR4 : Z ≤ (K * D) ^ 4) (hdR : d ≤ (K * D) ^ 16)
    {S : Finset ℕ}
    (hS : S ⊆ (Ioc (Nat.sqrt ((K * D) ^ 16)) ((K * D) ^ 16)).filter
      (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D))
    (hrough : ∀ p ∈ S, ∀ q ∈ (geom p d).primeFactors, Z < q ∧ ¬ q ∣ D) :
    let R := K * D
    let X := R ^ 16
    (∑ p ∈ S, ∑ q ∈ (geom p d).primeFactors, (1 : ℝ) / (q : ℝ)) ≤
      (S.card : ℝ) * (4 * ((d + 1 : ℕ) : ℝ) / (R : ℝ) ^ 4) +
        4 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) * (1 / (Z : ℝ)) := by
  classical
  dsimp only
  let R := K * D
  let X := R ^ 16
  have hR10k : 10000 ≤ R := hK.trans (Nat.le_mul_of_pos_right K hD)
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  let Qmed := (Ioc Z (R ^ 4)).filter fun q => q.Prime ∧ ¬ q ∣ D
  have hsplit : ∀ p ∈ S, (∑ q ∈ (geom p d).primeFactors, (1 : ℝ) / (q : ℝ)) ≤
      4 * ((d + 1 : ℕ) : ℝ) / (R : ℝ) ^ 4 +
        ∑ q ∈ Qmed.filter (fun q => q ∣ geom p d), (1 : ℝ) / (q : ℝ) := by
    intro p hp
    have hpX : p ≤ X := (mem_Ioc.mp (mem_filter.mp (hS hp)).1).2
    have hsub : (geom p d).primeFactors ⊆
        ((geom p d).primeFactors.filter fun q => R ^ 4 < q) ∪
          (Qmed.filter fun q => q ∣ geom p d) := by
      intro q hq
      obtain ⟨hqZ, hqD⟩ := hrough p hp q hq
      obtain ⟨hqpr, hqdiv, _⟩ := Nat.mem_primeFactors.mp hq
      by_cases hgt : R ^ 4 < q
      · exact mem_union_left _ (mem_filter.mpr ⟨hq, hgt⟩)
      · exact mem_union_right _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqZ, by omega⟩, hqpr, hqD⟩, hqdiv⟩)
    have hsum_u : (∑ q ∈ (geom p d).primeFactors, (1 : ℝ) / (q : ℝ)) ≤
        (∑ q ∈ (geom p d).primeFactors.filter fun q => R ^ 4 < q, (1 : ℝ) / (q : ℝ)) +
          ∑ q ∈ Qmed.filter (fun q => q ∣ geom p d), (1 : ℝ) / (q : ℝ) := by
      have h1 := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / (q : ℝ)) hsub
        (fun _ _ _ => by positivity)
      have h2 := sum_union_inter (s₁ := (geom p d).primeFactors.filter fun q => R ^ 4 < q)
        (s₂ := Qmed.filter fun q => q ∣ geom p d) (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))
      have hi : 0 ≤ ∑ q ∈ ((geom p d).primeFactors.filter fun q => R ^ 4 < q) ∩
          (Qmed.filter fun q => q ∣ geom p d), (1 : ℝ) / (q : ℝ) :=
        sum_nonneg fun _ _ => by positivity
      linarith only [h1, h2, hi]
    have hlarge : ((geom p d).primeFactors.filter fun q => R ^ 4 < q).card ≤ 4 * (d + 1) :=
      large_prime_factors_card_le (geom_pos (by omega))
        (by have : 2 ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega)
        (geom_le_R4_pow (by omega) hdR hpX)
    have hbig : (∑ q ∈ (geom p d).primeFactors.filter fun q => R ^ 4 < q, (1 : ℝ) / (q : ℝ)) ≤
        4 * ((d + 1 : ℕ) : ℝ) / (R : ℝ) ^ 4 := by
      have hR4pos : (0 : ℝ) < (R : ℝ) ^ 4 := by
        have : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
        positivity
      calc _ ≤ ∑ _q ∈ (geom p d).primeFactors.filter fun q => R ^ 4 < q, (1 : ℝ) / (R : ℝ) ^ 4 := by
            refine sum_le_sum fun q hq => ?_
            have hgt : R ^ 4 < q := (mem_filter.mp hq).2
            exact one_div_le_one_div_of_le hR4pos (by exact_mod_cast hgt.le)
        _ = (((geom p d).primeFactors.filter fun q => R ^ 4 < q).card : ℝ) * (1 / (R : ℝ) ^ 4) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (4 * ((d + 1 : ℕ) : ℝ)) * (1 / (R : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlarge) (by positivity)
        _ = 4 * ((d + 1 : ℕ) : ℝ) / (R : ℝ) ^ 4 := by ring
    linarith only [hsum_u, hbig]
  have hsum1 : (∑ p ∈ S, ∑ q ∈ (geom p d).primeFactors, (1 : ℝ) / (q : ℝ)) ≤
      (S.card : ℝ) * (4 * ((d + 1 : ℕ) : ℝ) / (R : ℝ) ^ 4) +
        ∑ p ∈ S, ∑ q ∈ Qmed.filter (fun q => q ∣ geom p d), (1 : ℝ) / (q : ℝ) := by
    calc _ ≤ ∑ p ∈ S, (4 * ((d + 1 : ℕ) : ℝ) / (R : ℝ) ^ 4 +
              ∑ q ∈ Qmed.filter (fun q => q ∣ geom p d), (1 : ℝ) / (q : ℝ)) := sum_le_sum hsplit
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [swap_weight_sum] at hsum1
  have hmed : (∑ q ∈ Qmed, ((S.filter fun p => q ∣ geom p d).card : ℝ) * ((1 : ℝ) / (q : ℝ))) ≤
      4 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) * (1 / (Z : ℝ)) := by
    have heach : ∀ q ∈ Qmed, ((S.filter fun p => q ∣ geom p d).card : ℝ) * ((1 : ℝ) / (q : ℝ)) ≤
        (4 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
          ((1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
      intro q hq
      obtain ⟨hqIoc, hqpr, hqD⟩ := mem_filter.mp hq
      have hqle : q ≤ R ^ 6 := (mem_Ioc.mp hqIoc).2.trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide))
      have hsubS : S.filter (fun p => q ∣ geom p d) ⊆
          (Ioc (Nat.sqrt X) X).filter
            (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ q ∣ geom p d) := by
        intro p hp
        obtain ⟨hpS, hdiv⟩ := mem_filter.mp hp
        obtain ⟨hIoc, hpr, hmod⟩ := mem_filter.mp (hS hpS)
        exact mem_filter.mpr ⟨hIoc, hpr, hmod, hdiv⟩
      have hhit := ap_poly_hits_upper hC hG hK hKC hD ha hd hqpr hqD hqle
      have hcard : ((S.filter fun p => q ∣ geom p d).card : ℝ) ≤
          4 * ((d - 1 : ℕ) : ℝ) * (X : ℝ) / ((D.totient : ℝ) * ((q : ℝ) - 1)) / Real.log (X : ℝ) :=
        (le_div_iff₀ hlogXpos).mpr
          ((mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsubS) hlogXpos.le).trans hhit)
      have hmul := mul_le_mul_of_nonneg_right hcard (show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity)
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqpr.two_le
      have hid := frac_rearrange_q2 (4 * ((d - 1 : ℕ) : ℝ)) (X : ℝ) (D.totient : ℝ) ((q : ℝ) - 1)
        (Real.log (X : ℝ)) (q : ℝ) hphipos.ne' (by linarith) hlogXpos.ne' (by linarith)
      linarith only [hmul, hid]
    have htail : (∑ q ∈ Qmed, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤ 1 / (Z : ℝ) := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => ?_).trans
        (recip_pred_mul_tail hZ hZR4)
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (hZ.trans (mem_Ioc.mp hq).1.le)
      have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
    calc _ ≤ ∑ q ∈ Qmed,
            (4 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
              ((1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := sum_le_sum heach
      _ = (4 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
            ∑ q ∈ Qmed, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  linarith only [hsum1, hmed]

theorem select_geom_prime {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a d E m M : ℕ} (hD : 0 < D) (ha : a.Coprime D) (hd : 1 ≤ d)
    (hE : 4 * (d + 1) ≤ E) (hm : K ^ 6 ≤ 2 ^ m) (hdY : d < 2 ^ m) (hYR4 : 2 ^ m ≤ (K * D) ^ 4)
    (hmM : m ≤ M) (hR4M : (K * D) ^ 4 ≤ 2 ^ M) (hdR : d ≤ (K * D) ^ 16)
    (hcube_small : 12 * (d : ℝ) * Real.log (((K * D) ^ 16 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ 2) :
    let R := K * D
    let X := R ^ 16
    ∃ p : ℕ, p.Prime ∧ Nat.sqrt X < p ∧ p ≤ X ∧ p ≡ a [MOD D] ∧
      (∀ q, q.Prime → 2 ^ m < q → ¬ q ∣ D → (geom p d).factorization q < E) ∧
      (((geom p d).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D).card : ℝ) ≤
        4 * ((d + 1 : ℕ) : ℝ) + 144 * ((d - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1) := by
  classical
  dsimp only
  let R := K * D
  let X := R ^ 16
  have hR10k : 10000 ≤ R := hK.trans (Nat.le_mul_of_pos_right K hD)
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  let Sall := (Ioc (Nat.sqrt X) X).filter fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D
  let Sbad := (range (X + 1)).filter fun p =>
    Nat.mod p D = Nat.mod a D ∧
      ∃ q ∈ Ioc (2 ^ m) (R ^ 4), q.Prime ∧ ¬ q ∣ D ∧ q ^ 3 ∣ geom p d
  let Sgood := Sall \ Sbad
  have hSall_lb : (X : ℝ) / (3 * (D.totient : ℝ) * Real.log (X : ℝ)) ≤ (Sall.card : ℝ) := by
    have hlow := ap_prime_lower_high hC hG hK hKC hD ha
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (D.totient : ℝ))).mp hlow
    have h2 : (Sall.card : ℝ) * (3 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        (Sall.card : ℝ) * Real.log (X : ℝ) * (3 * (D.totient : ℝ)) := by ring
    linarith only [h1, h2]
  have hbad_le : (Sbad.card : ℝ) ≤ (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) := by
    have hcs : (2 * ((6 : ℕ) : ℝ)) * (d : ℝ) * Real.log (((K * D) ^ 16 : ℕ) : ℝ) ≤
        ((2 ^ m : ℕ) : ℝ) ^ 2 := by
      have h6 : (2 * ((6 : ℕ) : ℝ)) = 12 := by norm_num
      rw [h6]; exact hcube_small
    simpa [Sbad, X, R] using cube_sieve_bad_le (K := K) (D := D) (a := a) (d := d) (m := m) (c := 6)
      hK hD hd (by decide) (by decide) hdY hYR4 hcs
  have hSgood_lb : (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) ≤ (Sgood.card : ℝ) := by
    have hsub : Sall ⊆ Sgood ∪ Sbad := fun p hp => by
      by_cases hb : p ∈ Sbad
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp, hb⟩)
    have hcsr : (Sall.card : ℝ) ≤ (Sgood.card : ℝ) + (Sbad.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hid : (X : ℝ) / (3 * (D.totient : ℝ) * Real.log (X : ℝ)) -
        (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) := by ring
    linarith only [hSall_lb, hbad_le, hcsr, hid]
  have hSgood_ne : Sgood.Nonempty := by
    apply Finset.card_pos.mp
    have hXpos : (0 : ℝ) < X := by
      have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
      exact_mod_cast (by omega : 0 < X)
    have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
    have hpos : (0 : ℝ) < (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) := by positivity
    exact_mod_cast (lt_of_lt_of_le hpos hSgood_lb)
  have havg := avg_omega_geom_bound (S := Sgood) hC hG hK hKC hD ha hd hm hmM hR4M hdR sdiff_subset
  have havg2 : (∑ p ∈ Sgood, (((geom p d).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D).card : ℝ)) ≤
      (Sgood.card : ℝ) *
        (4 * ((d + 1 : ℕ) : ℝ) + 144 * ((d - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1)) := by
    have hfactor : (X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)) ≤ 6 * (Sgood.card : ℝ) := by
      have hid : (X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)) =
          6 * ((X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ))) := by ring
      linarith only [hSgood_lb, hid]
    have hlog_nonneg : 0 ≤ Real.log ((M : ℝ) / (m : ℝ)) + 1 := by
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, pow_zero] at hm
        have : 10000 ^ 6 ≤ 1 := (Nat.pow_le_pow_left hK 6).trans hm
        omega
      have h1 : (1 : ℝ) ≤ (M : ℝ) / (m : ℝ) := (one_le_div (by exact_mod_cast hmpos)).mpr (by exact_mod_cast hmM)
      linarith only [Real.log_nonneg h1]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfactor (show (0 : ℝ) ≤ 24 * ((d - 1 : ℕ) : ℝ) by positivity))
      hlog_nonneg
    have hre : 24 * ((d - 1 : ℕ) : ℝ) * (6 * (Sgood.card : ℝ)) * (Real.log ((M : ℝ) / (m : ℝ)) + 1) =
        (Sgood.card : ℝ) * (144 * ((d - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1)) := by ring
    change (∑ p ∈ Sgood, (((geom p d).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D).card : ℝ)) ≤
      (Sgood.card : ℝ) * (4 * ((d + 1 : ℕ) : ℝ)) +
        24 * ((d - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
          (Real.log ((M : ℝ) / (m : ℝ)) + 1) at havg
    linarith only [havg, hmul, hre,
      mul_add (Sgood.card : ℝ) (4 * ((d + 1 : ℕ) : ℝ))
        (144 * ((d - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1))]
  obtain ⟨p, hpGood, hpBound⟩ := exists_le_avg hSgood_ne havg2
  obtain ⟨hpAll, hpNotBad⟩ := mem_sdiff.mp hpGood
  obtain ⟨hpIoc, hpr, hpMod⟩ := mem_filter.mp hpAll
  obtain ⟨hpgt, hple⟩ := mem_Ioc.mp hpIoc
  refine ⟨p, hpr, hpgt, hple, hpMod, ?_, hpBound⟩
  intro q hqpr hqm hqD
  apply geom_power_free_of_cube_free (R := R) (d := d) (Y := 2 ^ m) (E := E) (p := p) (D := D)
    (by omega) hd hdR hple hE ?_ hqpr hqm hqD
  intro q' hq'Ioc hq'pr hq'D hq'cube
  exact hpNotBad (mem_filter.mpr ⟨mem_range.mpr (by omega), hpMod, q', hq'Ioc, hq'pr, hq'D, hq'cube⟩)

private theorem select_A1_T_pool {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a P2 E m t M : ℕ} (hD : 0 < D) (ha : a.Coprime D) (hP2 : 2 ≤ P2)
    (hE : 4 * (P2 + 1) ≤ E) (hm : K ^ 6 ≤ 2 ^ m) (hP2Y : P2 < 2 ^ m)
    (hZR4 : 2 ^ (m + t) ≤ (K * D) ^ 4) (hmM : m ≤ M) (hR4M : (K * D) ^ 4 ≤ 2 ^ M)
    (hP2R : P2 ≤ (K * D) ^ 16)
    (hAvoid : ∀ p : ℕ, p.Prime → p ≡ a [MOD D] → ∀ q ∈ (geom p P2).primeFactors, 2 ^ m < q ∧ ¬ q ∣ D)
    (hwin : 216 * ((P2 - 1 : ℕ) : ℝ) * (t : ℝ) ≤ (m : ℝ))
    (hcube_small : 48 * (P2 : ℝ) * Real.log (((K * D) ^ 16 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ 2) :
    let R := K * D
    let X := R ^ 16
    ∃ Sgood : Finset ℕ,
      Sgood ⊆ (Ioc (Nat.sqrt X) X).filter (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D) ∧
      (X : ℝ) / (12 * (D.totient : ℝ) * Real.log (X : ℝ)) ≤ (Sgood.card : ℝ) ∧
      ∀ p ∈ Sgood, p.Prime ∧ Nat.sqrt X < p ∧ p ≤ X ∧ p ≡ a [MOD D] ∧
        (∀ q ∈ (geom p P2).primeFactors, 2 ^ (m + t) < q ∧ ¬ q ∣ D) ∧
        (∀ q ∈ (geom p P2).primeFactors, (geom p P2).factorization q < E) ∧
        (∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ)) ≤
          200 * (P2 : ℝ) / ((2 ^ (m + t) : ℕ) : ℝ) ∧
        ((geom p P2).primeFactors.card : ℝ) ≤
          20 * ((P2 + 1 : ℕ) : ℝ) + 600 * ((P2 - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1) := by
  classical
  dsimp only
  let R := K * D
  let X := R ^ 16
  let Z := 2 ^ (m + t)
  have hR10k : 10000 ≤ R := hK.trans (Nat.le_mul_of_pos_right K hD)
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm
    have : 10000 ^ 6 ≤ 1 := (Nat.pow_le_pow_left hK 6).trans hm
    omega
  have hYR4 : 2 ^ m ≤ R ^ 4 := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m t)).trans hZR4
  let Sall := (Ioc (Nat.sqrt X) X).filter fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D
  have hSall_lb : (X : ℝ) / (3 * (D.totient : ℝ) * Real.log (X : ℝ)) ≤ (Sall.card : ℝ) := by
    have hlow := ap_prime_lower_high hC hG hK hKC hD ha
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (D.totient : ℝ))).mp hlow
    have h2 : (Sall.card : ℝ) * (3 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        (Sall.card : ℝ) * Real.log (X : ℝ) * (3 * (D.totient : ℝ)) := by ring
    linarith only [h1, h2]
  let Qwin := (Ioc (2 ^ m) Z).filter fun q => q.Prime ∧ ¬ q ∣ D
  let B1 := Sall.filter fun p => ∃ q ∈ Qwin, q ∣ geom p P2
  let B2 := (range (X + 1)).filter fun p =>
    Nat.mod p D = Nat.mod a D ∧
      ∃ q ∈ Ioc (2 ^ m) (R ^ 4), q.Prime ∧ ¬ q ∣ D ∧ q ^ 3 ∣ geom p P2
  have hB1_le : (B1.card : ℝ) ≤ (X : ℝ) / (9 * (D.totient : ℝ) * Real.log (X : ℝ)) := by
    have hsub : B1 ⊆ Qwin.biUnion fun q => Sall.filter fun p => q ∣ geom p P2 := by
      intro p hp
      obtain ⟨hpAll, q, hqW, hdiv⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨q, hqW, mem_filter.mpr ⟨hpAll, hdiv⟩⟩
    have hcard : (B1.card : ℝ) ≤ ∑ q ∈ Qwin, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have heach : ∀ q ∈ Qwin, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ) ≤
        (4 * ((P2 - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
          ((1 : ℝ) / ((q : ℝ) - 1)) := by
      intro q hq
      obtain ⟨hqIoc, hqpr, hqD⟩ := mem_filter.mp hq
      have hqle : q ≤ R ^ 6 := (mem_Ioc.mp hqIoc).2.trans
        (hZR4.trans (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide)))
      have hhit := ap_poly_hits_upper hC hG hK hKC hD ha (by omega : 1 ≤ P2) hqpr hqD hqle
      have heq : Sall.filter (fun p => q ∣ geom p P2) =
          (Ioc (Nat.sqrt X) X).filter
            (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ q ∣ geom p P2) := by
        ext p; simp only [Sall, mem_filter]; tauto
      rw [heq]
      have hdiv := (le_div_iff₀ hlogXpos).mpr hhit
      have hq1ne : (q : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hqpr.two_le
        linarith
      have hid := frac_rearrange_q (4 * ((P2 - 1 : ℕ) : ℝ)) (X : ℝ) (D.totient : ℝ) ((q : ℝ) - 1)
        (Real.log (X : ℝ)) hphipos.ne' hq1ne hlogXpos.ne'
      linarith only [hdiv, hid]
    have hQsub : Qwin ⊆ (Ioc (2 ^ m) Z).filter Nat.Prime := by
      intro q hq; obtain ⟨h1, h2, _⟩ := mem_filter.mp hq; exact mem_filter.mpr ⟨h1, h2⟩
    have hwin_sum : (∑ q ∈ Qwin, (1 : ℝ) / ((q : ℝ) - 1)) ≤ 6 * (t : ℝ) / (m : ℝ) := by
      refine (sum_le_sum_of_subset_of_nonneg hQsub fun q hq _ => ?_).trans
        (prime_recip_sum_window hC hG hK hKC hm)
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
      have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
    have h1 := (hcard.trans (sum_le_sum heach)).trans_eq (mul_sum _ _ _).symm
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hwin_sum (by positivity))
    have hrat : 24 * ((P2 - 1 : ℕ) : ℝ) * (t : ℝ) / (m : ℝ) ≤ 1 / 9 := by
      rw [div_le_iff₀ (by exact_mod_cast hmpos : (0 : ℝ) < m)]
      linarith only [hwin]
    have hre : (4 * ((P2 - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
        (6 * (t : ℝ) / (m : ℝ)) =
        (24 * ((P2 - 1 : ℕ) : ℝ) * (t : ℝ) / (m : ℝ)) *
          ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) := by ring
    have hmul := mul_le_mul_of_nonneg_right hrat
      (show (0 : ℝ) ≤ (X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)) by positivity)
    have h9 : (1 / 9 : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) =
        (X : ℝ) / (9 * (D.totient : ℝ) * Real.log (X : ℝ)) := by ring
    linarith only [h2, hre, hmul, h9]
  have hB2_le : (B2.card : ℝ) ≤ (X : ℝ) / (24 * (D.totient : ℝ) * Real.log (X : ℝ)) := by
    have hcs : (2 * ((24 : ℕ) : ℝ)) * (P2 : ℝ) * Real.log (((K * D) ^ 16 : ℕ) : ℝ) ≤
        ((2 ^ m : ℕ) : ℝ) ^ 2 := by
      have h24 : (2 * ((24 : ℕ) : ℝ)) = 48 := by norm_num
      rw [h24]; exact hcube_small
    simpa [B2, X, R] using cube_sieve_bad_le (K := K) (D := D) (a := a) (d := P2) (m := m) (c := 24)
      hK hD (by omega) (by decide) (by decide) hP2Y hYR4 hcs
  let S1 := (Sall \ B1) \ B2
  have hS1_rough : ∀ p ∈ S1, ∀ q ∈ (geom p P2).primeFactors, Z < q ∧ ¬ q ∣ D := by
    intro p hp q hq
    have hpAll : p ∈ Sall := (mem_sdiff.mp (mem_sdiff.mp hp).1).1
    have hpNotB1 : p ∉ B1 := (mem_sdiff.mp (mem_sdiff.mp hp).1).2
    obtain ⟨_, hpr, hmod⟩ := mem_filter.mp hpAll
    obtain ⟨hqm, hqD⟩ := hAvoid p hpr hmod q hq
    refine ⟨?_, hqD⟩
    by_contra! hle
    exact hpNotB1 (mem_filter.mpr ⟨hpAll, q,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqm, hle⟩, Nat.prime_of_mem_primeFactors hq, hqD⟩,
      Nat.dvd_of_mem_primeFactors hq⟩)
  have hS1_sub : S1 ⊆ Sall := (sdiff_subset).trans sdiff_subset
  have hS1_lb : (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) ≤ (S1.card : ℝ) := by
    have hsub : Sall ⊆ S1 ∪ B1 ∪ B2 := fun p hp => by
      by_cases h2 : p ∈ B2
      · exact mem_union_right _ h2
      · by_cases h1 : p ∈ B1
        · exact mem_union_left _ (mem_union_right _ h1)
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp, h1⟩, h2⟩))
    have hreal : (Sall.card : ℝ) ≤ (S1.card : ℝ) + (B1.card : ℝ) + (B2.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hpos : (0 : ℝ) ≤ (X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)) := by positivity
    have hid1 : (X : ℝ) / (3 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        (24 / 72 : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) := by ring
    have hid2 : (X : ℝ) / (9 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        (8 / 72 : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) := by ring
    have hid3 : (X : ℝ) / (24 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        (3 / 72 : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) := by ring
    have hid4 : (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        (12 / 72 : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) := by ring
    linarith only [hSall_lb, hB1_le, hB2_le, hreal, hpos, hid1, hid2, hid3, hid4]
  have hX_le_S1 : (X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)) ≤ 6 * (S1.card : ℝ) := by
    have hid : (X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)) =
        6 * ((X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ))) := by ring
    linarith only [hS1_lb, hid]
  have hZ2 : 2 ≤ Z := by
    have : 2 ^ 1 ≤ 2 ^ (m + t) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  let massCap : ℝ := 200 * (P2 : ℝ) / (Z : ℝ)
  let omegaCap : ℝ :=
    20 * ((P2 + 1 : ℕ) : ℝ) + 600 * ((P2 - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1)
  let B3 := S1.filter fun p => massCap < ∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ)
  let B4 := S1.filter fun p => omegaCap < ((geom p P2).primeFactors.card : ℝ)
  have hB3_le : (B3.card : ℝ) ≤ (S1.card : ℝ) / 4 := by
    have hmass := avg_mass_geom_bound hC hG hK hKC hD ha (by omega : 1 ≤ P2) hZ2 hZR4 hP2R
      hS1_sub hS1_rough
    change (∑ p ∈ S1, ∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ)) ≤
      (S1.card : ℝ) * (4 * ((P2 + 1 : ℕ) : ℝ) / (R : ℝ) ^ 4) +
        4 * ((P2 - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) * (1 / (Z : ℝ)) at hmass
    have hmk := markov_card_le (S := S1)
      (f := fun p => ∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ)) (B := massCap)
      (fun _ _ => sum_nonneg fun _ _ => by positivity)
    have hZleR4 : (Z : ℝ) ≤ (R : ℝ) ^ 4 := by exact_mod_cast hZR4
    have hZpos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
    have h1 : 4 * ((P2 + 1 : ℕ) : ℝ) / (R : ℝ) ^ 4 ≤ 8 * (P2 : ℝ) / (Z : ℝ) := by
      have hP2' : ((P2 + 1 : ℕ) : ℝ) ≤ 2 * (P2 : ℝ) := by exact_mod_cast (show P2 + 1 ≤ 2 * P2 by omega)
      calc 4 * ((P2 + 1 : ℕ) : ℝ) / (R : ℝ) ^ 4
          ≤ 4 * (2 * (P2 : ℝ)) / (R : ℝ) ^ 4 := div_le_div_of_nonneg_right (by linarith only [hP2']) (by positivity)
        _ ≤ 4 * (2 * (P2 : ℝ)) / (Z : ℝ) := div_le_div_of_nonneg_left (by positivity) hZpos hZleR4
        _ = 8 * (P2 : ℝ) / (Z : ℝ) := by ring
    have hP2m1 : ((P2 - 1 : ℕ) : ℝ) ≤ (P2 : ℝ) := by exact_mod_cast Nat.sub_le P2 1
    have h2 : 4 * ((P2 - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) * (1 / (Z : ℝ)) ≤
        (S1.card : ℝ) * (24 * (P2 : ℝ) / (Z : ℝ)) := by
      have ha1 : 4 * ((P2 - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) ≤
          4 * (P2 : ℝ) * (6 * (S1.card : ℝ)) :=
        mul_le_mul (by linarith only [hP2m1]) hX_le_S1 (by positivity) (by positivity)
      have ha2 := mul_le_mul_of_nonneg_right ha1 (show (0 : ℝ) ≤ 1 / (Z : ℝ) by positivity)
      have hid : 4 * (P2 : ℝ) * (6 * (S1.card : ℝ)) * (1 / (Z : ℝ)) =
          (S1.card : ℝ) * (24 * (P2 : ℝ) / (Z : ℝ)) := by ring
      linarith only [ha2, hid]
    have h1' := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg S1.card)
    have h3 : (B3.card : ℝ) * massCap ≤ (S1.card : ℝ) * (32 * (P2 : ℝ) / (Z : ℝ)) := by
      have hid : (S1.card : ℝ) * (8 * (P2 : ℝ) / (Z : ℝ)) + (S1.card : ℝ) * (24 * (P2 : ℝ) / (Z : ℝ)) =
          (S1.card : ℝ) * (32 * (P2 : ℝ) / (Z : ℝ)) := by ring
      change (B3.card : ℝ) * massCap ≤ ∑ p ∈ S1, ∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ) at hmk
      linarith only [hmk, hmass, h1', h2, hid]
    have h32 : 32 * (P2 : ℝ) / (Z : ℝ) ≤ massCap / 4 := by
      have hid : massCap / 4 = 50 * ((P2 : ℝ) / (Z : ℝ)) := by dsimp [massCap]; ring
      have h32' : 32 * (P2 : ℝ) / (Z : ℝ) = 32 * ((P2 : ℝ) / (Z : ℝ)) := by ring
      have hpz : (0 : ℝ) ≤ (P2 : ℝ) / (Z : ℝ) := by positivity
      linarith only [hid, h32', hpz]
    have h4 := h3.trans (mul_le_mul_of_nonneg_left h32 (Nat.cast_nonneg S1.card))
    have hmassCap_pos : 0 < massCap := by
      dsimp [massCap]
      have : (0 : ℝ) < P2 := by exact_mod_cast (by omega : 0 < P2)
      positivity
    have hre : (S1.card : ℝ) * (massCap / 4) = ((S1.card : ℝ) / 4) * massCap := by ring
    exact le_of_mul_le_mul_right (by linarith only [h4, hre]) hmassCap_pos
  have hB4_le : (B4.card : ℝ) ≤ (S1.card : ℝ) / 4 := by
    have homg := avg_omega_geom_bound hC hG hK hKC hD ha (by omega : 1 ≤ P2) hm hmM hR4M hP2R hS1_sub
    change (∑ p ∈ S1, (((geom p P2).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D).card : ℝ)) ≤
      (S1.card : ℝ) * (4 * ((P2 + 1 : ℕ) : ℝ)) +
        24 * ((P2 - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
          (Real.log ((M : ℝ) / (m : ℝ)) + 1) at homg
    have heq_sum : (∑ p ∈ S1, ((geom p P2).primeFactors.card : ℝ)) =
        ∑ p ∈ S1, (((geom p P2).primeFactors.filter fun q => 2 ^ m < q ∧ ¬ q ∣ D).card : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      congr 2
      symm
      rw [filter_eq_self]
      intro q hq
      have hr := hS1_rough p hp q hq
      exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.le_add_right m t)).trans_lt hr.1, hr.2⟩
    have hmk := markov_card_le (S := S1)
      (f := fun p => ((geom p P2).primeFactors.card : ℝ)) (B := omegaCap)
      (fun _ _ => Nat.cast_nonneg _)
    change (B4.card : ℝ) * omegaCap ≤ ∑ p ∈ S1, ((geom p P2).primeFactors.card : ℝ) at hmk
    have hlog_nonneg : 0 ≤ Real.log ((M : ℝ) / (m : ℝ)) + 1 := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) / (m : ℝ) := (one_le_div (by exact_mod_cast hmpos)).mpr (by exact_mod_cast hmM)
      linarith only [Real.log_nonneg h1]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hX_le_S1 (show (0 : ℝ) ≤ 24 * ((P2 - 1 : ℕ) : ℝ) by positivity))
      hlog_nonneg
    have hre1 : 24 * ((P2 - 1 : ℕ) : ℝ) * (6 * (S1.card : ℝ)) * (Real.log ((M : ℝ) / (m : ℝ)) + 1) =
        (S1.card : ℝ) * (144 * ((P2 - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1)) := by ring
    have h4 : 4 * ((P2 + 1 : ℕ) : ℝ) +
        144 * ((P2 - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1) ≤ omegaCap / 4 := by
      have hid : omegaCap / 4 = 5 * ((P2 + 1 : ℕ) : ℝ) +
          150 * ((P2 - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1) := by dsimp [omegaCap]; ring
      have hnn1 : (0 : ℝ) ≤ ((P2 + 1 : ℕ) : ℝ) := by positivity
      have hnn2 : (0 : ℝ) ≤ ((P2 - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1) := by positivity
      linarith only [hid, hnn1, hnn2]
    have h4' := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg S1.card)
    have hre2 : (S1.card : ℝ) * (omegaCap / 4) = ((S1.card : ℝ) / 4) * omegaCap := by ring
    have homg_pos : 0 < omegaCap := by
      dsimp [omegaCap]
      have h1 : (0 : ℝ) < ((P2 + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ ((P2 - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1) := by positivity
      linarith only [h1, h2]
    have hcomb : (B4.card : ℝ) * omegaCap ≤ ((S1.card : ℝ) / 4) * omegaCap := by
      linarith only [hmk, heq_sum, homg, hmul, hre1, h4', hre2,
        mul_add (S1.card : ℝ) (4 * ((P2 + 1 : ℕ) : ℝ))
          (144 * ((P2 - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1))]
    exact le_of_mul_le_mul_right hcomb homg_pos
  let Sgood := (S1 \ B3) \ B4
  have hSgood_lb : (X : ℝ) / (12 * (D.totient : ℝ) * Real.log (X : ℝ)) ≤ (Sgood.card : ℝ) := by
    have hsub : S1 ⊆ Sgood ∪ B3 ∪ B4 := fun p hp => by
      by_cases h4 : p ∈ B4
      · exact mem_union_right _ h4
      · by_cases h3 : p ∈ B3
        · exact mem_union_left _ (mem_union_right _ h3)
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp, h3⟩, h4⟩))
    have hreal : (S1.card : ℝ) ≤ (Sgood.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hid : (X : ℝ) / (12 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        ((X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ))) / 2 := by ring
    linarith only [hS1_lb, hB3_le, hB4_le, hreal, hid]
  refine ⟨Sgood, ((sdiff_subset).trans sdiff_subset).trans hS1_sub, hSgood_lb, ?_⟩
  intro p hp
  have hpS1 : p ∈ S1 := (mem_sdiff.mp (mem_sdiff.mp hp).1).1
  have hpNotB3 : p ∉ B3 := (mem_sdiff.mp (mem_sdiff.mp hp).1).2
  have hpNotB4 : p ∉ B4 := (mem_sdiff.mp hp).2
  have hpAll : p ∈ Sall := hS1_sub hpS1
  have hpNotB2 : p ∉ B2 := (mem_sdiff.mp hpS1).2
  obtain ⟨hpIoc, hpr, hpMod⟩ := mem_filter.mp hpAll
  obtain ⟨hpgt, hple⟩ := mem_Ioc.mp hpIoc
  refine ⟨hpr, hpgt, hple, hpMod, hS1_rough p hpS1, ?_, ?_, ?_⟩
  · intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqr := hS1_rough p hpS1 q hq
    have hqm : 2 ^ m < q :=
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m t)).trans_lt hqr.1
    apply geom_power_free_of_cube_free (R := R) (d := P2) (Y := 2 ^ m) (E := E) (p := p) (D := D)
      (by omega) (by omega) hP2R hple hE ?_ hqpr hqm hqr.2
    intro q' hq'Ioc hq'pr hq'D hq'cube
    exact hpNotB2 (mem_filter.mpr ⟨mem_range.mpr (by omega), hpMod, q', hq'Ioc, hq'pr, hq'D, hq'cube⟩)
  · by_contra! hgt
    exact hpNotB3 (mem_filter.mpr ⟨hpS1, hgt⟩)
  · by_contra! hgt
    exact hpNotB4 (mem_filter.mpr ⟨hpS1, hgt⟩)

theorem select_A1_T_family {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a P2 E m t M N : ℕ} (hD : 0 < D) (ha : a.Coprime D) (hP2 : 2 ≤ P2)
    (hE : 4 * (P2 + 1) ≤ E) (hm : K ^ 6 ≤ 2 ^ m) (hP2Y : P2 < 2 ^ m)
    (hZR4 : 2 ^ (m + t) ≤ (K * D) ^ 4) (hmM : m ≤ M) (hR4M : (K * D) ^ 4 ≤ 2 ^ M)
    (hP2R : P2 ≤ (K * D) ^ 16)
    (hAvoid : ∀ p : ℕ, p.Prime → p ≡ a [MOD D] → ∀ q ∈ (geom p P2).primeFactors, 2 ^ m < q ∧ ¬ q ∣ D)
    (hwin : 216 * ((P2 - 1 : ℕ) : ℝ) * (t : ℝ) ≤ (m : ℝ))
    (hcube_small : 48 * (P2 : ℝ) * Real.log (((K * D) ^ 16 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ 2)
    (hZ_small : (N : ℝ) * (60000 * (P2 : ℝ) ^ 2) ≤ ((2 ^ (m + t) : ℕ) : ℝ))
    (hN_small : (N : ℝ) * (1200 * (P2 : ℝ) ^ 2) * Real.log (((K * D) ^ 16 : ℕ) : ℝ) ≤
      ((K * D : ℕ) : ℝ) ^ 4) :
    let R := K * D
    let X := R ^ 16
    ∃ S : Finset ℕ, S.card = N ∧
      (∀ p ∈ S, p.Prime ∧ Nat.sqrt X < p ∧ p ≤ X ∧ p ≡ a [MOD D] ∧
        (∀ q ∈ (geom p P2).primeFactors, 2 ^ (m + t) < q ∧ ¬ q ∣ D) ∧
        (∀ q ∈ (geom p P2).primeFactors, (geom p P2).factorization q < E) ∧
        (∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ)) ≤
          200 * (P2 : ℝ) / ((2 ^ (m + t) : ℕ) : ℝ) ∧
        ((geom p P2).primeFactors.card : ℝ) ≤
          20 * ((P2 + 1 : ℕ) : ℝ) + 600 * ((P2 - 1 : ℕ) : ℝ) * (Real.log ((M : ℝ) / (m : ℝ)) + 1)) ∧
      (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → (geom p₁ P2).Coprime (geom p₂ P2)) := by
  classical
  dsimp only
  let R := K * D
  let X := R ^ 16
  let Z := 2 ^ (m + t)
  let massCap : ℝ := 200 * (P2 : ℝ) / (Z : ℝ)
  have hR10k : 10000 ≤ R := hK.trans (Nat.le_mul_of_pos_right K hD)
  have hDR : D ≤ R := Nat.le_mul_of_pos_left D (by omega : 0 < K)
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  obtain ⟨Sgood, hSgood_sub, hSgood_lb, hgood_prop⟩ :=
    select_A1_T_pool hC hG hK hKC hD ha hP2 hE hm hP2Y hZR4 hmM hR4M hP2R hAvoid hwin hcube_small
  let Sall := (Ioc (Nat.sqrt X) X).filter fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D
  have hbuild : ∀ k : ℕ, k ≤ N →
      ∃ T : Finset ℕ, T ⊆ Sgood ∧ T.card = k ∧
        ∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁ ≠ p₂ → (geom p₁ P2).Coprime (geom p₂ P2) := by
    intro k hk
    induction k with
    | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
    | succ r ih =>
      obtain ⟨T, hTsub, hTcard, hTcop⟩ := ih (by omega)
      let Qprev : Finset ℕ := T.biUnion fun p => (geom p P2).primeFactors
      let QprevSmall := Qprev.filter fun q => q ≤ R ^ 4
      let QprevBig := Qprev.filter fun q => R ^ 4 < q
      let Bad := T ∪ Qprev.biUnion fun q => Sall.filter fun p => q ∣ geom p P2
      have hQsmall_mass : (∑ q ∈ QprevSmall, (1 : ℝ) / ((q : ℝ) - 1)) ≤ 2 * (r : ℝ) * massCap := by
        have hsub1 : (∑ q ∈ QprevSmall, (1 : ℝ) / ((q : ℝ) - 1)) ≤
            2 * ∑ q ∈ Qprev, (1 : ℝ) / (q : ℝ) := by
          have ha1 : (∑ q ∈ QprevSmall, (1 : ℝ) / ((q : ℝ) - 1)) ≤
              ∑ q ∈ QprevSmall, 2 * ((1 : ℝ) / (q : ℝ)) := by
            refine sum_le_sum fun q hq => ?_
            obtain ⟨p, _, hqpf⟩ := mem_biUnion.mp (mem_filter.mp hq).1
            have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hqpf).two_le
            have hne1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [h2]
            rw [mul_one_div, div_le_div_iff₀ hne1 (by linarith only [h2])]
            linarith only [h2]
          rw [← mul_sum] at ha1
          exact ha1.trans (mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity) (by norm_num))
        have h2 : (∑ q ∈ Qprev, (1 : ℝ) / (q : ℝ)) ≤ (r : ℝ) * massCap := by
          have hb : ∀ U : Finset ℕ,
              (∑ q ∈ U.biUnion (fun p => (geom p P2).primeFactors), (1 : ℝ) / (q : ℝ)) ≤
                ∑ p ∈ U, ∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ) := by
            intro U
            induction U using Finset.induction_on with
            | empty => simp
            | @insert x U hx ihU =>
              rw [biUnion_insert, sum_insert hx]
              have hu := sum_union_inter (s₁ := (geom x P2).primeFactors)
                (s₂ := U.biUnion fun p => (geom p P2).primeFactors) (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))
              have hi : 0 ≤ ∑ q ∈ (geom x P2).primeFactors ∩
                  U.biUnion (fun p => (geom p P2).primeFactors), (1 : ℝ) / (q : ℝ) :=
                sum_nonneg fun _ _ => by positivity
              linarith only [hu, hi, ihU]
          have h3 : (∑ p ∈ T, ∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ)) ≤
              (r : ℝ) * massCap := by
            calc _ ≤ ∑ _p ∈ T, massCap := sum_le_sum fun p hp => (hgood_prop p (hTsub hp)).2.2.2.2.2.2.1
              _ = (T.card : ℝ) * massCap := by rw [sum_const, nsmul_eq_mul]
              _ = (r : ℝ) * massCap := by rw [hTcard]
          exact (hb T).trans h3
        linarith only [hsub1, h2]
      have hQbig_card : QprevBig.card ≤ r * (4 * (P2 + 1)) := by
        have hsub : QprevBig ⊆ T.biUnion fun p => (geom p P2).primeFactors.filter fun q => R ^ 4 < q := by
          intro q hq
          obtain ⟨hqP, hgt⟩ := mem_filter.mp hq
          obtain ⟨p, hpT, hqpf⟩ := mem_biUnion.mp hqP
          exact mem_biUnion.mpr ⟨p, hpT, mem_filter.mpr ⟨hqpf, hgt⟩⟩
        have h1 : QprevBig.card ≤ ∑ p ∈ T, ((geom p P2).primeFactors.filter fun q => R ^ 4 < q).card :=
          (card_le_card hsub).trans card_biUnion_le
        have h2 : ∑ p ∈ T, ((geom p P2).primeFactors.filter fun q => R ^ 4 < q).card ≤
            ∑ _p ∈ T, 4 * (P2 + 1) := by
          refine sum_le_sum fun p hp => ?_
          have hple := (hgood_prop p (hTsub hp)).2.2.1
          exact large_prime_factors_card_le (geom_pos (by omega))
            (by have : 2 ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega)
            (geom_le_R4_pow (by omega) hP2R hple)
        rw [sum_const, smul_eq_mul, hTcard] at h2
        exact h1.trans h2
      have hBad_small : (∑ q ∈ QprevSmall, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ)) ≤
          (X : ℝ) / (36 * (D.totient : ℝ) * Real.log (X : ℝ)) := by
        have heach : ∀ q ∈ QprevSmall, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ) ≤
            (4 * ((P2 - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
              ((1 : ℝ) / ((q : ℝ) - 1)) := by
          intro q hq
          obtain ⟨hqP, hqle4⟩ := mem_filter.mp hq
          obtain ⟨p0, hp0T, hqpf⟩ := mem_biUnion.mp hqP
          have hqpr := Nat.prime_of_mem_primeFactors hqpf
          have hqD : ¬ q ∣ D := ((hgood_prop p0 (hTsub hp0T)).2.2.2.2.1 q hqpf).2
          have hqle6 : q ≤ R ^ 6 := hqle4.trans (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide))
          have hhit := ap_poly_hits_upper hC hG hK hKC hD ha (by omega : 1 ≤ P2) hqpr hqD hqle6
          have heq : Sall.filter (fun p => q ∣ geom p P2) =
              (Ioc (Nat.sqrt X) X).filter
                (fun p => p.Prime ∧ Nat.mod p D = Nat.mod a D ∧ q ∣ geom p P2) := by
            ext p; simp only [Sall, mem_filter]; tauto
          rw [heq]
          have hdiv := (le_div_iff₀ hlogXpos).mpr hhit
          have hq1ne : (q : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ q := by exact_mod_cast hqpr.two_le
            linarith only [this]
          have hid := frac_rearrange_q (4 * ((P2 - 1 : ℕ) : ℝ)) (X : ℝ) (D.totient : ℝ) ((q : ℝ) - 1)
            (Real.log (X : ℝ)) hphipos.ne' hq1ne hlogXpos.ne'
          linarith only [hdiv, hid]
        have h1 := (sum_le_sum heach).trans_eq (mul_sum _ _ _).symm
        have h2 := h1.trans (mul_le_mul_of_nonneg_left hQsmall_mass (by positivity))
        have hcoeff : 4 * ((P2 - 1 : ℕ) : ℝ) * (2 * (r : ℝ) * massCap) ≤ 1 / 36 := by
          dsimp [massCap]
          have hrN : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show r ≤ N by omega)
          have hP2m1 : ((P2 - 1 : ℕ) : ℝ) ≤ (P2 : ℝ) := by exact_mod_cast Nat.sub_le P2 1
          have hZpos : (0 : ℝ) < Z := by
            have : 0 < Z := pow_pos (by decide : 0 < 2) _
            exact_mod_cast this
          have hnum : 4 * ((P2 - 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (200 * (P2 : ℝ))) ≤
              (N : ℝ) * (1600 * (P2 : ℝ) ^ 2) := by
            have hid : 4 * ((P2 - 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (200 * (P2 : ℝ))) =
                1600 * ((P2 - 1 : ℕ) : ℝ) * (P2 : ℝ) * (r : ℝ) := by ring
            have ha1 : ((P2 - 1 : ℕ) : ℝ) * (P2 : ℝ) ≤ (P2 : ℝ) ^ 2 := by
              nlinarith only [hP2m1, show (0 : ℝ) ≤ P2 by positivity]
            have ha2 : ((P2 - 1 : ℕ) : ℝ) * (P2 : ℝ) * (r : ℝ) ≤ (P2 : ℝ) ^ 2 * (N : ℝ) :=
              mul_le_mul ha1 hrN (Nat.cast_nonneg r) (by positivity)
            linarith only [hid, ha2]
          have hdiv : 4 * ((P2 - 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (200 * (P2 : ℝ) / (Z : ℝ))) =
              (4 * ((P2 - 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (200 * (P2 : ℝ)))) / (Z : ℝ) := by ring
          rw [hdiv, div_le_iff₀ hZpos]
          have hZs : (N : ℝ) * (60000 * (P2 : ℝ) ^ 2) ≤ (Z : ℝ) := hZ_small
          have hnn : (0 : ℝ) ≤ (N : ℝ) * (P2 : ℝ) ^ 2 := by positivity
          linarith only [hnum, hZs, hnn]
        have hre : (4 * ((P2 - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
            (2 * (r : ℝ) * massCap) =
            (4 * ((P2 - 1 : ℕ) : ℝ) * (2 * (r : ℝ) * massCap)) *
              ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) := by ring
        have h3 := (h2.trans_eq hre).trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
        have h36 : (1 / 36 : ℝ) * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) =
            (X : ℝ) / (36 * (D.totient : ℝ) * Real.log (X : ℝ)) := by ring
        linarith only [h3, h36]
      have hBad_big : (∑ q ∈ QprevBig, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ)) + (T.card : ℝ) ≤
          (X : ℝ) / (36 * (D.totient : ℝ) * Real.log (X : ℝ)) := by
        have heach : ∀ q ∈ QprevBig, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ) ≤
            (P2 : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) + 1) := by
          intro q hq
          obtain ⟨hqP, hqgt4⟩ := mem_filter.mp hq
          obtain ⟨p0, hp0T, hqpf⟩ := mem_biUnion.mp hqP
          have hqpr := Nat.prime_of_mem_primeFactors hqpf
          have hqD : ¬ q ∣ D := ((hgood_prop p0 (hTsub hp0T)).2.2.2.2.1 q hqpf).2
          have hcop : D.Coprime q := (hqpr.coprime_iff_not_dvd.mpr hqD).symm
          let Rq := (range q).filter fun x => q ∣ geom x P2
          have hsub : Sall.filter (fun p => q ∣ geom p P2) ⊆
              Rq.biUnion fun x => (range (X + 1)).filter fun p =>
                Nat.mod p D = Nat.mod a D ∧ Nat.mod p q = Nat.mod x q := by
            intro p hp
            obtain ⟨hpAll, hdiv⟩ := mem_filter.mp hp
            obtain ⟨hpIoc, _, hpMod⟩ := mem_filter.mp hpAll
            have hpX := (mem_Ioc.mp hpIoc).2
            let x := Nat.mod p q
            have hxlt : x < q := Nat.mod_lt p hqpr.pos
            have hxmod : geom x P2 ≡ geom p P2 [MOD q] :=
              Nat.ModEq.sum fun i _ => (Nat.mod_modEq p q).pow i
            exact mem_biUnion.mpr ⟨x,
              mem_filter.mpr ⟨mem_range.mpr hxlt, (hxmod.dvd_iff (dvd_refl q)).mpr hdiv⟩,
              mem_filter.mpr ⟨mem_range.mpr (by omega), hpMod, (Nat.mod_eq_of_lt hxlt).symm⟩⟩
          have hnat : (Sall.filter fun p => q ∣ geom p P2).card ≤ (P2 - 1) * (X / (D * q) + 1) := by
            have h1 := (card_le_card hsub).trans (card_biUnion_le.trans
              (sum_le_sum fun x _ => residue_hits_card_le X D a q x hcop))
            rw [sum_const, smul_eq_mul] at h1
            exact h1.trans (Nat.mul_le_mul_right _ (geom_roots_mod_prime_card_le hqpr (by omega)))
          have hreal : ((Sall.filter fun p => q ∣ geom p P2).card : ℝ) ≤
              ((P2 - 1 : ℕ) : ℝ) * (((X / (D * q) : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
          have hdiv_le : ((X / (D * q) : ℕ) : ℝ) ≤ (X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) := by
            calc ((X / (D * q) : ℕ) : ℝ) ≤ (X : ℝ) / ((D * q : ℕ) : ℝ) := Nat.cast_div_le
              _ = (X : ℝ) / ((D : ℝ) * (q : ℝ)) := by push_cast; rfl
              _ ≤ (X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) := by
                  apply div_le_div_of_nonneg_left (by positivity)
                  · have : (0 : ℝ) < D := by exact_mod_cast hD
                    have : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
                    positivity
                  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hqgt4.le) (Nat.cast_nonneg D)
          have hP2m1 : ((P2 - 1 : ℕ) : ℝ) ≤ (P2 : ℝ) := by exact_mod_cast Nat.sub_le P2 1
          calc ((Sall.filter fun p => q ∣ geom p P2).card : ℝ)
              ≤ ((P2 - 1 : ℕ) : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) + 1) :=
                hreal.trans (mul_le_mul_of_nonneg_left (add_le_add_left hdiv_le 1) (Nat.cast_nonneg _))
            _ ≤ (P2 : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) + 1) :=
                mul_le_mul_of_nonneg_right hP2m1 (by positivity)
        have hsum_big : (∑ q ∈ QprevBig, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ)) ≤
            (QprevBig.card : ℝ) * ((P2 : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) + 1)) := by
          calc _ ≤ ∑ _q ∈ QprevBig, (P2 : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) + 1) :=
                sum_le_sum heach
            _ = _ := by rw [sum_const, nsmul_eq_mul]
        have h1le : (1 : ℝ) ≤ (X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) := by
          have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
          have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
          rw [one_le_div (by positivity)]
          have hXcast : (X : ℝ) = (R : ℝ) ^ 16 := by dsimp [X]; push_cast; rfl
          have hDR' : (D : ℝ) ≤ R := by exact_mod_cast hDR
          have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
          have hpow : (R : ℝ) ^ 5 ≤ (R : ℝ) ^ 16 := pow_le_pow_right₀ hR1 (by decide)
          have h5 : (D : ℝ) * (R : ℝ) ^ 4 ≤ (R : ℝ) ^ 5 := by
            have := mul_le_mul_of_nonneg_right hDR' (show (0 : ℝ) ≤ (R : ℝ) ^ 4 by positivity)
            linarith only [this, show (R : ℝ) * (R : ℝ) ^ 4 = (R : ℝ) ^ 5 by ring]
          rw [hXcast]; linarith only [h5, hpow]
        have hQcard_r : (QprevBig.card : ℝ) ≤ (N : ℝ) * (8 * (P2 : ℝ)) := by
          exact_mod_cast (hQbig_card.trans (Nat.mul_le_mul (by omega : r ≤ N) (by omega : 4 * (P2 + 1) ≤ 8 * P2)))
        have hTr : (T.card : ℝ) ≤ (N : ℝ) * (16 * (P2 : ℝ) ^ 2) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4)) := by
          rw [hTcard]
          have hrN : (r : ℝ) ≤ N := by exact_mod_cast (show r ≤ N by omega)
          have hP2_1 : (1 : ℝ) ≤ 16 * (P2 : ℝ) ^ 2 := by
            have : 1 ≤ 16 * P2 ^ 2 := by nlinarith
            exact_mod_cast this
          have h1 : (r : ℝ) ≤ (N : ℝ) * (16 * (P2 : ℝ) ^ 2) := by
            nlinarith only [hrN, hP2_1, Nat.cast_nonneg (α := ℝ) N]
          exact h1.trans (le_mul_of_one_le_right (by positivity) h1le)
        have hcomb : (∑ q ∈ QprevBig, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ)) + (T.card : ℝ) ≤
            (N : ℝ) * (32 * (P2 : ℝ) ^ 2) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4)) := by
          have h2 : (P2 : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) + 1) ≤
              2 * (P2 : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4)) := by
            nlinarith only [h1le, Nat.cast_nonneg (α := ℝ) P2]
          have h3 : (QprevBig.card : ℝ) * ((P2 : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4) + 1)) ≤
              (N : ℝ) * (8 * (P2 : ℝ)) * (2 * (P2 : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4))) :=
            mul_le_mul hQcard_r h2 (by positivity) (by positivity)
          have hid : (N : ℝ) * (8 * (P2 : ℝ)) * (2 * (P2 : ℝ) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4))) =
              (N : ℝ) * (16 * (P2 : ℝ) ^ 2) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4)) := by ring
          linarith only [hsum_big, h3, hid, hTr]
        have hphiD : (D.totient : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
        have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
        have hD_le : (X : ℝ) / (36 * (D : ℝ) * Real.log (X : ℝ)) ≤
            (X : ℝ) / (36 * (D.totient : ℝ) * Real.log (X : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hphiD, hlogXpos])
        have hfinal : (N : ℝ) * (32 * (P2 : ℝ) ^ 2) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4)) ≤
            (X : ℝ) / (36 * (D : ℝ) * Real.log (X : ℝ)) := by
          have hcoeff : (N : ℝ) * (32 * (P2 : ℝ) ^ 2) * (36 * Real.log (X : ℝ)) ≤ (R : ℝ) ^ 4 := by
            change (N : ℝ) * (1200 * (P2 : ℝ) ^ 2) * Real.log (X : ℝ) ≤ (R : ℝ) ^ 4 at hN_small
            have hnn : (0 : ℝ) ≤ (N : ℝ) * (P2 : ℝ) ^ 2 * Real.log (X : ℝ) := by positivity
            linarith only [hN_small, hnn]
          have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
          rw [le_div_iff₀ (by positivity)]
          have hre : (N : ℝ) * (32 * (P2 : ℝ) ^ 2) * ((X : ℝ) / ((D : ℝ) * (R : ℝ) ^ 4)) *
              (36 * (D : ℝ) * Real.log (X : ℝ)) =
              ((N : ℝ) * (32 * (P2 : ℝ) ^ 2) * (36 * Real.log (X : ℝ))) * ((X : ℝ) / (R : ℝ) ^ 4) := by
            field_simp
          rw [hre]
          have hmul := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ (X : ℝ) / (R : ℝ) ^ 4 by positivity)
          have hsimp : (R : ℝ) ^ 4 * ((X : ℝ) / (R : ℝ) ^ 4) = (X : ℝ) := by field_simp
          linarith only [hmul, hsimp]
        exact hcomb.trans (hfinal.trans hD_le)
      have hBad_card : (Bad.card : ℝ) ≤ (X : ℝ) / (18 * (D.totient : ℝ) * Real.log (X : ℝ)) := by
        have hpart : Qprev = QprevSmall ∪ QprevBig := by
          ext q
          simp only [QprevSmall, QprevBig, mem_union, mem_filter]
          constructor
          · intro hq
            by_cases hle : q ≤ R ^ 4
            · exact Or.inl ⟨hq, hle⟩
            · exact Or.inr ⟨hq, by omega⟩
          · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
        have hnat : Bad.card ≤ T.card +
            (∑ q ∈ QprevSmall, (Sall.filter fun p => q ∣ geom p P2).card) +
            (∑ q ∈ QprevBig, (Sall.filter fun p => q ∣ geom p P2).card) := by
          have h1 : Bad.card ≤ T.card + (Qprev.biUnion fun q => Sall.filter fun p => q ∣ geom p P2).card :=
            card_union_le _ _
          have h2 : (Qprev.biUnion fun q => Sall.filter fun p => q ∣ geom p P2).card ≤
              (QprevSmall.biUnion fun q => Sall.filter fun p => q ∣ geom p P2).card +
                (QprevBig.biUnion fun q => Sall.filter fun p => q ∣ geom p P2).card := by
            rw [hpart, union_biUnion]
            exact card_union_le _ _
          have h3 := card_biUnion_le (s := QprevSmall) (t := fun q => Sall.filter fun p => q ∣ geom p P2)
          have h4 := card_biUnion_le (s := QprevBig) (t := fun q => Sall.filter fun p => q ∣ geom p P2)
          omega
        have hreal : (Bad.card : ℝ) ≤ (T.card : ℝ) +
            (∑ q ∈ QprevSmall, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ)) +
            (∑ q ∈ QprevBig, ((Sall.filter fun p => q ∣ geom p P2).card : ℝ)) := by exact_mod_cast hnat
        have hid : (X : ℝ) / (36 * (D.totient : ℝ) * Real.log (X : ℝ)) +
            (X : ℝ) / (36 * (D.totient : ℝ) * Real.log (X : ℝ)) =
            (X : ℝ) / (18 * (D.totient : ℝ) * Real.log (X : ℝ)) := by ring
        linarith only [hreal, hBad_small, hBad_big, hid]
      have hAvail : (Sgood \ Bad).Nonempty := by
        apply Finset.card_pos.mp
        have hsub : Sgood ⊆ (Sgood \ Bad) ∪ Bad := fun p hp => by
          by_cases hb : p ∈ Bad
          · exact mem_union_right _ hb
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hp, hb⟩)
        have hreal : (Sgood.card : ℝ) ≤ ((Sgood \ Bad).card : ℝ) + (Bad.card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
        have hXpos : (0 : ℝ) < X := by
          have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
          exact_mod_cast (by omega : 0 < X)
        have hid : (X : ℝ) / (12 * (D.totient : ℝ) * Real.log (X : ℝ)) -
            (X : ℝ) / (18 * (D.totient : ℝ) * Real.log (X : ℝ)) =
            (X : ℝ) / (36 * (D.totient : ℝ) * Real.log (X : ℝ)) := by ring
        have hpos : (0 : ℝ) < (X : ℝ) / (36 * (D.totient : ℝ) * Real.log (X : ℝ)) := by positivity
        exact_mod_cast (show (0 : ℝ) < ((Sgood \ Bad).card : ℝ) by
          linarith only [hSgood_lb, hBad_card, hreal, hid, hpos])
      obtain ⟨pNew, hpNew⟩ := hAvail
      obtain ⟨hpGood, hpNotBad⟩ := mem_sdiff.mp hpNew
      have hpNotT : pNew ∉ T := fun h => hpNotBad (mem_union_left _ h)
      have hpAll : pNew ∈ Sall := hSgood_sub hpGood
      refine ⟨insert pNew T, insert_subset hpGood hTsub, by rw [card_insert_of_notMem hpNotT, hTcard], ?_⟩
      intro p₁ hp₁ p₂ hp₂ hne
      have hcop_new : ∀ p ∈ T, (geom pNew P2).Coprime (geom p P2) := by
        intro p hpT
        apply Nat.coprime_of_dvd
        intro q hqpr hq1 hq2
        have hqpf : q ∈ (geom p P2).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqpr, hq2, (geom_pos (by omega)).ne'⟩
        have hqPrev : q ∈ Qprev := mem_biUnion.mpr ⟨p, hpT, hqpf⟩
        exact hpNotBad (mem_union_right _ (mem_biUnion.mpr ⟨q, hqPrev, mem_filter.mpr ⟨hpAll, hq1⟩⟩))
      rcases mem_insert.mp hp₁ with rfl | hp₁T <;> rcases mem_insert.mp hp₂ with rfl | hp₂T
      · exact absurd rfl hne
      · exact hcop_new p₂ hp₂T
      · exact (hcop_new p₁ hp₁T).symm
      · exact hTcop p₁ hp₁T p₂ hp₂T hne
  obtain ⟨S, hSsub, hScard, hScop⟩ := hbuild N le_rfl
  exact ⟨S, hScard, fun p hp => hgood_prop p (hSsub hp), hScop⟩

end RepairShortBudget.Selection

namespace RepairShortBudget.Euler

open Finset RepairShortBudget.Geom RepairShortBudget.Analytic RepairShortBudget.Selection

private lemma geom_two_eq (x : ℕ) : geom x 2 = x + 1 := by
  simp [geom, Finset.sum_range_succ]
  omega

private lemma modEq_pred_of_dvd_succ {e m : ℕ} (hm : 2 ≤ m) (hdiv : m ∣ e + 1) :
    Nat.mod e m = Nat.mod (m - 1) m := by
  obtain ⟨k, hk⟩ := hdiv
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have he : e = (m - 1) + m * (k - 1) := by
    have : m * (k - 1) + m = m * k := by
      calc m * (k - 1) + m = m * (k - 1 + 1) := by ring
        _ = m * k := by rw [Nat.sub_add_cancel hk1]
    omega
  change Nat.mod e m = Nat.mod (m - 1) m
  have h1 : Nat.mod ((m - 1) + m * (k - 1)) m = Nat.mod (m - 1) m := Nat.add_mul_mod_self_left _ _ _
  rw [he]
  exact h1

private lemma pred_coprime_self {m : ℕ} (hm : 1 ≤ m) : (m - 1).Coprime m := by
  apply Nat.dvd_one.mp
  have h := Nat.dvd_sub (Nat.gcd_dvd_right (m - 1) m) (Nat.gcd_dvd_left (m - 1) m)
  rwa [show m - (m - 1) = 1 by omega] at h

private lemma prime_lt_pow_sixteen {R e : ℕ} (hR : 2 ≤ R) (he : e.Prime) (hle : e ≤ R ^ 16) :
    e < R ^ 16 := by
  refine lt_of_le_of_ne hle ?_
  intro hEq
  rw [hEq] at he
  have hfact : R ^ 16 = R * R ^ 15 := by ring
  rw [hfact] at he
  have h1 : R ≠ 1 := by omega
  have h2 : R ^ 15 ≠ 1 := by
    have : 2 ^ 15 ≤ R ^ 15 := Nat.pow_le_pow_left hR 15
    omega
  exact Nat.not_prime_mul h1 h2 he

private lemma cube_sieve_euler_bad_le {K D a m : ℕ}
    (hK : 10000 ≤ K) (hD : 0 < D) (hY : 2 < 2 ^ m) (hYR6 : 2 ^ m ≤ (K * D) ^ 6)
    (hcube_small : 24 * Real.log (((K * D) ^ 16 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ 2) :
    let R := K * D
    let X := R ^ 16
    (((range (X + 1)).filter fun e =>
        Nat.mod e D = Nat.mod a D ∧
          ∃ p ∈ Ioc (2 ^ m) (R ^ 6), p.Prime ∧ ¬ p ∣ D ∧ p ^ 3 ∣ geom e 2).card : ℝ) ≤
      (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) := by
  dsimp only
  let R := K * D
  let X := R ^ 16
  have hRK : K ≤ R := Nat.le_mul_of_pos_right K hD
  have hDR : D ≤ R := Nat.le_mul_of_pos_left D (by omega : 0 < K)
  have hR10k : 10000 ≤ R := hK.trans hRK
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hcube := ap_poly_cube_sieve (D := D) (a := a) (d := 2) (Y := 2 ^ m) (L := R ^ 6) (X := X)
    (by decide) hY hYR6
  have hphiD : (D.totient : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  have hterm1 : (X : ℝ) / (D : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2) ≤
      (X : ℝ) / (12 * (D : ℝ) * Real.log (X : ℝ)) := by
    have h2mpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ 2 := by positivity
    have h1 : (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) ^ 2 ≤ 1 / (12 * Real.log (X : ℝ)) := by
      rw [div_le_div_iff₀ h2mpos (by positivity)]
      change 24 * Real.log (X : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ 2 at hcube_small
      linarith only [hcube_small, hlogXpos]
    calc (X : ℝ) / (D : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2)
        ≤ (X : ℝ) / (D : ℝ) * (1 / (12 * Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (X : ℝ) / (12 * (D : ℝ) * Real.log (X : ℝ)) := by ring
  have hterm2 : ((R ^ 6 : ℕ) : ℝ) ≤ (X : ℝ) / (12 * (D : ℝ) * Real.log (X : ℝ)) := by
    have hlogX : Real.log (X : ℝ) ≤ 16 * (R : ℝ) := by
      have hcast : (X : ℝ) = (R : ℝ) ^ 16 := by dsimp [X]; push_cast; rfl
      rw [hcast, Real.log_pow]
      push_cast
      linarith [Real.log_le_self (show (0 : ℝ) ≤ R by positivity)]
    have hDR' : (D : ℝ) ≤ R := by exact_mod_cast hDR
    have hRreal : (10000 : ℝ) ≤ R := by exact_mod_cast hR10k
    have hcastX : (X : ℝ) = (R : ℝ) ^ 16 := by dsimp [X]; push_cast; rfl
    have hcastR6 : ((R ^ 6 : ℕ) : ℝ) = (R : ℝ) ^ 6 := by push_cast; rfl
    rw [le_div_iff₀ (by positivity), hcastR6]
    have ha1 : 12 * (D : ℝ) * Real.log (X : ℝ) ≤ 12 * (R : ℝ) * (16 * (R : ℝ)) :=
      mul_le_mul (by linarith only [hDR']) hlogX hlogXpos.le (by positivity)
    have h1 : (R : ℝ) ^ 6 * (12 * (D : ℝ) * Real.log (X : ℝ)) ≤
        (R : ℝ) ^ 6 * (12 * (R : ℝ) * (16 * (R : ℝ))) :=
      mul_le_mul_of_nonneg_left ha1 (by positivity)
    have hmid : (R : ℝ) ^ 6 * (12 * (R : ℝ) * (16 * (R : ℝ))) = 192 * (R : ℝ) ^ 8 := by ring
    have hpow : (R : ℝ) ^ 8 ≤ (R : ℝ) ^ 15 := pow_le_pow_right₀ (by linarith only [hRreal]) (by decide)
    have h16 : (R : ℝ) ^ 16 = (R : ℝ) * (R : ℝ) ^ 15 := by ring
    have hfin : 192 * (R : ℝ) ^ 8 ≤ (R : ℝ) ^ 16 := by
      nlinarith only [hRreal, hpow, h16, show (0 : ℝ) ≤ (R : ℝ) ^ 8 by positivity,
        show (0 : ℝ) ≤ (R : ℝ) ^ 15 by positivity]
    linarith only [h1, hmid, hfin, hcastX]
  have hD_le : (X : ℝ) / (6 * (D : ℝ) * Real.log (X : ℝ)) ≤
      (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphiD (by norm_num)) hlogXpos.le)
  have hid : (X : ℝ) / (12 * (D : ℝ) * Real.log (X : ℝ)) +
      (X : ℝ) / (12 * (D : ℝ) * Real.log (X : ℝ)) =
      (X : ℝ) / (6 * (D : ℝ) * Real.log (X : ℝ)) := by ring
  have h1 : (((2 - 1 : ℕ) : ℝ)) = 1 := by norm_num
  rw [h1, one_mul] at hcube
  have hsum : (X : ℝ) / (D : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2) + ((R ^ 6 : ℕ) : ℝ) ≤
      (X : ℝ) / (6 * (D : ℝ) * Real.log (X : ℝ)) := by
    linarith only [hterm1, hterm2, hid]
  exact hcube.trans (hsum.trans hD_le)

private lemma euler_rangeA_bound {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a c0 m q : ℕ} (hD : 0 < D) (ha : a.Coprime D)
    (hc0D : c0 ∣ D) (hc0a : c0 ∣ a + 1)
    (hAvoid : ∀ e : ℕ, e.Prime → e ≡ a [MOD D] →
      ∀ p ∈ ((e + 1) / c0).primeFactors, 2 ^ m < p ∧ ¬ p ∣ D)
    (hq : q.Prime) :
    let R := K * D
    let X := R ^ 16
    let Sall := (Ioc (Nat.sqrt X) X).filter fun e => e.Prime ∧ Nat.mod e D = Nat.mod a D
    ((Sall.filter fun e =>
        ∃ p ∈ ((e + 1) / c0).primeFactors, p ≤ R ^ 6 ∧ q ∣ geom p 3).card : ℝ) ≤
      16 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
        (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ)) := by
  classical
  dsimp only
  let R := K * D
  let X := R ^ 16
  let Sall := (Ioc (Nat.sqrt X) X).filter fun e => e.Prime ∧ Nat.mod e D = Nat.mod a D
  have hR10k : 10000 ≤ R := hK.trans (Nat.le_mul_of_pos_right K hD)
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  let roots := (range q).filter fun r => q ∣ geom r 3
  let Pset (r : ℕ) := (Ioc (2 ^ m) (R ^ 6)).filter fun p => p.Prime ∧ ¬ p ∣ D ∧ Nat.mod p q = r
  have hsub : Sall.filter (fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, p ≤ R ^ 6 ∧ q ∣ geom p 3) ⊆
      roots.biUnion fun r => (Pset r).biUnion fun p =>
        (Ioc (Nat.sqrt X) X).filter fun e =>
          e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p := by
    intro e he
    obtain ⟨heAll, p, hp_pf, hp_le, hqdiv⟩ := mem_filter.mp he
    obtain ⟨heIoc, hePr, heMod⟩ := mem_filter.mp heAll
    obtain ⟨hpm, hpD⟩ := hAvoid e hePr heMod p hp_pf
    have hpPr := Nat.prime_of_mem_primeFactors hp_pf
    have hpDivU := Nat.dvd_of_mem_primeFactors hp_pf
    have hc0e : c0 ∣ e + 1 := by
      have hmodc0 : e + 1 ≡ a + 1 [MOD c0] := (Nat.ModEq.of_dvd hc0D heMod).add_right 1
      exact (hmodc0.dvd_iff (dvd_refl c0)).mpr hc0a
    have hpDivE : p ∣ e + 1 := hpDivU.trans (Nat.div_dvd_of_dvd hc0e)
    let r := Nat.mod p q
    have hrlt : r < q := Nat.mod_lt p hq.pos
    have hrmod : geom r 3 ≡ geom p 3 [MOD q] :=
      Nat.ModEq.sum fun i _ => (Nat.mod_modEq p q).pow i
    refine mem_biUnion.mpr ⟨r,
      mem_filter.mpr ⟨mem_range.mpr hrlt, (hrmod.dvd_iff (dvd_refl q)).mpr hqdiv⟩, ?_⟩
    refine mem_biUnion.mpr ⟨p,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpm, hp_le⟩, hpPr, hpD, rfl⟩,
      mem_filter.mpr ⟨heIoc, hePr, heMod, modEq_pred_of_dvd_succ hpPr.two_le hpDivE⟩⟩
  have hcard : ((Sall.filter fun e =>
        ∃ p ∈ ((e + 1) / c0).primeFactors, p ≤ R ^ 6 ∧ q ∣ geom p 3).card : ℝ) ≤
      ∑ r ∈ roots, ∑ p ∈ Pset r,
        (((Ioc (Nat.sqrt X) X).filter fun e =>
            e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card : ℝ) := by
    have h1 : (Sall.filter fun e =>
          ∃ p ∈ ((e + 1) / c0).primeFactors, p ≤ R ^ 6 ∧ q ∣ geom p 3).card ≤
        ∑ r ∈ roots, ∑ p ∈ Pset r,
          ((Ioc (Nat.sqrt X) X).filter fun e =>
              e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card :=
      (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    exact_mod_cast h1
  have hper_r : ∀ r ∈ roots,
      (∑ p ∈ Pset r,
        (((Ioc (Nat.sqrt X) X).filter fun e =>
            e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card : ℝ)) ≤
        8 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
          (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ)) := by
    intro r _
    have heach : ∀ p ∈ Pset r,
        (((Ioc (Nat.sqrt X) X).filter fun e =>
            e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card : ℝ) ≤
          (8 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      obtain ⟨hpIoc, hpPr, hpD, _⟩ := mem_filter.mp hp
      have hp_le : p ≤ R ^ 6 := (mem_Ioc.mp hpIoc).2
      have hpcop : p.Coprime D := hpPr.coprime_iff_not_dvd.mpr hpD
      have hsubm := ap_prime_upper_submod hC hG hK hKC hD ha hpPr.pos hpcop
        (pred_coprime_self hpPr.one_lt.le) hp_le
      have hdiv := (le_div_iff₀ hlogXpos).mpr hsubm
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpPr.two_le
      have hptot : (p.totient : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hpPr, Nat.cast_sub hpPr.one_lt.le, Nat.cast_one]
      rw [hptot] at hdiv
      have h12 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 * ((1 : ℝ) / (p : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith only [hp2]) (by linarith only [hp2])]
        linarith only [hp2]
      have hre1 : 4 * (X : ℝ) / ((D.totient : ℝ) * ((p : ℝ) - 1)) / Real.log (X : ℝ) =
          (4 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * (1 / ((p : ℝ) - 1)) := by
        have hp1ne : (p : ℝ) - 1 ≠ 0 := by linarith only [hp2]
        field_simp [hphipos.ne', hp1ne, hlogXpos.ne']
      have h2 := mul_le_mul_of_nonneg_left h12
        (show (0 : ℝ) ≤ 4 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) by positivity)
      have hre2 : (4 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * (2 * ((1 : ℝ) / (p : ℝ))) =
          (8 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * ((1 : ℝ) / (p : ℝ)) := by ring
      linarith only [hdiv, hre1, h2, hre2]
    have hPsub : Pset r ⊆ (Ioc (2 ^ m) (R ^ 6)).filter fun p => Nat.mod p q = r := by
      intro p hp
      obtain ⟨h1, _, _, h2⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨h1, h2⟩
    have hharm : (∑ p ∈ Pset r, (1 : ℝ) / (p : ℝ)) ≤
        1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ) := by
      have h1 : (∑ p ∈ Pset r, (1 : ℝ) / (p : ℝ)) ≤
          ∑ p ∈ (Ioc (2 ^ m) (R ^ 6)).filter (fun p => Nat.mod p q = r), (1 : ℝ) / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)
      have h2 := ap_harmonic_sum (q := q) (r := r) (Y := 2 ^ m) (M := R ^ 6)
        hq.two_le (Nat.one_le_pow m 2 (by decide)) (one_le_pow₀ (by omega : 1 ≤ R))
      have hlog6 : Real.log ((R ^ 6 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
        apply Real.log_le_log
        · have : 1 ≤ R ^ 6 := one_le_pow₀ (by omega : 1 ≤ R)
          exact_mod_cast (show 0 < R ^ 6 by omega)
        · exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide : 6 ≤ 16)
      have hdiv : (Real.log ((R ^ 6 : ℕ) : ℝ) + 1) / (q : ℝ) ≤ (Real.log (X : ℝ) + 1) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hlog6]) (Nat.cast_nonneg q)
      linarith only [h1, h2, hdiv]
    calc _ ≤ ∑ p ∈ Pset r, (8 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * ((1 : ℝ) / (p : ℝ)) :=
          sum_le_sum heach
      _ = (8 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * ∑ p ∈ Pset r, (1 : ℝ) / (p : ℝ) :=
          (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hharm (by positivity)
  have hrcard : (roots.card : ℝ) ≤ 2 := by
    have := geom_roots_mod_prime_card_le hq (by decide : 1 ≤ 3)
    exact_mod_cast this
  have hsum := hcard.trans (sum_le_sum hper_r)
  rw [sum_const, nsmul_eq_mul] at hsum
  have hterm_nn : 0 ≤ 8 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
      (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hrcard hterm_nn
  linarith only [hsum, hmul,
    show (2 : ℝ) * (8 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
      (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ))) =
      16 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
        (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ)) by ring]

private lemma euler_rangeB_bound {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a c0 m q : ℕ} (hD : 0 < D) (ha : a.Coprime D)
    (hc0D : c0 ∣ D) (hc0a : c0 ∣ a + 1) (hm2 : 2 ≤ 2 ^ m)
    (hAvoid : ∀ e : ℕ, e.Prime → e ≡ a [MOD D] →
      ∀ p ∈ ((e + 1) / c0).primeFactors, 2 ^ m < p ∧ ¬ p ∣ D)
    (hq : q.Prime) (hqD : q ∣ D) (hqc0 : ¬ q ∣ c0)
    (hNoUnit : ∀ r : ℕ, q ∣ geom r 3 → ¬ (c0 * r ≡ a + 1 [MOD q])) :
    let R := K * D
    let X := R ^ 16
    let Sall := (Ioc (Nat.sqrt X) X).filter fun e => e.Prime ∧ Nat.mod e D = Nat.mod a D
    let Kphi := Real.exp (2 * (Real.log (X : ℝ) / Real.log (((2 ^ m : ℕ) : ℝ))) / ((2 ^ m : ℕ) : ℝ))
    ((Sall.filter fun e =>
        ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 10 < p ∧ q ∣ geom p 3).card : ℝ) ≤
      8 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
        (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ)) := by
  classical
  dsimp only
  let R := K * D
  let X := R ^ 16
  let Sall := (Ioc (Nat.sqrt X) X).filter fun e => e.Prime ∧ Nat.mod e D = Nat.mod a D
  let Kphi := Real.exp (2 * (Real.log (X : ℝ) / Real.log (((2 ^ m : ℕ) : ℝ))) / ((2 ^ m : ℕ) : ℝ))
  have hR10k : 10000 ≤ R := hK.trans (Nat.le_mul_of_pos_right K hD)
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  let : Fact q.Prime := ⟨hq⟩
  let roots := (range q).filter fun r => q ∣ geom r 3
  let targetRes (r : ℕ) : ℕ :=
    ((((a + 1 : ℕ) : ZMod q) * ((c0 : ZMod q) * (r : ZMod q))⁻¹).val)
  let Mset (r : ℕ) := (Ioc (2 ^ m) (R ^ 6)).filter fun m' =>
    m'.Coprime D ∧ (∀ ℓ ∈ m'.primeFactors, 2 ^ m < ℓ) ∧ Nat.mod m' q = targetRes r
  have hsub : Sall.filter (fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 10 < p ∧ q ∣ geom p 3) ⊆
      roots.biUnion fun r => (Mset r).biUnion fun m' =>
        (Ioc (Nat.sqrt X) X).filter fun e =>
          e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e m' = Nat.mod (m' - 1) m' := by
    intro e he
    obtain ⟨heAll, p, hp_pf, hp_gt, hqdiv⟩ := mem_filter.mp he
    obtain ⟨heIoc, hePr, heMod⟩ := mem_filter.mp heAll
    have heLe : e ≤ X := (mem_Ioc.mp heIoc).2
    have heLt : e < X := prime_lt_pow_sixteen (by omega) hePr heLe
    have hc0e : c0 ∣ e + 1 := by
      have hmodc0 : e + 1 ≡ a + 1 [MOD c0] := (Nat.ModEq.of_dvd hc0D heMod).add_right 1
      exact (hmodc0.dvd_iff (dvd_refl c0)).mpr hc0a
    let u := (e + 1) / c0
    have hcu : c0 * u = e + 1 := Nat.mul_div_cancel' hc0e
    have hpDivU : p ∣ u := Nat.dvd_of_mem_primeFactors hp_pf
    let m' := u / p
    have hpm' : p * m' = u := Nat.mul_div_cancel' hpDivU
    have hm'ne0 : m' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpm'
      rw [← hpm', mul_zero] at hcu
      omega
    have hm'ne1 : m' ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hpm'
      have hcp : c0 * p = e + 1 := by rw [hpm']; exact hcu
      have hmodq : c0 * p ≡ a + 1 [MOD q] := by
        rw [hcp]
        exact (Nat.ModEq.of_dvd hqD heMod).add_right 1
      exact hNoUnit p hqdiv hmodq
    have hm'ge2 : 2 ≤ m' := by
      have hm'pos : 0 < m' := Nat.pos_of_ne_zero hm'ne0
      omega
    have hm'divU : m' ∣ u := ⟨p, by rw [mul_comm, hpm']⟩
    have hm'divE : m' ∣ e + 1 := hm'divU.trans (Nat.div_dvd_of_dvd hc0e)
    have hm'rough : ∀ ℓ ∈ m'.primeFactors, 2 ^ m < ℓ ∧ ¬ ℓ ∣ D := by
      intro ℓ hℓ
      have hℓu : ℓ ∈ u.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hℓ, (Nat.dvd_of_mem_primeFactors hℓ).trans hm'divU,
          by intro hu0; rw [hu0, mul_zero] at hcu; omega⟩
      exact hAvoid e hePr heMod ℓ hℓu
    have hm'gt : 2 ^ m < m' := by
      obtain ⟨ℓ, hℓpr, hℓdiv⟩ := Nat.exists_prime_and_dvd (by omega : m' ≠ 1)
      have hℓpf : ℓ ∈ m'.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓpr, hℓdiv, hm'ne0⟩
      exact (hm'rough ℓ hℓpf).1.trans_le (Nat.le_of_dvd (by omega) hℓdiv)
    have hm'le : m' ≤ R ^ 6 := by
      have hu_le : u ≤ X := (Nat.div_le_self (e + 1) c0).trans (by omega : e + 1 ≤ X)
      have hmul : R ^ 10 * m' < R ^ 10 * R ^ 6 := by
        calc R ^ 10 * m' < p * m' := Nat.mul_lt_mul_of_pos_right hp_gt (by omega)
          _ = u := hpm'
          _ ≤ R ^ 16 := hu_le
          _ = R ^ 10 * R ^ 6 := by ring
      exact (Nat.lt_of_mul_lt_mul_left hmul).le
    have hm'cop : m'.Coprime D := by
      apply Nat.coprime_of_dvd
      intro ℓ hℓpr hℓm hℓD
      exact (hm'rough ℓ (Nat.mem_primeFactors.mpr ⟨hℓpr, hℓm, hm'ne0⟩)).2 hℓD
    let r := Nat.mod p q
    have hrlt : r < q := Nat.mod_lt p hq.pos
    have hrmod : geom r 3 ≡ geom p 3 [MOD q] :=
      Nat.ModEq.sum fun i _ => (Nat.mod_modEq p q).pow i
    have hrdiv : q ∣ geom r 3 := (hrmod.dvd_iff (dvd_refl q)).mpr hqdiv
    have hrne0 : r ≠ 0 := by
      intro h0
      rw [h0] at hrdiv
      have : geom 0 3 = 1 := by simp [geom, Finset.sum_range_succ]
      rw [this] at hrdiv
      exact hq.not_dvd_one hrdiv
    have hrcast_ne : (r : ZMod q) ≠ 0 := by
      intro h0
      have hqr : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp h0
      have := Nat.le_of_dvd (by omega : 0 < r) hqr
      omega
    have hc0cast_ne : (c0 : ZMod q) ≠ 0 := by
      intro h0
      exact hqc0 ((ZMod.natCast_eq_zero_iff c0 q).mp h0)
    have hmod_res : Nat.mod m' q = targetRes r := by
      have h1 : c0 * p * m' ≡ a + 1 [MOD q] := by
        have heq : c0 * p * m' = e + 1 := by rw [mul_assoc, hpm', hcu]
        rw [heq]
        exact (Nat.ModEq.of_dvd hqD heMod).add_right 1
      have hz1 : ((c0 * p * m' : ℕ) : ZMod q) = ((a + 1 : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff _ _ q).mpr h1
      have hpr : (p : ZMod q) = (r : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff p r q).mpr (Nat.mod_modEq p q).symm
      have hz2 : ((c0 : ZMod q) * (r : ZMod q)) * (m' : ZMod q) = ((a + 1 : ℕ) : ZMod q) := by
        simpa only [Nat.cast_mul, hpr] using hz1
      have hprod_ne : (c0 : ZMod q) * (r : ZMod q) ≠ 0 := mul_ne_zero hc0cast_ne hrcast_ne
      have hz3 : (m' : ZMod q) = ((a + 1 : ℕ) : ZMod q) * ((c0 : ZMod q) * (r : ZMod q))⁻¹ := by
        calc (m' : ZMod q)
            = (((c0 : ZMod q) * (r : ZMod q)) * (m' : ZMod q)) * ((c0 : ZMod q) * (r : ZMod q))⁻¹ := by
                rw [mul_comm ((c0 : ZMod q) * (r : ZMod q)), mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]
          _ = ((a + 1 : ℕ) : ZMod q) * ((c0 : ZMod q) * (r : ZMod q))⁻¹ := by rw [hz2]
      have hval := congrArg ZMod.val hz3
      rw [ZMod.val_natCast] at hval
      exact hval
    refine mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr hrlt, hrdiv⟩, ?_⟩
    refine mem_biUnion.mpr ⟨m',
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm'gt, hm'le⟩, hm'cop, fun ℓ hℓ => (hm'rough ℓ hℓ).1, hmod_res⟩,
      mem_filter.mpr ⟨heIoc, hePr, heMod, modEq_pred_of_dvd_succ hm'ge2 hm'divE⟩⟩
  have hcard : ((Sall.filter fun e =>
        ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 10 < p ∧ q ∣ geom p 3).card : ℝ) ≤
      ∑ r ∈ roots, ∑ m' ∈ Mset r,
        (((Ioc (Nat.sqrt X) X).filter fun e =>
            e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e m' = Nat.mod (m' - 1) m').card : ℝ) := by
    have h1 : (Sall.filter fun e =>
          ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 10 < p ∧ q ∣ geom p 3).card ≤
        ∑ r ∈ roots, ∑ m' ∈ Mset r,
          ((Ioc (Nat.sqrt X) X).filter fun e =>
              e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e m' = Nat.mod (m' - 1) m').card :=
      (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    exact_mod_cast h1
  have hper_r : ∀ r ∈ roots,
      (∑ m' ∈ Mset r,
        (((Ioc (Nat.sqrt X) X).filter fun e =>
            e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e m' = Nat.mod (m' - 1) m').card : ℝ)) ≤
        4 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
          (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ)) := by
    intro r _
    have heach : ∀ m' ∈ Mset r,
        (((Ioc (Nat.sqrt X) X).filter fun e =>
            e.Prime ∧ Nat.mod e D = Nat.mod a D ∧ Nat.mod e m' = Nat.mod (m' - 1) m').card : ℝ) ≤
          (4 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * ((1 : ℝ) / (m' : ℝ)) := by
      intro m' hm'
      obtain ⟨hm'Ioc, hm'cop, hm'rough, _⟩ := mem_filter.mp hm'
      obtain ⟨hm'gt, hm'le⟩ := mem_Ioc.mp hm'Ioc
      have hm'pos : 0 < m' := by omega
      have hsubm := ap_prime_upper_submod hC hG hK hKC hD ha hm'pos hm'cop
        (pred_coprime_self hm'pos) hm'le
      have hdiv := (le_div_iff₀ hlogXpos).mpr hsubm
      have hm'leX : m' ≤ X := hm'le.trans (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide : 6 ≤ 16))
      have hrat := rough_totient_ratio hm'pos hm2 hm'leX hm'rough
      have hm'tot_pos : (0 : ℝ) < m'.totient := by exact_mod_cast Nat.totient_pos.mpr hm'pos
      have hm'pos_r : (0 : ℝ) < m' := by exact_mod_cast hm'pos
      have hinv : (1 : ℝ) / (m'.totient : ℝ) ≤ Kphi * ((1 : ℝ) / (m' : ℝ)) := by
        have h1 : (1 : ℝ) / (m'.totient : ℝ) = ((m' : ℝ) / (m'.totient : ℝ)) * ((1 : ℝ) / (m' : ℝ)) := by
          field_simp [hm'pos_r.ne', hm'tot_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_right hrat (by positivity)
      have hre1 : 4 * (X : ℝ) / ((D.totient : ℝ) * (m'.totient : ℝ)) / Real.log (X : ℝ) =
          (4 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * (1 / (m'.totient : ℝ)) := by
        field_simp [hphipos.ne', hm'tot_pos.ne', hlogXpos.ne']
      have h2 := mul_le_mul_of_nonneg_left hinv
        (show (0 : ℝ) ≤ 4 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) by positivity)
      have hre2 : (4 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * (Kphi * ((1 : ℝ) / (m' : ℝ))) =
          (4 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * ((1 : ℝ) / (m' : ℝ)) := by ring
      linarith only [hdiv, hre1, h2, hre2]
    have hMsub : Mset r ⊆ (Ioc (2 ^ m) (R ^ 6)).filter fun m' => Nat.mod m' q = targetRes r := by
      intro m' hm'
      obtain ⟨h1, _, _, h2⟩ := mem_filter.mp hm'
      exact mem_filter.mpr ⟨h1, h2⟩
    have hharm : (∑ m' ∈ Mset r, (1 : ℝ) / (m' : ℝ)) ≤
        1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ) := by
      have h1 : (∑ m' ∈ Mset r, (1 : ℝ) / (m' : ℝ)) ≤
          ∑ m' ∈ (Ioc (2 ^ m) (R ^ 6)).filter (fun m' => Nat.mod m' q = targetRes r), (1 : ℝ) / (m' : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => by positivity)
      have h2 := ap_harmonic_sum (q := q) (r := targetRes r) (Y := 2 ^ m) (M := R ^ 6)
        hq.two_le (Nat.one_le_pow m 2 (by decide)) (one_le_pow₀ (by omega : 1 ≤ R))
      have hlog6 : Real.log ((R ^ 6 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
        apply Real.log_le_log
        · have : 1 ≤ R ^ 6 := one_le_pow₀ (by omega : 1 ≤ R)
          exact_mod_cast (show 0 < R ^ 6 by omega)
        · exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide : 6 ≤ 16)
      have hdiv : (Real.log ((R ^ 6 : ℕ) : ℝ) + 1) / (q : ℝ) ≤ (Real.log (X : ℝ) + 1) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hlog6]) (Nat.cast_nonneg q)
      linarith only [h1, h2, hdiv]
    calc _ ≤ ∑ m' ∈ Mset r,
            (4 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) * ((1 : ℝ) / (m' : ℝ)) :=
          sum_le_sum heach
      _ = (4 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
            ∑ m' ∈ Mset r, (1 : ℝ) / (m' : ℝ) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hharm (by positivity)
  have hrcard : (roots.card : ℝ) ≤ 2 := by
    have := geom_roots_mod_prime_card_le hq (by decide : 1 ≤ 3)
    exact_mod_cast this
  have hsum := hcard.trans (sum_le_sum hper_r)
  rw [sum_const, nsmul_eq_mul] at hsum
  have hterm_nn : 0 ≤ 4 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
      (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hrcard hterm_nn
  linarith only [hsum, hmul,
    show (2 : ℝ) * (4 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
      (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ))) =
      8 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
        (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ)) by ring]

private lemma euler_rangeC_bound {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a c0 m q : ℕ} (hD : 0 < D) (hc0D : c0 ∣ D) (hc0a : c0 ∣ a + 1)
    (hAvoid : ∀ e : ℕ, e.Prime → e ≡ a [MOD D] →
      ∀ p ∈ ((e + 1) / c0).primeFactors, 2 ^ m < p ∧ ¬ p ∣ D)
    (hq : q.Prime) (hqD : q ∣ D) :
    let R := K * D
    let X := R ^ 16
    let Sall := (Ioc (Nat.sqrt X) X).filter fun e => e.Prime ∧ Nat.mod e D = Nat.mod a D
    ((Sall.filter fun e =>
        ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 6 < p ∧ p ≤ R ^ 10 ∧ q ∣ geom p 3).card : ℝ) ≤
      128 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) * (Real.log (X : ℝ) / (q : ℝ)) := by
  classical
  dsimp only
  let R := K * D
  let X := R ^ 16
  let Sall := (Ioc (Nat.sqrt X) X).filter fun e => e.Prime ∧ Nat.mod e D = Nat.mod a D
  have hRK : K ≤ R := Nat.le_mul_of_pos_right K hD
  have hDR : D ≤ R := Nat.le_mul_of_pos_left D (by omega : 0 < K)
  have hR10k : 10000 ≤ R := hK.trans hRK
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  let roots := (range q).filter fun r => q ∣ geom r 3
  let Pset (r : ℕ) := (Ioc (R ^ 6) (R ^ 10)).filter fun p => p.Prime ∧ ¬ p ∣ D ∧ Nat.mod p q = Nat.mod r q
  have hsub : Sall.filter (fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 6 < p ∧ p ≤ R ^ 10 ∧ q ∣ geom p 3) ⊆
      roots.biUnion fun r => (Pset r).biUnion fun p =>
        (range (X + 1)).filter fun e => Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p := by
    intro e he
    obtain ⟨heAll, p, hp_pf, hp_gt, hp_le, hqdiv⟩ := mem_filter.mp he
    obtain ⟨heIoc, hePr, heMod⟩ := mem_filter.mp heAll
    have heX := (mem_Ioc.mp heIoc).2
    have hpD := (hAvoid e hePr heMod p hp_pf).2
    have hpPr := Nat.prime_of_mem_primeFactors hp_pf
    have hc0e : c0 ∣ e + 1 := by
      have hmodc0 : e + 1 ≡ a + 1 [MOD c0] := (Nat.ModEq.of_dvd hc0D heMod).add_right 1
      exact (hmodc0.dvd_iff (dvd_refl c0)).mpr hc0a
    have hpDivE : p ∣ e + 1 := (Nat.dvd_of_mem_primeFactors hp_pf).trans (Nat.div_dvd_of_dvd hc0e)
    let r := Nat.mod p q
    have hrlt : r < q := Nat.mod_lt p hq.pos
    have hrmod : geom r 3 ≡ geom p 3 [MOD q] :=
      Nat.ModEq.sum fun i _ => (Nat.mod_modEq p q).pow i
    refine mem_biUnion.mpr ⟨r,
      mem_filter.mpr ⟨mem_range.mpr hrlt, (hrmod.dvd_iff (dvd_refl q)).mpr hqdiv⟩, ?_⟩
    refine mem_biUnion.mpr ⟨p,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gt, hp_le⟩, hpPr, hpD, (Nat.mod_eq_of_lt hrlt).symm⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), heMod, modEq_pred_of_dvd_succ hpPr.two_le hpDivE⟩⟩
  have hcard : ((Sall.filter fun e =>
        ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 6 < p ∧ p ≤ R ^ 10 ∧ q ∣ geom p 3).card : ℝ) ≤
      ∑ r ∈ roots, ∑ p ∈ Pset r,
        (((range (X + 1)).filter fun e =>
            Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card : ℝ) := by
    have h1 : (Sall.filter fun e =>
          ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 6 < p ∧ p ≤ R ^ 10 ∧ q ∣ geom p 3).card ≤
        ∑ r ∈ roots, ∑ p ∈ Pset r,
          ((range (X + 1)).filter fun e =>
              Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card :=
      (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    exact_mod_cast h1
  have hper_r : ∀ r ∈ roots,
      (∑ p ∈ Pset r,
        (((range (X + 1)).filter fun e =>
            Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card : ℝ)) ≤
        64 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) * (Real.log (X : ℝ) / (q : ℝ)) := by
    intro r hr
    obtain ⟨hrlt, hrdiv⟩ := mem_filter.mp hr
    have hrne0 : r ≠ 0 := by
      intro h0
      rw [h0] at hrdiv
      have : geom 0 3 = 1 := by simp [geom, Finset.sum_range_succ]
      rw [this] at hrdiv
      exact hq.not_dvd_one hrdiv
    have hrcop : r.Coprime q := by
      apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      intro hqr
      have := Nat.le_of_dvd (by omega : 0 < r) hqr
      have := mem_range.mp hrlt
      omega
    have heach : ∀ p ∈ Pset r,
        (((range (X + 1)).filter fun e =>
            Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card : ℝ) ≤
          (2 * ((X : ℝ) / (D : ℝ))) * ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      obtain ⟨hpIoc, hpPr, hpD, _⟩ := mem_filter.mp hp
      have hp_le : p ≤ R ^ 10 := (mem_Ioc.mp hpIoc).2
      have hcop : D.Coprime p := (hpPr.coprime_iff_not_dvd.mpr hpD).symm
      have hres := residue_hits_card_le X D a p (p - 1) hcop
      have hreal : (((range (X + 1)).filter fun e =>
          Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card : ℝ) ≤
          ((X / (D * p) : ℕ) : ℝ) + 1 := by exact_mod_cast hres
      have hdiv_le : ((X / (D * p) : ℕ) : ℝ) ≤ (X : ℝ) / ((D : ℝ) * (p : ℝ)) := by
        have := Nat.cast_div_le (α := ℝ) (m := X) (n := D * p)
        simpa [Nat.cast_mul] using this
      have hDp_le : D * p ≤ X := by
        calc D * p ≤ R * R ^ 10 := Nat.mul_le_mul hDR hp_le
          _ = R ^ 11 := by ring
          _ ≤ R ^ 16 := Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide)
      have h1le : (1 : ℝ) ≤ (X : ℝ) / ((D : ℝ) * (p : ℝ)) := by
        have hppos : (0 : ℝ) < p := by exact_mod_cast hpPr.pos
        rw [one_le_div (by positivity)]
        exact_mod_cast hDp_le
      have hre : (2 * ((X : ℝ) / (D : ℝ))) * ((1 : ℝ) / (p : ℝ)) =
          2 * ((X : ℝ) / ((D : ℝ) * (p : ℝ))) := by ring
      linarith only [hreal, hdiv_le, h1le, hre]
    have hPsub : Pset r ⊆ (Ioc (R ^ 6) (R ^ 10)).filter fun p => p.Prime ∧ Nat.mod p q = Nat.mod r q := by
      intro p hp
      obtain ⟨h1, h2, _, h3⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨h1, h2, h3⟩
    have hqR : q ≤ R := (Nat.le_of_dvd hD hqD).trans hDR
    have hrec : (∑ p ∈ Pset r, (1 : ℝ) / (p : ℝ)) ≤ 32 / (q : ℝ) := by
      have h1 := (sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity).trans
        (dyadic_ap_prime_recip_sum hC hG hK hKC hq hrcop hRK hqR)
      have hqtot : (q.totient : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.totient_prime hq, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
      rw [hqtot] at h1
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      have h12 : 16 / ((q : ℝ) - 1) ≤ 32 / (q : ℝ) := by
        rw [div_le_div_iff₀ (by linarith only [hq2]) (by linarith only [hq2])]
        linarith only [hq2]
      linarith only [h1, h12]
    have hsum_p : (∑ p ∈ Pset r,
        (((range (X + 1)).filter fun e =>
            Nat.mod e D = Nat.mod a D ∧ Nat.mod e p = Nat.mod (p - 1) p).card : ℝ)) ≤
        (2 * ((X : ℝ) / (D : ℝ))) * (32 / (q : ℝ)) := by
      calc _ ≤ ∑ p ∈ Pset r, (2 * ((X : ℝ) / (D : ℝ))) * ((1 : ℝ) / (p : ℝ)) := sum_le_sum heach
        _ = (2 * ((X : ℝ) / (D : ℝ))) * ∑ p ∈ Pset r, (1 : ℝ) / (p : ℝ) := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
    have hphiD : (D.totient : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
    have hXD : (X : ℝ) / (D : ℝ) ≤ (X : ℝ) / (D.totient : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hphipos hphiD
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hre1 : (2 * ((X : ℝ) / (D.totient : ℝ))) * (32 / (q : ℝ)) =
        64 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) * (Real.log (X : ℝ) / (q : ℝ)) := by
      field_simp [hphipos.ne', hlogXpos.ne', hqpos.ne']
      ring
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXD (by norm_num : (0 : ℝ) ≤ 2))
      (show (0 : ℝ) ≤ 32 / (q : ℝ) by positivity)
    linarith only [hsum_p, hmul, hre1]
  have hrcard : (roots.card : ℝ) ≤ 2 := by
    have := geom_roots_mod_prime_card_le hq (by decide : 1 ≤ 3)
    exact_mod_cast this
  have hsum := hcard.trans (sum_le_sum hper_r)
  rw [sum_const, nsmul_eq_mul] at hsum
  have hterm_nn : 0 ≤ 64 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
      (Real.log (X : ℝ) / (q : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hrcard hterm_nn
  linarith only [hsum, hmul,
    show (2 : ℝ) * (64 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) *
      (Real.log (X : ℝ) / (q : ℝ))) =
      128 * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))) * (Real.log (X : ℝ) / (q : ℝ)) by ring]

def hasHit3 (u q : ℕ) : Bool :=
  decide (0 < (u.primeFactors.filter fun p => q ∣ geom p 3).card)

lemma hasHit3_eq_true {u q : ℕ} :
    hasHit3 u q = true ↔ ∃ p ∈ u.primeFactors, q ∣ geom p 3 := by
  simp only [hasHit3, decide_eq_true_eq, Finset.card_pos, Finset.Nonempty, mem_filter]

theorem select_Euler_good {C : ℝ} {K : ℕ} (hC : 0 < C) (hG : GrhBound C)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C + 1) ^ 2 ≤ K)
    {D a c0 m M : ℕ} {Qset : Finset ℕ}
    (hD : 0 < D) (ha : a.Coprime D) (hc0D : c0 ∣ D) (hc0a : c0 ∣ a + 1)
    (hm : K ^ 6 ≤ 2 ^ m) (hYR4 : 2 ^ m ≤ (K * D) ^ 4) (hmM : m ≤ M) (hR4M : (K * D) ^ 4 ≤ 2 ^ M)
    (hcube_small : 24 * Real.log (((K * D) ^ 16 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ 2)
    (hAvoid : ∀ e : ℕ, e.Prime → e ≡ a [MOD D] →
      ∀ p ∈ ((e + 1) / c0).primeFactors, 2 ^ m < p ∧ ¬ p ∣ D)
    (hQ : ∀ q ∈ Qset, q.Prime ∧ q ∣ D ∧ ¬ q ∣ c0 ∧
      ∀ r : ℕ, q ∣ geom r 3 → ¬ (c0 * r ≡ a + 1 [MOD q])) :
    let R := K * D
    let X := R ^ 16
    let Kphi := Real.exp (2 * (Real.log (X : ℝ) / Real.log (((2 ^ m : ℕ) : ℝ))) / ((2 ^ m : ℕ) : ℝ))
    ∃ e : ℕ, e.Prime ∧ Nat.sqrt X < e ∧ e ≤ X ∧ e ≡ a [MOD D] ∧
      (∀ p ∈ ((e + 1) / c0).primeFactors, ((e + 1) / c0).factorization p < 3) ∧
      ((((e + 1) / c0).primeFactors.card : ℝ) +
        ((Qset.filter fun q => hasHit3 ((e + 1) / c0) q = true).card : ℝ)) ≤
        12 + 144 * (Real.log ((M : ℝ) / (m : ℝ)) + 1) +
          912 * Kphi *
            ((Qset.card : ℝ) / ((2 ^ m : ℕ) : ℝ) +
              (Real.log (X : ℝ) + 1) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ)) := by
  dsimp only
  let R := K * D
  let X := R ^ 16
  let Kphi := Real.exp (2 * (Real.log (X : ℝ) / Real.log (((2 ^ m : ℕ) : ℝ))) / ((2 ^ m : ℕ) : ℝ))
  have hR10k : 10000 ≤ R := hK.trans (Nat.le_mul_of_pos_right K hD)
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
    exact_mod_cast (by omega : 1 < X)
  have hphipos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  have hY2 : 2 < 2 ^ m := by
    have : 10000 ^ 6 ≤ 2 ^ m := (Nat.pow_le_pow_left hK 6).trans hm
    omega
  have hYR6 : 2 ^ m ≤ R ^ 6 := hYR4.trans (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide : 4 ≤ 6))
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hY2
    omega
  let Sall := (Ioc (Nat.sqrt X) X).filter fun e => e.Prime ∧ Nat.mod e D = Nat.mod a D
  let Sbad := (range (X + 1)).filter fun e =>
    Nat.mod e D = Nat.mod a D ∧
      ∃ p ∈ Ioc (2 ^ m) (R ^ 6), p.Prime ∧ ¬ p ∣ D ∧ p ^ 3 ∣ geom e 2
  let Sgood := Sall \ Sbad
  have hSall_lb : (X : ℝ) / (3 * (D.totient : ℝ) * Real.log (X : ℝ)) ≤ (Sall.card : ℝ) := by
    have hlow := ap_prime_lower_high hC hG hK hKC hD ha
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (D.totient : ℝ))).mp hlow
    have h2 : (Sall.card : ℝ) * (3 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        (Sall.card : ℝ) * Real.log (X : ℝ) * (3 * (D.totient : ℝ)) := by ring
    linarith only [h1, h2]
  have hbad_le : (Sbad.card : ℝ) ≤ (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) :=
    cube_sieve_euler_bad_le hK hD hY2 hYR6 hcube_small
  have hSgood_lb : (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) ≤ (Sgood.card : ℝ) := by
    have hsub : Sall ⊆ Sgood ∪ Sbad := fun e he => by
      by_cases hb : e ∈ Sbad
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he, hb⟩)
    have hcsr : (Sall.card : ℝ) ≤ (Sgood.card : ℝ) + (Sbad.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hid : (X : ℝ) / (3 * (D.totient : ℝ) * Real.log (X : ℝ)) -
        (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) =
        (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) := by ring
    linarith only [hSall_lb, hbad_le, hcsr, hid]
  have hSgood_ne : Sgood.Nonempty := by
    apply Finset.card_pos.mp
    have hXpos : (0 : ℝ) < X := by
      have : 10000 ^ 16 ≤ X := Nat.pow_le_pow_left hR10k 16
      exact_mod_cast (by omega : 0 < X)
    have hpos : (0 : ℝ) < (X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ)) := by positivity
    exact_mod_cast (lt_of_lt_of_le hpos hSgood_lb)
  have hM_le : (X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)) ≤ 6 * (Sgood.card : ℝ) := by
    have hid : (X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)) =
        6 * ((X : ℝ) / (6 * (D.totient : ℝ) * Real.log (X : ℝ))) := by ring
    linarith only [hSgood_lb, hid]
  have h2R : 2 ≤ R ^ 16 := by
    have : 10000 ^ 16 ≤ R ^ 16 := Nat.pow_le_pow_left hR10k 16
    omega
  have homg_raw := avg_omega_geom_bound (S := Sgood) hC hG hK hKC hD ha (by decide : 1 ≤ 2)
    hm hmM hR4M h2R sdiff_subset
  have homg_u : (∑ e ∈ Sgood, (((e + 1) / c0).primeFactors.card : ℝ)) ≤
      (Sgood.card : ℝ) * (12 + 144 * (Real.log ((M : ℝ) / (m : ℝ)) + 1)) := by
    have hle_each : ∀ e ∈ Sgood, (((e + 1) / c0).primeFactors.card : ℝ) ≤
        (((geom e 2).primeFactors.filter fun p => 2 ^ m < p ∧ ¬ p ∣ D).card : ℝ) := by
      intro e he
      have heAll : e ∈ Sall := (mem_sdiff.mp he).1
      obtain ⟨_, hePr, heMod⟩ := mem_filter.mp heAll
      have hc0e : c0 ∣ e + 1 := by
        have hmodc0 : e + 1 ≡ a + 1 [MOD c0] := (Nat.ModEq.of_dvd hc0D heMod).add_right 1
        exact (hmodc0.dvd_iff (dvd_refl c0)).mpr hc0a
      have hsub : ((e + 1) / c0).primeFactors ⊆
          (geom e 2).primeFactors.filter fun p => 2 ^ m < p ∧ ¬ p ∣ D := by
        intro p hp
        obtain ⟨hpm, hpD⟩ := hAvoid e hePr heMod p hp
        refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩, hpm, hpD⟩
        · rw [geom_two_eq]
          exact (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hc0e)
        · rw [geom_two_eq]; omega
      exact_mod_cast card_le_card hsub
    have hlog_nonneg : 0 ≤ Real.log ((M : ℝ) / (m : ℝ)) + 1 := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) / (m : ℝ) := (one_le_div (by exact_mod_cast hmpos)).mpr (by exact_mod_cast hmM)
      linarith only [Real.log_nonneg h1]
    have h1 := (sum_le_sum hle_each).trans homg_raw
    have hc1 : (4 * ((2 + 1 : ℕ) : ℝ)) = 12 := by norm_num
    have hc2 : (24 * ((2 - 1 : ℕ) : ℝ)) = 24 := by norm_num
    rw [hc1, hc2] at h1
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_le (by norm_num : (0 : ℝ) ≤ 24)) hlog_nonneg
    have hre : 24 * (6 * (Sgood.card : ℝ)) * (Real.log ((M : ℝ) / (m : ℝ)) + 1) =
        (Sgood.card : ℝ) * (144 * (Real.log ((M : ℝ) / (m : ℝ)) + 1)) := by ring
    linarith only [h1, hmul, hre,
      mul_add (Sgood.card : ℝ) (12 : ℝ) (144 * (Real.log ((M : ℝ) / (m : ℝ)) + 1))]
  have hKphi_ge1 : (1 : ℝ) ≤ Kphi := by
    dsimp [Kphi]
    apply Real.one_le_exp
    have hlogYpos : 0 < Real.log (((2 ^ m : ℕ) : ℝ)) := by
      apply Real.log_pos
      exact_mod_cast (show 1 < 2 ^ m by omega)
    positivity
  have hhits : (∑ e ∈ Sgood,
        ((Qset.filter fun q => hasHit3 ((e + 1) / c0) q = true).card : ℝ)) ≤
      (Sgood.card : ℝ) * (912 * Kphi *
        ((Qset.card : ℝ) / ((2 ^ m : ℕ) : ℝ) +
          (Real.log (X : ℝ) + 1) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ))) := by
    have hswap : (∑ e ∈ Sgood,
        ((Qset.filter fun q => hasHit3 ((e + 1) / c0) q = true).card : ℝ)) =
        ∑ q ∈ Qset, ((Sgood.filter fun e => hasHit3 ((e + 1) / c0) q = true).card : ℝ) := by
      calc (∑ e ∈ Sgood, ((Qset.filter fun q => hasHit3 ((e + 1) / c0) q = true).card : ℝ))
          = ∑ e ∈ Sgood, ∑ q ∈ Qset, if hasHit3 ((e + 1) / c0) q = true then (1 : ℝ) else 0 := by
              refine sum_congr rfl fun e _ => ?_
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ q ∈ Qset, ∑ e ∈ Sgood, if hasHit3 ((e + 1) / c0) q = true then (1 : ℝ) else 0 :=
              sum_comm
        _ = ∑ q ∈ Qset, ((Sgood.filter fun e => hasHit3 ((e + 1) / c0) q = true).card : ℝ) := by
              refine sum_congr rfl fun q _ => ?_
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    have hper_q : ∀ q ∈ Qset,
        ((Sgood.filter fun e => hasHit3 ((e + 1) / c0) q = true).card : ℝ) ≤
          (152 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
            (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) * ((1 : ℝ) / (q : ℝ))) := by
      intro q hqmem
      obtain ⟨hqPr, hqD, hqc0, hNoUnit⟩ := hQ q hqmem
      have hsplit : Sgood.filter (fun e => hasHit3 ((e + 1) / c0) q = true) ⊆
          (Sall.filter fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, p ≤ R ^ 6 ∧ q ∣ geom p 3) ∪
          (Sall.filter fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 10 < p ∧ q ∣ geom p 3) ∪
          (Sall.filter fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 6 < p ∧ p ≤ R ^ 10 ∧ q ∣ geom p 3) := by
        intro e he
        obtain ⟨heGood, hhit⟩ := mem_filter.mp he
        obtain ⟨p, hp_pf, hqdiv⟩ := hasHit3_eq_true.mp hhit
        have heAll : e ∈ Sall := (mem_sdiff.mp heGood).1
        by_cases h1 : p ≤ R ^ 6
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨heAll, p, hp_pf, h1, hqdiv⟩))
        · by_cases h2 : R ^ 10 < p
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨heAll, p, hp_pf, h2, hqdiv⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨heAll, p, hp_pf, by omega, by omega, hqdiv⟩)
      have hcard_q : ((Sgood.filter fun e => hasHit3 ((e + 1) / c0) q = true).card : ℝ) ≤
          ((Sall.filter fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, p ≤ R ^ 6 ∧ q ∣ geom p 3).card : ℝ) +
          ((Sall.filter fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 10 < p ∧ q ∣ geom p 3).card : ℝ) +
          ((Sall.filter fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 6 < p ∧ p ≤ R ^ 10 ∧ q ∣ geom p 3).card : ℝ) := by
        exact_mod_cast (card_le_card hsplit).trans
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have hA := euler_rangeA_bound hC hG hK hKC hD ha hc0D hc0a hAvoid hqPr
      have hB := euler_rangeB_bound hC hG hK hKC hD ha hc0D hc0a (by omega) hAvoid hqPr hqD hqc0 hNoUnit
      have hC_bd := euler_rangeC_bound hC hG hK hKC hD hc0D hc0a hAvoid hqPr hqD
      let Mmain := (X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ))
      let Tq := 1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) / (q : ℝ)
      have hMnn : 0 ≤ Mmain := by positivity
      have hTnn : 0 ≤ Tq := by positivity
      have hC_le : Real.log (X : ℝ) / (q : ℝ) ≤ Tq := by
        have h1 : (0 : ℝ) ≤ 1 / ((2 ^ m : ℕ) : ℝ) := by positivity
        have h2 : Real.log (X : ℝ) / (q : ℝ) ≤ (Real.log (X : ℝ) + 1) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg q)
        dsimp [Tq]; linarith only [h1, h2]
      have hC2 : 128 * Mmain * (Real.log (X : ℝ) / (q : ℝ)) ≤ 128 * Mmain * Tq :=
        mul_le_mul_of_nonneg_left hC_le (by positivity)
      have hsum3 : 16 * Mmain * Tq + 8 * Kphi * Mmain * Tq + 128 * Mmain * Tq ≤
          152 * Kphi * Mmain * Tq := by
        have hMT : 0 ≤ Mmain * Tq := by positivity
        nlinarith only [hKphi_ge1, hMT]
      have hTeq : Tq = 1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) * ((1 : ℝ) / (q : ℝ)) := by
        dsimp [Tq]; ring
      change ((Sall.filter fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, p ≤ R ^ 6 ∧ q ∣ geom p 3).card : ℝ) ≤
        16 * Mmain * Tq at hA
      change ((Sall.filter fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 10 < p ∧ q ∣ geom p 3).card : ℝ) ≤
        8 * Kphi * Mmain * Tq at hB
      change ((Sall.filter fun e => ∃ p ∈ ((e + 1) / c0).primeFactors, R ^ 6 < p ∧ p ≤ R ^ 10 ∧ q ∣ geom p 3).card : ℝ) ≤
        128 * Mmain * (Real.log (X : ℝ) / (q : ℝ)) at hC_bd
      rw [← hTeq]
      linarith only [hcard_q, hA, hB, hC_bd, hC2, hsum3]
    have hsum_q : (∑ q ∈ Qset,
        ((Sgood.filter fun e => hasHit3 ((e + 1) / c0) q = true).card : ℝ)) ≤
        (152 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
          ((Qset.card : ℝ) / ((2 ^ m : ℕ) : ℝ) +
            (Real.log (X : ℝ) + 1) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ)) := by
      calc _ ≤ ∑ q ∈ Qset,
            (152 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
              (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) * ((1 : ℝ) / (q : ℝ))) := sum_le_sum hper_q
        _ = (152 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
              ∑ q ∈ Qset, (1 / ((2 ^ m : ℕ) : ℝ) + (Real.log (X : ℝ) + 1) * ((1 : ℝ) / (q : ℝ))) :=
            (mul_sum _ _ _).symm
        _ = (152 * Kphi * ((X : ℝ) / ((D.totient : ℝ) * Real.log (X : ℝ)))) *
              ((Qset.card : ℝ) / ((2 ^ m : ℕ) : ℝ) +
                (Real.log (X : ℝ) + 1) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ)) := by
            congr 1
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
            ring
    have hbracket_nn : 0 ≤ (Qset.card : ℝ) / ((2 ^ m : ℕ) : ℝ) +
        (Real.log (X : ℝ) + 1) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ) := by
      have : 0 ≤ ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ) := sum_nonneg fun _ _ => by positivity
      positivity
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_le (show (0 : ℝ) ≤ 152 * Kphi by positivity)) hbracket_nn
    have hre : 152 * Kphi * (6 * (Sgood.card : ℝ)) *
        ((Qset.card : ℝ) / ((2 ^ m : ℕ) : ℝ) +
          (Real.log (X : ℝ) + 1) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ)) =
        (Sgood.card : ℝ) * (912 * Kphi *
          ((Qset.card : ℝ) / ((2 ^ m : ℕ) : ℝ) +
            (Real.log (X : ℝ) + 1) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ))) := by ring
    linarith only [hsum_q, hmul, hre]
  let B : ℝ := 12 + 144 * (Real.log ((M : ℝ) / (m : ℝ)) + 1) +
      912 * Kphi * ((Qset.card : ℝ) / ((2 ^ m : ℕ) : ℝ) +
        (Real.log (X : ℝ) + 1) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ))
  have htot : (∑ e ∈ Sgood, ((((e + 1) / c0).primeFactors.card : ℝ) +
      ((Qset.filter fun q => hasHit3 ((e + 1) / c0) q = true).card : ℝ))) ≤
      (Sgood.card : ℝ) * B := by
    rw [sum_add_distrib]
    dsimp [B]
    linarith only [homg_u, hhits,
      mul_add (Sgood.card : ℝ) (12 + 144 * (Real.log ((M : ℝ) / (m : ℝ)) + 1))
        (912 * Kphi * ((Qset.card : ℝ) / ((2 ^ m : ℕ) : ℝ) +
          (Real.log (X : ℝ) + 1) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ)))]
  have hex : ∃ e ∈ Sgood, ((((e + 1) / c0).primeFactors.card : ℝ) +
      ((Qset.filter fun q => hasHit3 ((e + 1) / c0) q = true).card : ℝ)) ≤ B := by
    by_contra! hall
    have hgt : (Sgood.card : ℝ) * B < ∑ e ∈ Sgood, ((((e + 1) / c0).primeFactors.card : ℝ) +
        ((Qset.filter fun q => hasHit3 ((e + 1) / c0) q = true).card : ℝ)) := by
      calc (Sgood.card : ℝ) * B = ∑ _e ∈ Sgood, B := by rw [sum_const, nsmul_eq_mul]
        _ < _ := sum_lt_sum_of_nonempty hSgood_ne hall
    linarith only [htot, hgt]
  obtain ⟨e, heGood, heBound⟩ := hex
  obtain ⟨heAll, heNotBad⟩ := mem_sdiff.mp heGood
  obtain ⟨heIoc, hePr, heMod⟩ := mem_filter.mp heAll
  obtain ⟨hegt, hele⟩ := mem_Ioc.mp heIoc
  refine ⟨e, hePr, hegt, hele, heMod, ?_, heBound⟩
  intro p hp_pf
  by_contra! hge
  have hpPr := Nat.prime_of_mem_primeFactors hp_pf
  obtain ⟨hpm, hpD⟩ := hAvoid e hePr heMod p hp_pf
  have hc0e : c0 ∣ e + 1 := by
    have hmodc0 : e + 1 ≡ a + 1 [MOD c0] := (Nat.ModEq.of_dvd hc0D heMod).add_right 1
    exact (hmodc0.dvd_iff (dvd_refl c0)).mpr hc0a
  have hu_ne0 : (e + 1) / c0 ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hc0e
    rw [h0, mul_zero] at this
    omega
  have hp3u : p ^ 3 ∣ (e + 1) / c0 := (hpPr.pow_dvd_iff_le_factorization hu_ne0).mpr hge
  have hp3e' : p ^ 3 ∣ e + 1 := hp3u.trans (Nat.div_dvd_of_dvd hc0e)
  have hp3e : p ^ 3 ∣ geom e 2 := by rw [geom_two_eq]; exact hp3e'
  have heLt : e < X := prime_lt_pow_sixteen (by omega) hePr hele
  have hp_le6 : p ≤ R ^ 6 := by
    have hp3le : p ^ 3 ≤ R ^ 16 := (Nat.le_of_dvd (Nat.succ_pos e) hp3e').trans (by omega)
    have hlt18 : p ^ 3 < (R ^ 6) ^ 3 := by
      have h18 : (R ^ 6) ^ 3 = R ^ 16 * R ^ 2 := by ring
      have hR2 : 2 ≤ R ^ 2 := by nlinarith
      have hR16pos : 0 < R ^ 16 := pow_pos (by omega) 16
      nlinarith
    exact (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) hlt18).le
  exact heNotBad (mem_filter.mpr ⟨mem_range.mpr (by omega), heMod, p,
    mem_Ioc.mpr ⟨hpm, hp_le6⟩, hpPr, hpD, hp3e⟩)

end RepairShortBudget.Euler

namespace RepairShortBudget.Helpers

open Finset RepairShortBudget.Geom RepairShortBudget.Analytic RepairShortBudget.Selection
  RepairShortBudget.Euler

theorem prod_prime_pow_pos {S : Finset ℕ} {exp : ℕ → ℕ} (hS : ∀ q ∈ S, q.Prime) :
    0 < ∏ q ∈ S, q ^ exp q :=
  prod_pos fun q hq => pow_pos (hS q hq).pos _

theorem prime_dvd_prod_prime_pow_iff {S : Finset ℕ} {exp : ℕ → ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hexp : ∀ q ∈ S, 1 ≤ exp q) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ S, q ^ exp q) ↔ p ∈ S := by
  constructor
  · intro hd
    obtain ⟨q, hqS, hqp⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hqPr := hS q hqS
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hqp
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqPr).mp hpq
    exact heq ▸ hqS
  · intro hpS
    have h1 : p ∣ p ^ exp p := dvd_pow_self p (by have := hexp p hpS; omega)
    exact h1.trans (dvd_prod_of_mem (fun q => q ^ exp q) hpS)

theorem crt_prime_powers (S : Finset ℕ) (exp res : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime) (hcop : ∀ q ∈ S, (res q).Coprime q) :
    ∃ a : ℕ, a.Coprime (∏ q ∈ S, q ^ exp q) ∧
      ∀ q ∈ S, a ≡ res q [MOD q ^ exp q] := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, by simp, fun q hq => absurd hq (notMem_empty q)⟩
  | @insert p S hpS ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop' : ∀ q ∈ S, (res q).Coprime q := fun q hq => hcop q (mem_insert_of_mem hq)
    obtain ⟨a0, ha0_cop, ha0_mod⟩ := ih hS' hcop'
    have hpPr : p.Prime := hS p (mem_insert_self p S)
    have hcop_mod : (p ^ exp p).Coprime (∏ q ∈ S, q ^ exp q) := by
      apply Nat.Coprime.prod_right
      intro q hqS
      have hne : p ≠ q := fun heq => hpS (heq ▸ hqS)
      exact ((Nat.coprime_primes hpPr (hS' q hqS)).mpr hne).pow _ _
    obtain ⟨a, hap, haS⟩ := Nat.chineseRemainder hcop_mod (res p) a0
    have ha_cop : a.Coprime (∏ q ∈ insert p S, q ^ exp q) := by
      rw [prod_insert hpS]
      refine Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩
      · exact hap.gcd_eq.trans ((hcop p (mem_insert_self p S)).pow_right (exp p))
      · exact haS.gcd_eq.trans ha0_cop
    refine ⟨a, ha_cop, ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hqS
    · exact hap
    · exact (haS.of_dvd (dvd_prod_of_mem (fun x => x ^ exp x) hqS)).trans (ha0_mod q hqS)

theorem exists_good_residue_euler {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (c0 : ℕ) :
    ∃ a : ℕ, a < q ∧ a.Coprime q ∧ ¬ q ∣ a + 1 ∧
      ∀ r : ℕ, q ∣ geom r 3 → ¬ (c0 * r ≡ a + 1 [MOD q]) := by
  classical
  let roots := (range q).filter fun r => q ∣ geom r 3
  let bad := ({0, q - 1} : Finset ℕ) ∪ roots.image (fun r => Nat.mod (c0 * r + q - 1) q)
  have hbad_card : bad.card ≤ 4 := by
    have h1 : bad.card ≤ ({0, q - 1} : Finset ℕ).card +
        (roots.image fun r => Nat.mod (c0 * r + q - 1) q).card := card_union_le _ _
    have h2 : ({0, q - 1} : Finset ℕ).card ≤ 2 := card_le_two
    have h3 : (roots.image fun r => Nat.mod (c0 * r + q - 1) q).card ≤ roots.card := card_image_le
    have h4 : roots.card ≤ 2 := geom_roots_mod_prime_card_le hq (by decide : 1 ≤ 3)
    omega
  have hne : (range q \ bad).Nonempty := by
    apply Finset.card_pos.mp
    have hsub : range q ⊆ (range q \ bad) ∪ bad := fun x hx => by
      by_cases hb : x ∈ bad
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hb⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at h1
    omega
  obtain ⟨a, ha⟩ := hne
  obtain ⟨haR, haNotBad⟩ := mem_sdiff.mp ha
  have halt : a < q := mem_range.mp haR
  have hane0 : a ≠ 0 := fun h0 => haNotBad (mem_union_left _ (by simp [h0]))
  have hane_q1 : a ≠ q - 1 := fun h1 => haNotBad (mem_union_left _ (by simp [h1]))
  have hacop : a.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hqa
    have := Nat.le_of_dvd (by omega : 0 < a) hqa
    omega
  have hnot_succ : ¬ q ∣ a + 1 := by
    intro hq1
    have := Nat.le_of_dvd (by omega : 0 < a + 1) hq1
    omega
  refine ⟨a, halt, hacop, hnot_succ, ?_⟩
  intro r hrdiv hmod
  let r0 := Nat.mod r q
  have hr0lt : r0 < q := Nat.mod_lt r hq.pos
  have hr0mod : geom r0 3 ≡ geom r 3 [MOD q] :=
    Nat.ModEq.sum fun i _ => (Nat.mod_modEq r q).pow i
  have hr0mem : r0 ∈ roots :=
    mem_filter.mpr ⟨mem_range.mpr hr0lt, (hr0mod.dvd_iff (dvd_refl q)).mpr hrdiv⟩
  have hcm : c0 * r0 ≡ a + 1 [MOD q] :=
    ((Nat.mod_modEq r q).mul_left c0).trans hmod
  have hcm2 : c0 * r0 + q - 1 ≡ a [MOD q] := by
    have h1 : (c0 * r0 + q - 1) + 1 = c0 * r0 + q := by omega
    have h2 : (c0 * r0 + q - 1) + 1 ≡ a + 1 [MOD q] := by
      rw [h1]
      exact (Nat.ModEq.add_right q (Nat.ModEq.refl _)).trans
        ((show c0 * r0 + q ≡ c0 * r0 [MOD q] from by
            change Nat.mod (c0 * r0 + q) q = Nat.mod (c0 * r0) q
            exact Nat.add_mod_right (c0 * r0) q).trans hcm)
    exact Nat.ModEq.add_right_cancel' 1 h2
  have heq : Nat.mod (c0 * r0 + q - 1) q = a :=
    Eq.trans hcm2 (Nat.mod_eq_of_lt halt)
  exact haNotBad (mem_union_right _ (mem_image.mpr ⟨r0, hr0mem, heq⟩))

theorem geom_exact_val_of_modEq {p u x d k : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hmod : x ≡ u [MOD p ^ (k + 1)]) (hval : (geom u d).factorization p = k) :
    (geom x d).factorization p = k := by
  have hgmod : geom x d ≡ geom u d [MOD p ^ (k + 1)] :=
    Nat.ModEq.sum fun i _ => hmod.pow i
  have hge_u : p ^ k ∣ geom u d :=
    (hp.pow_dvd_iff_le_factorization (geom_pos hd).ne').mpr hval.ge
  have hlt_u : ¬ p ^ (k + 1) ∣ geom u d := by
    intro h
    have := (hp.pow_dvd_iff_le_factorization (geom_pos hd).ne').mp h
    omega
  have hge_x : p ^ k ∣ geom x d :=
    ((hgmod.of_dvd (pow_dvd_pow p (Nat.le_succ k))).dvd_iff (dvd_refl _)).mpr hge_u
  have hlt_x : ¬ p ^ (k + 1) ∣ geom x d := fun h =>
    hlt_u ((hgmod.dvd_iff (dvd_refl _)).mp h)
  have h1 : k ≤ (geom x d).factorization p :=
    (hp.pow_dvd_iff_le_factorization (geom_pos hd).ne').mp hge_x
  have h2 : (geom x d).factorization p < k + 1 := by
    by_contra! hle
    exact hlt_x ((hp.pow_dvd_iff_le_factorization (geom_pos hd).ne').mpr hle)
  omega

theorem geom_mul_exact_val {p x d₁ d₂ k : ℕ} (hp : p.Prime) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hdiv : p ∣ geom x d₁) (hval : (geom x d₁).factorization p = k) (hnd₂ : ¬ p ∣ d₂) :
    (geom x (d₁ * d₂)).factorization p = k := by
  rw [geom_mul_factor, Nat.factorization_mul (geom_pos hd₁).ne' (geom_pos hd₂).ne',
    Finsupp.add_apply, hval]
  have hpow1 : x ^ d₁ ≡ 1 [MOD p] := by
    have hx1' : 1 ≤ x := by
      by_contra! h0
      have hx0 : x = 0 := by omega
      rw [hx0] at hdiv
      have h0d : geom 0 d₁ = 1 := by
        cases d₁ with
        | zero => omega
        | succ m => simp [geom, Finset.sum_range_succ']
      rw [h0d] at hdiv
      exact hp.not_dvd_one hdiv
    have hdiv_sub := dvd_pow_sub_one_of_dvd_geom hx1' hdiv
    have hx1 : 1 ≤ x ^ d₁ := one_le_pow₀ hx1'
    exact ((Nat.modEq_iff_dvd' hx1).mpr hdiv_sub).symm
  have hg2 : geom (x ^ d₁) d₂ ≡ d₂ [MOD p] := geom_mod_one hpow1
  have hnd : ¬ p ∣ geom (x ^ d₁) d₂ := fun h => hnd₂ ((hg2.dvd_iff (dvd_refl p)).mp h)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

theorem succ_exact_val_of_modEq {p e k : ℕ} (hp : p.Prime)
    (hmod : e ≡ p ^ k - 1 [MOD p ^ (k + 1)]) :
    (e + 1).factorization p = k := by
  have hpk1 : 1 ≤ p ^ k := one_le_pow₀ hp.one_lt.le
  have hsucc : e + 1 ≡ p ^ k [MOD p ^ (k + 1)] := by
    have := hmod.add_right 1
    rwa [Nat.sub_add_cancel hpk1] at this
  have hge : p ^ k ∣ e + 1 :=
    ((hsucc.of_dvd (pow_dvd_pow p (Nat.le_succ k))).dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hlt : ¬ p ^ (k + 1) ∣ e + 1 := by
    intro h
    have hd := (hsucc.dvd_iff (dvd_refl _)).mp h
    have hle := Nat.le_of_dvd (pow_pos hp.pos k) hd
    have hgt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
    omega
  have h1 : k ≤ (e + 1).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero e)).mp hge
  have h2 : (e + 1).factorization p < k + 1 := by
    by_contra! hle
    exact hlt ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero e)).mpr hle)
  omega

theorem succ_two_val_of_modEq_four {e : ℕ} (hmod : e ≡ 1 [MOD 4]) :
    (e + 1).factorization 2 = 1 := by
  have h1 : e ≡ 2 ^ 1 - 1 [MOD 2 ^ (1 + 1)] := by simpa using hmod
  exact succ_exact_val_of_modEq Nat.prime_two h1

theorem exists_repair_prime_avoid_s {n r u s : ℕ} (K : ℕ) (hn : n ≠ 0) (hs : 0 < s)
    (hsn : s.Coprime n) (hr : r.Prime) (hrn : r ∣ n) (hu : u.Coprime (r ^ 2))
    (h1 : r ∣ u ^ 2 + u + 1) (h2 : ¬ r ^ 2 ∣ u ^ 2 + u + 1) :
    ∃ z : ℕ, z.Prime ∧ K < z ∧ z.Coprime (n * s) ∧
      r ∣ z ^ 2 + z + 1 ∧ ¬ r ^ 2 ∣ z ^ 2 + z + 1 ∧
      Nat.gcd (z ^ 2 + z + 1) n = r ∧ (z ^ 2 + z + 1).Coprime s := by
  let m0 := n / r ^ (n.factorization r)
  let m := m0 * s
  have hm0 : 0 < m0 := Nat.ordCompl_pos r hn
  have hm : 0 < m := Nat.mul_pos hm0 hs
  have hrs : r.Coprime s := (hsn.coprime_dvd_right hrn).symm
  have hrm : (r ^ 2).Coprime m :=
    ((Nat.coprime_ordCompl hr hn).mul_right hrs).pow_left 2
  have hpred : (m - 1).Coprime m := by
    apply Nat.dvd_one.mp
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (m - 1) m) (Nat.gcd_dvd_left (m - 1) m)
    rwa [show m - (m - 1) = 1 by omega] at h
  obtain ⟨a, har, ham⟩ := Nat.chineseRemainder hrm u (m - 1)
  have ha : a.Coprime (r ^ 2 * m) := Nat.coprime_mul_iff_right.mpr
    ⟨har.gcd_eq.trans hu, ham.gcd_eq.trans hpred⟩
  obtain ⟨z, hzgt, hz, hza⟩ := Nat.forall_exists_prime_gt_and_modEq (max K (n * s))
    (Nat.mul_ne_zero (pow_ne_zero _ hr.ne_zero) hm.ne') ha
  have hzr := (hza.of_dvd (dvd_mul_right _ _)).trans har
  have hzm := (hza.of_dvd (dvd_mul_left _ _)).trans ham
  have hzposit : 0 < n * s := Nat.mul_pos (Nat.pos_of_ne_zero hn) hs
  have hzc : z.Coprime (n * s) := hz.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt (lt_of_le_of_lt (le_max_right K _) hzgt)) (Nat.le_of_dvd hzposit hd)
  have hpoly := ((hzr.pow 2).add hzr).add_right 1
  have hz1 := (hpoly.dvd_iff (show r ∣ r ^ 2 by simp)).mpr h1
  have hz2 := fun h => h2 ((hpoly.dvd_iff (dvd_refl _)).mp h)
  have hzero : z + 1 ≡ 0 [MOD m] := (hzm.add_right 1).trans (by
    rw [show m - 1 + 1 = m by omega]
    exact (dvd_refl m).modEq_zero_nat)
  have hpmod : z ^ 2 + z + 1 ≡ 1 [MOD m] := by
    rw [show z ^ 2 + z + 1 = z * (z + 1) + 1 by ring]
    simpa using (hzero.mul_left z).add_right 1
  have hcop_m : (z ^ 2 + z + 1).Coprime m := hpmod.gcd_eq.trans (Nat.gcd_one_left _)
  have hcop_m0 : m0.Coprime (z ^ 2 + z + 1) := (hcop_m.coprime_dvd_right (dvd_mul_right m0 s)).symm
  have hcop_s : (z ^ 2 + z + 1).Coprime s := hcop_m.coprime_dvd_right (dvd_mul_left s m0)
  refine ⟨z, hz, lt_of_le_of_lt (le_max_left _ _) hzgt, hzc, hz1, hz2, ?_, hcop_s⟩
  let g := Nat.gcd (z ^ 2 + z + 1) n
  have hgr : g ∣ r ^ (n.factorization r) := by
    have he : r ^ (n.factorization r) * m0 = n := Nat.ordProj_mul_ordCompl_eq_self n r
    change Nat.gcd (z ^ 2 + z + 1) n ∣ _
    nth_rw 1 [← he]
    rw [hcop_m0.gcd_mul_right_cancel_right]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hr).mp hgr
  have hrg : r ∣ g := Nat.dvd_gcd hz1 hrn
  have hkpos : k ≠ 0 := by
    intro hk0
    rw [hk, hk0, pow_zero] at hrg
    exact hr.not_dvd_one hrg
  have hklt : k < 2 := by
    by_contra! hkge
    apply hz2
    exact (pow_dvd_pow r hkge).trans (hk ▸ Nat.gcd_dvd_left (z ^ 2 + z + 1) n)
  change g = r
  rw [hk, show k = 1 by omega, pow_one]

def sigmaFn (n : ℕ) : ℕ := n.divisors.sum id

lemma sigmaFn_eq_sigma_one (n : ℕ) : sigmaFn n = ArithmeticFunction.sigma 1 n := by
  change (∑ d ∈ n.divisors, d) = _
  rw [ArithmeticFunction.sigma_one_apply]

lemma sigmaFn_mul_of_coprime {a b : ℕ} (hc : a.Coprime b) :
    sigmaFn (a * b) = sigmaFn a * sigmaFn b := by
  simp only [sigmaFn_eq_sigma_one]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc

lemma sigmaFn_prime_pow {p k : ℕ} (hp : p.Prime) :
    sigmaFn (p ^ k) = geom p (k + 1) := by
  rw [sigmaFn_eq_sigma_one, ArithmeticFunction.sigma_one_apply_prime_pow hp, geom]

lemma sigmaFn_prod_coprime {S : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (f x).Coprime (f y)) :
    sigmaFn (∏ x ∈ S, f x) = ∏ x ∈ S, sigmaFn (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sigmaFn]
  | @insert x S hx ih =>
    rw [prod_insert hx, prod_insert hx, sigmaFn_mul_of_coprime, ih]
    · intro a ha b hb hab
      exact hcop a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
    · apply Nat.Coprime.prod_right
      intro y hy
      exact hcop x (mem_insert_self x S) y (mem_insert_of_mem hy) (fun h => hx (h ▸ hy))

lemma sigmaFn_pos {n : ℕ} (hn : n ≠ 0) : 0 < sigmaFn n := by
  rw [sigmaFn_eq_sigma_one]
  exact ArithmeticFunction.sigma_pos 1 n hn

lemma sigmaFn_component_dvd {p n : ℕ} (hp : p ∈ n.primeFactors) :
    sigmaFn (p ^ n.factorization p) ∣ sigmaFn n := by
  rw [sigmaFn_eq_sigma_one, sigmaFn_eq_sigma_one,
    ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),
    ArithmeticFunction.sigma_one_apply, Nat.sum_divisors (Nat.mem_primeFactors.mp hp).2.2]
  exact dvd_prod_of_mem _ hp

lemma factorization_mul_coprime_left {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) (hp : p ∈ a.primeFactors) :
    (a * b).factorization p = a.factorization p := by
  have hn := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero]

lemma squareMultiple_primeFactors (s : ℕ) :
    (FirstRepairBudget.squareMultiple s).primeFactors = s.primeFactors := by
  classical
  let k := fun p => 2 * ((s.factorization p + 1) / 2)
  have hpos : ∀ p ∈ s.primeFactors, 0 < k p := fun p hp => by
    have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
    dsimp [k]; omega
  have hne : FirstRepairBudget.squareMultiple s ≠ 0 := prod_ne_zero_iff.mpr
    fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  ext q
  constructor
  · intro h
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
    change q ∣ ∏ p ∈ s.primeFactors, p ^ k p at hd
    obtain ⟨p, hp', hd'⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hp')).mp
      (hp.dvd_of_dvd_pow hd')
    exact heq ▸ hp'
  · intro h
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_of_mem_primeFactors h, ?_, hne⟩
    exact (dvd_pow_self q (hpos q h).ne').trans (dvd_prod_of_mem (fun p => p ^ k p) h)

lemma squareMultiple_factorization {s q : ℕ} (hq : q ∈ s.primeFactors) :
    (FirstRepairBudget.squareMultiple s).factorization q = 2 * ((s.factorization q + 1) / 2) := by
  classical
  unfold FirstRepairBudget.squareMultiple
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
    Finset.sum_apply']
  rw [Finset.sum_eq_single q]
  · rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_same]
  · intro p hp hne
    rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
  · intro h; exact absurd hq h

noncomputable def targetsFn (D n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter fun q =>
    ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sigmaFn (p ^ n.factorization p) ∧
      ∃ h ∈ Finset.Icc 1 D, Nat.mod (p ^ h) q = 1

lemma mem_targetsFn {D n q : ℕ} :
    q ∈ targetsFn D n ↔ q ∈ n.primeFactors ∧
      ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sigmaFn (p ^ n.factorization p) ∧
        ∃ h ∈ Finset.Icc 1 D, Nat.mod (p ^ h) q = 1 := by
  classical
  simp only [targetsFn, mem_filter]

theorem targets_large_prime_not_mem {j a z : ℕ} (ha : a ≠ 0) (hz : z.Prime)
    (hc : a.Coprime z) (hs : sigmaFn a < z) : z ∉ targetsFn j (a * z ^ 2) := by
  intro h
  obtain ⟨_, p, hp, hne, hd, _⟩ := mem_targetsFn.mp h
  rw [Nat.primeFactors_mul ha (pow_ne_zero _ hz.ne_zero),
    Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hz, mem_union, mem_singleton] at hp
  have hpa := hp.resolve_right hne
  rw [factorization_mul_coprime_left ha (pow_ne_zero _ hz.ne_zero) (hc.pow_right 2) hpa] at hd
  exact (not_le_of_gt hs) (Nat.le_of_dvd (sigmaFn_pos ha) (hd.trans (sigmaFn_component_dvd hpa)))

theorem targets_transfer_subset {j n b r z : ℕ} (hn : n ≠ 0) (hb : b ≠ 0) (hz : z.Prime)
    (hnb : n.Coprime b) (hnz : n.Coprime z) (hbz : b.Coprime z)
    (hr : r.Prime) (hg : Nat.gcd (sigmaFn (b * z ^ 2)) n = r) (hs : sigmaFn (n * b) < z) :
    targetsFn j (n * (b * z ^ 2)) ⊆
      insert r (targetsFn j n ∪ (b.primeFactors ∩ targetsFn j (n * (b * z ^ 2)))) := by
  classical
  have hv : b * z ^ 2 ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hz.ne_zero)
  have hnv : n.Coprime (b * z ^ 2) := hnb.mul_right (hnz.pow_right 2)
  have hno := targets_large_prime_not_mem (j := j) (mul_ne_zero hn hb) hz (hnz.mul_left hbz) hs
  rw [Nat.mul_assoc] at hno
  intro q hq
  obtain ⟨hqmem, p, hpmem, hne, hd, hh⟩ := mem_targetsFn.mp hq
  rw [Nat.primeFactors_mul hn hv, mem_union] at hqmem hpmem
  rcases hqmem with hqn | hqv
  · rcases hpmem with hpn | hpv
    · rw [factorization_mul_coprime_left hn hv hnv hpn] at hd
      exact mem_insert_of_mem (mem_union_left _ (mem_targetsFn.mpr ⟨hqn, p, hpn, hne, hd, hh⟩))
    · rw [Nat.mul_comm n (b * z ^ 2), factorization_mul_coprime_left hv hn hnv.symm hpv] at hd
      have hqr := Nat.dvd_gcd (hd.trans (sigmaFn_component_dvd hpv)) (Nat.dvd_of_mem_primeFactors hqn)
      rw [hg] at hqr
      have he := (Nat.dvd_prime hr).mp hqr
      exact mem_insert.mpr (Or.inl (he.resolve_left (Nat.prime_of_mem_primeFactors hqn).ne_one))
  · rw [Nat.primeFactors_mul hb (pow_ne_zero _ hz.ne_zero),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hz, mem_union, mem_singleton] at hqv
    rcases hqv with hqb | rfl
    · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hqb, hq⟩))
    · exact absurd hq hno

lemma prod_one_add_le_exp_sum {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∏ x ∈ S, (1 + f x) ≤ Real.exp (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx, sum_insert hx, Real.exp_add]
    have h1 : 1 + f x ≤ Real.exp (f x) := by
      have := Real.add_one_le_exp (f x)
      linarith
    have h2 := ih fun y hy => hf y (mem_insert_of_mem hy)
    have hnn1 : 0 ≤ 1 + f x := by linarith [hf x (mem_insert_self x S)]
    have hnn2 : 0 ≤ ∏ y ∈ S, (1 + f y) := prod_nonneg fun y hy => by linarith [hf y (mem_insert_of_mem hy)]
    exact mul_le_mul h1 h2 hnn2 (Real.exp_nonneg _)

lemma geom_div_pow_le {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) :
    ((geom p d : ℕ) : ℝ) / ((p ^ (d - 1) : ℕ) : ℝ) ≤ 1 + 2 / (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hmul : ((geom p d : ℕ) : ℝ) * ((p : ℝ) - 1) = (p : ℝ) ^ d - 1 := by
    have hnat := geom_mul_sub_one (p := p) (d := d) (by omega : 1 ≤ p)
    have h1 : 1 ≤ p ^ d := one_le_pow₀ (by omega)
    have hcast : ((geom p d * (p - 1) : ℕ) : ℝ) = ((p ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  have hle1 : ((geom p d : ℕ) : ℝ) ≤ (p : ℝ) ^ d / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]
    linarith
  have hpow : ((p ^ (d - 1) : ℕ) : ℝ) * (p : ℝ) = (p : ℝ) ^ d := by
    rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hd]
  have hpos : (0 : ℝ) < ((p ^ (d - 1) : ℕ) : ℝ) := by positivity
  have hle2 : ((geom p d : ℕ) : ℝ) / ((p ^ (d - 1) : ℕ) : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [div_le_iff₀ hpos]
    calc ((geom p d : ℕ) : ℝ) ≤ (p : ℝ) ^ d / ((p : ℝ) - 1) := hle1
      _ = (p : ℝ) / ((p : ℝ) - 1) * ((p ^ (d - 1) : ℕ) : ℝ) := by
          rw [← hpow]; ring
  have hle3 : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by
    rw [div_le_iff₀ hp1]
    have hmul' : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
      field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
    have h2p : 2 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hpR
    linarith
  exact hle2.trans hle3

lemma pow_two_ge_mul_sq (A : ℕ) : ∃ s0 : ℕ, ∀ s : ℕ, s0 ≤ s → A * s ^ 2 ≤ 2 ^ s := by
  have hstep : ∀ n : ℕ, 10 ≤ n → n ^ 3 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk10 : 10 ≤ k := hk
      have hsq : 10 * k ≤ k * k := Nat.mul_le_mul_right k hk10
      have hcube : 10 * k ^ 2 ≤ k ^ 3 := by
        calc 10 * k ^ 2 = (10 * k) * k := by ring
          _ ≤ (k * k) * k := Nat.mul_le_mul_right k hsq
          _ = k ^ 3 := by ring
      have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith only [hk10, hsq, hcube]
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := h1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  refine ⟨max 10 A, fun s hs => ?_⟩
  have hs10 : 10 ≤ s := (le_max_left _ _).trans hs
  have hAs : A ≤ s := (le_max_right _ _).trans hs
  calc A * s ^ 2 ≤ s * s ^ 2 := Nat.mul_le_mul_right _ hAs
    _ = s ^ 3 := by ring
    _ ≤ 2 ^ s := hstep s hs10

lemma primorial_le_pow (Y : ℕ) (hY : 1 ≤ Y) :
    (∏ q ∈ (range (Y + 1)).filter Nat.Prime, q) ≤ Y ^ Y := by
  have h1 : (∏ q ∈ (range (Y + 1)).filter Nat.Prime, q) ≤
      ∏ _q ∈ (range (Y + 1)).filter Nat.Prime, Y :=
    prod_le_prod fun q hq => by
      have := mem_range.mp (mem_filter.mp hq).1
      omega
  rw [prod_const] at h1
  have hcard : ((range (Y + 1)).filter Nat.Prime).card ≤ Y := by
    have hsub : (range (Y + 1)).filter Nat.Prime ⊆ Icc 1 Y := by
      intro q hq
      obtain ⟨hR, hPr⟩ := mem_filter.mp hq
      exact mem_Icc.mpr ⟨hPr.pos, by have := mem_range.mp hR; omega⟩
    have := card_le_card hsub
    simpa [Nat.card_Icc] using this
  exact h1.trans (Nat.pow_le_pow_right hY hcard)

lemma pow_pred_coprime {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) : (q ^ k - 1).Coprime q := by
  have h1 : 1 ≤ q ^ k := one_le_pow₀ hq
  have hqd : q ∣ q ^ k := dvd_pow_self q (by omega)
  apply Nat.dvd_one.mp
  have hg1 : Nat.gcd (q ^ k - 1) q ∣ q ^ k := (Nat.gcd_dvd_right _ _).trans hqd
  have hg2 : Nat.gcd (q ^ k - 1) q ∣ q ^ k - 1 := Nat.gcd_dvd_left _ _
  have hsub := Nat.dvd_sub hg1 hg2
  rwa [Nat.sub_sub_self h1] at hsub

lemma prod_union_prime_pow_le {S1 S2 : Finset ℕ} {exp : ℕ → ℕ}
    (h1 : ∀ q ∈ S1, q ∉ S2 → exp q = 1) (hpos : ∀ q ∈ S1 ∪ S2, 1 ≤ q) :
    (∏ q ∈ S1 ∪ S2, q ^ exp q) ≤ (∏ q ∈ S1, q) * (∏ q ∈ S2, q ^ exp q) := by
  classical
  have hpart : S1 ∪ S2 = (S1 \ S2) ∪ S2 := by ext x; simp only [mem_union, mem_sdiff]; tauto
  rw [hpart, prod_union sdiff_disjoint]
  refine Nat.mul_le_mul ?_ le_rfl
  calc ∏ q ∈ S1 \ S2, q ^ exp q
      = ∏ q ∈ S1 \ S2, q := prod_congr rfl fun q hq => by
          rw [h1 q (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2, pow_one]
    _ ≤ ∏ q ∈ S1, q := prod_le_prod_of_subset_of_one_le sdiff_subset fun q hq _ =>
          hpos q (mem_union_left _ hq)

lemma prod_primeFactors_le_pow {m P : ℕ} (hm : 0 < m) {k : ℕ → ℕ}
    (hk : ∀ q ∈ m.primeFactors, k q ≤ P) :
    (∏ q ∈ m.primeFactors, q ^ k q) ≤ m ^ P := by
  have h1 : (∏ q ∈ m.primeFactors, q ^ k q) ≤ ∏ q ∈ m.primeFactors, (q ^ m.factorization q) ^ P := by
    refine prod_le_prod fun q hq => ?_
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hv1 : 1 ≤ m.factorization q :=
      hqpr.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hq)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hqpr.pos ((hk q hq).trans (Nat.le_mul_of_pos_left P hv1))
  rw [prod_pow] at h1
  have hself : ∏ q ∈ m.primeFactors, q ^ m.factorization q = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm.ne'
  rwa [hself] at h1

lemma exact_quot_of_factorization {G : ℕ} {T : Finset ℕ} {k : ℕ → ℕ}
    (hG : G ≠ 0) (hT : ∀ q ∈ T, q.Prime) (hkpos : ∀ q ∈ T, 1 ≤ k q)
    (hval : ∀ q ∈ T, G.factorization q = k q) :
    let Mdiv := ∏ q ∈ T, q ^ k q
    let w := G / Mdiv
    Mdiv ∣ G ∧ Mdiv * w = G ∧ w ≠ 0 ∧ w.Coprime Mdiv ∧
      w.primeFactors = G.primeFactors \ T ∧
      (∀ q ∈ w.primeFactors, w.factorization q = G.factorization q) := by
  classical
  dsimp only
  let Mdiv := ∏ q ∈ T, q ^ k q
  let w := G / Mdiv
  have hMpos : 0 < Mdiv := prod_prime_pow_pos hT
  have hMdvd : Mdiv ∣ G := by
    have haux : ∀ U : Finset ℕ, (∀ q ∈ U, q.Prime) → (∀ q ∈ U, q ^ k q ∣ G) →
        (∏ q ∈ U, q ^ k q) ∣ G := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert p U hpU ih =>
        intro hU hUdvd
        rw [prod_insert hpU]
        have hpPr : p.Prime := hU p (mem_insert_self p U)
        have hcop : (p ^ k p).Coprime (∏ q ∈ U, q ^ k q) := by
          apply Nat.Coprime.prod_right
          intro q hqU
          have hne : p ≠ q := fun h => hpU (h ▸ hqU)
          exact ((Nat.coprime_primes hpPr (hU q (mem_insert_of_mem hqU))).mpr hne).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (hUdvd p (mem_insert_self p U))
          (ih (fun q hq => hU q (mem_insert_of_mem hq)) (fun q hq => hUdvd q (mem_insert_of_mem hq)))
    exact haux T hT fun q hq => ((hT q hq).pow_dvd_iff_le_factorization hG).mpr (hval q hq).ge
  have hmul : Mdiv * w = G := Nat.mul_div_cancel' hMdvd
  have hwne0 : w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hG hmul.symm
  have hMval : ∀ q : ℕ, Mdiv.factorization q = if q ∈ T then k q else 0 := by
    intro q
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hT p hp).ne_zero), Finset.sum_apply']
    by_cases hq : q ∈ T
    · simp only [hq, ↓reduceIte]
      rw [Finset.sum_eq_single q]
      · rw [(hT q hq).factorization_pow, Finsupp.single_eq_same]
      · intro p hp hne
        rw [(hT p hp).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
      · intro h; exact absurd hq h
    · simp only [hq, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro p hp
      have hne : p ≠ q := fun heq => hq (heq ▸ hp)
      rw [(hT p hp).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
  have hGfact : ∀ q : ℕ, G.factorization q = Mdiv.factorization q + w.factorization q := by
    intro q
    rw [← hmul, Nat.factorization_mul hMpos.ne' hwne0, Finsupp.add_apply]
  have hwcop : w.Coprime Mdiv := by
    apply Nat.coprime_of_dvd
    intro q hqpr hqw hqM
    have hqT : q ∈ T := (prime_dvd_prod_prime_pow_iff hT hkpos hqpr).mp hqM
    have h1 := hGfact q
    rw [hval q hqT, hMval q] at h1
    simp only [hqT, ↓reduceIte] at h1
    have hwp : 0 < w.factorization q := hqpr.factorization_pos_of_dvd hwne0 hqw
    omega
  have hwpf : w.primeFactors = G.primeFactors \ T := by
    ext q
    simp only [mem_sdiff, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hqpr, hqw, _⟩
      refine ⟨⟨hqpr, hqw.trans (Nat.div_dvd_of_dvd hMdvd), hG⟩, ?_⟩
      intro hqT
      have hqM : q ∣ Mdiv := (prime_dvd_prod_prime_pow_iff hT hkpos hqpr).mpr hqT
      exact hqpr.not_dvd_one (hwcop ▸ Nat.dvd_gcd hqw hqM)
    · rintro ⟨⟨hqpr, hqG, _⟩, hqnotT⟩
      refine ⟨hqpr, ?_, hwne0⟩
      have h1 := hGfact q
      rw [hMval q] at h1
      simp only [hqnotT, ↓reduceIte, zero_add] at h1
      have hGp : 0 < G.factorization q := hqpr.factorization_pos_of_dvd hG hqG
      rw [h1] at hGp
      exact (dvd_pow_self q (by decide : 1 ≠ 0)).trans ((hqpr.pow_dvd_iff_le_factorization hwne0).mpr hGp)
  refine ⟨hMdvd, hmul, hwne0, hwcop, hwpf, ?_⟩
  intro q hq
  have hqnotT : q ∉ T := (mem_sdiff.mp (hwpf ▸ hq)).2
  have h1 := hGfact q
  rw [hMval q] at h1
  simp only [hqnotT, ↓reduceIte, zero_add] at h1
  exact h1.symm

end RepairShortBudget.Helpers

namespace RepairShortBudget.Steps

open Finset RepairShortBudget.Geom RepairShortBudget.Analytic RepairShortBudget.Selection
  RepairShortBudget.Euler RepairShortBudget.Helpers

private lemma log_pow_two_le (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) ≤ (k : ℝ) := by
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rw [hcast, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma log_const_mul_pow_two_le {L m : ℕ} (hL : 1 ≤ L)
    (hm : 4 * (Real.log (4 * (L : ℝ)) + 1) ≤ (m : ℝ)) :
    Real.log ((4 * (L : ℝ)) * ((2 ^ m : ℕ) : ℝ)) + 1 ≤ (m : ℝ) := by
  have hLpos : (0 : ℝ) < 4 * (L : ℝ) := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  have h2pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  rw [Real.log_mul hLpos.ne' h2pos.ne']
  have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
  rw [hcast, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith only [hm, hlog2, hm_nn]

private lemma dvd_succ_of_modEq_pred {p q : ℕ} (hq : 1 ≤ q) (h : p ≡ q - 1 [MOD q]) :
    q ∣ p + 1 := by
  have h1 := h.add_right 1
  rw [Nat.sub_add_cancel hq] at h1
  exact (h1.dvd_iff (dvd_refl q)).mpr (dvd_refl q)

private lemma two_mul_add_ten_le_pow_two {s : ℕ} (hs : 5 ≤ s) : 2 * s + 10 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega

private lemma five_mul_add_one_le_pow_two {s : ℕ} (hs : 5 ≤ s) : 5 * s + 1 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega

private lemma sqrt_pow_sixteen (R : ℕ) : Nat.sqrt (R ^ 16) = R ^ 8 := by
  have h : R ^ 16 = (R ^ 8) * (R ^ 8) := by ring
  rw [h]
  exact Nat.sqrt_eq (R ^ 8)

private lemma geom_le_pow_two_17 {Q d L : ℕ} (hQ1 : 1 ≤ Q) (hd : 1 ≤ d) (hdL : d ≤ L)
    (hQ : Q ≤ 2 ^ (16 * L)) :
    geom Q d ≤ 2 ^ (17 * d * L) := by
  have h1 : geom Q d ≤ d * Q ^ d := by
    calc geom Q d = ∑ i ∈ range d, Q ^ i := rfl
      _ ≤ ∑ _i ∈ range d, Q ^ d := sum_le_sum fun i hi => Nat.pow_le_pow_right hQ1 (mem_range.mp hi).le
      _ = d * Q ^ d := by rw [sum_const, card_range, smul_eq_mul]
  have hd2 : d ≤ 2 ^ (d * L) := by
    have : d ≤ d * L := Nat.le_mul_of_pos_right d (by omega)
    exact this.trans Nat.lt_two_pow_self.le
  have hQd : Q ^ d ≤ 2 ^ (16 * L * d) := by
    calc Q ^ d ≤ (2 ^ (16 * L)) ^ d := Nat.pow_le_pow_left hQ d
      _ = 2 ^ (16 * L * d) := (pow_mul 2 (16 * L) d).symm
  calc geom Q d ≤ d * Q ^ d := h1
    _ ≤ 2 ^ (d * L) * 2 ^ (16 * L * d) := Nat.mul_le_mul hd2 hQd
    _ = 2 ^ (d * L + 16 * L * d) := (pow_add 2 _ _).symm
    _ = 2 ^ (17 * d * L) := by congr 1; ring

private lemma exists_subset_split {S : Finset ℕ} {a b : ℕ} (hcard : S.card = a + b) :
    ∃ A B : Finset ℕ, A ∪ B = S ∧ Disjoint A B ∧ A.card = a ∧ B.card = b := by
  classical
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (by omega : a ≤ S.card)
  refine ⟨A, S \ A, union_sdiff_of_subset hAsub, disjoint_sdiff, hAcard, ?_⟩
  rw [card_sdiff_of_subset hAsub, hcard, hAcard]
  omega

private lemma factor_pow_coprime_prod {S : Finset ℕ} {f : ℕ → ℕ}
    (hpos : ∀ x ∈ S, 0 < f x)
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (f x).Coprime (f y))
    {q : ℕ} (hq : q ∈ (∏ x ∈ S, f x).primeFactors) :
    ∃ x ∈ S, q ∈ (f x).primeFactors ∧ (∏ y ∈ S, f y).factorization q = (f x).factorization q := by
  classical
  have hqPr := Nat.prime_of_mem_primeFactors hq
  have hqDiv := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨x, hxS, hqx⟩ := (hqPr.prime.dvd_finsetProd_iff _).mp hqDiv
  refine ⟨x, hxS, Nat.mem_primeFactors.mpr ⟨hqPr, hqx, (hpos x hxS).ne'⟩, ?_⟩
  rw [Nat.factorization_prod (fun y hy => (hpos y hy).ne'), Finset.sum_apply']
  rw [Finset.sum_eq_single x]
  · intro y hyS hyx
    have hnot : ¬ q ∣ f y := fun hqy =>
      hqPr.not_dvd_one ((hcop x hxS y hyS hyx.symm) ▸ Nat.dvd_gcd hqx hqy)
    exact Nat.factorization_eq_zero_of_not_dvd hnot
  · intro h; exact absurd hxS h

theorem step2_build_A1_T {C_grh : ℝ} {K : ℕ} (hC : 0 < C_grh) (hG : GrhBound C_grh)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C_grh + 1) ^ 2 ≤ K)
    {P1 P2 Pstar Rmul B0 s : ℕ}
    (hP1 : P1.Prime) (hP2 : P2.Prime) (hPstar : Pstar.Prime)
    (h5P1 : 5 < P1) (hP1P2 : P1 < P2) (hP2Ps : P2 < Pstar)
    (hE : 4 * (P2 + 1) ≤ Pstar - 1) (hB0 : 1 ≤ B0) (hs5 : 5 ≤ s)
    (hs_K : K ^ 6 ≤ 2 ^ (2 ^ s))
    (hs_P : Pstar < 2 ^ (2 ^ s))
    (hs_win : 216 * ((P2 - 1 : ℕ) : ℝ) * ((5 * s : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ))
    (hs_cube : 2400 * (P2 : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ (2 ^ s) : ℕ) : ℝ))
    (hs_Z : (((Rmul + 1) * (B0 * (2 ^ s + 2 * s + 10)) : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2) ≤
      ((2 ^ (2 ^ s + 5 * s) : ℕ) : ℝ))
    (hs_N : (((Rmul + 1) * (B0 * (2 ^ s + 2 * s + 10)) : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2) *
      ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ (2 ^ s + 5 * s) : ℕ) : ℝ)) :
    let m0 := 2 ^ s
    let me := m0 + 2 * s + 10
    let t := 5 * s
    let C := B0 * me
    ∃ A1 T : Finset ℕ, Disjoint A1 T ∧ A1.card = Rmul * C ∧ T.card = C ∧
      (∀ p ∈ A1 ∪ T, p.Prime ∧ 2 ^ (m0 + t) < p ∧ p ≤ 2 ^ (48 * m0 * 2 ^ m0) ∧
        Nat.mod p 3 = 2 ∧ p ≡ 1 [MOD P1] ∧ p ≡ P2 - 1 [MOD P2] ∧ p ≡ Pstar - 1 [MOD Pstar]) ∧
      (∀ p₁ ∈ A1 ∪ T, ∀ p₂ ∈ A1 ∪ T, p₁ ≠ p₂ → (geom p₁ P2).Coprime (geom p₂ P2)) ∧
      let sigAT := ∏ p ∈ A1 ∪ T, geom p P2
      (∀ q ∈ sigAT.primeFactors, 2 ^ (m0 + t) < q ∧ P2 ∣ q - 1 ∧ sigAT.factorization q < Pstar - 1) ∧
      sigAT ≤ 2 ^ (P2 * (Rmul + 1) * B0 * 2 ^ me) ∧
      (∏ p ∈ A1 ∪ T, p ^ P2) ≤ 2 ^ (P2 * (Rmul + 1) * B0 * 2 ^ me) ∧
      (∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ)) ≤
        (400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
          (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)) ∧
      (sigAT.primeFactors.card : ℝ) ≤
        (2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) * (m0 : ℝ) ^ 2 := by
  classical
  dsimp only
  let m0 := 2 ^ s
  let me := m0 + 2 * s + 10
  let t := 5 * s
  let C := B0 * me
  let N := (Rmul + 1) * C
  have hm0_32 : 32 ≤ m0 := by
    have : 2 ^ 5 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs5
    simpa [m0] using this
  have hme_le : me ≤ 2 * m0 := by
    have h2s : 2 * s + 10 ≤ m0 := two_mul_add_ten_le_pow_two hs5
    dsimp [me]; omega
  have h5s_le : t + 1 ≤ m0 := five_mul_add_one_le_pow_two hs5
  have hPstar_lt_m0 : Pstar < 2 ^ m0 := hs_P
  have h2m0_ge32 : 32 ≤ 2 ^ m0 := (by omega : 32 ≤ m0).trans Nat.lt_two_pow_self.le
  obtain ⟨Ppad, hPpad_pr, hPpad_gt, hPpad_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ (m0 + t)) (pow_ne_zero _ (by decide))
  let Ssmall := (range (2 ^ m0 + 1)).filter Nat.Prime
  let Sp := insert Ppad Ssmall
  have hSp_pr : ∀ q ∈ Sp, q.Prime := fun q hq => by
    rcases mem_insert.mp hq with rfl | hqS
    · exact hPpad_pr
    · exact (mem_filter.mp hqS).2
  have hPpad_not_small : Ppad ∉ Ssmall := fun h => by
    have hle := mem_range.mp (mem_filter.mp h).1
    have hpow : 2 ^ m0 < 2 ^ (m0 + t) := Nat.pow_lt_pow_right (by decide) (by dsimp [t]; omega)
    omega
  let resP (q : ℕ) : ℕ :=
    if q = 3 then 2 else if q = P2 ∨ q = Pstar then q - 1 else 1
  have hresP_cop : ∀ q ∈ Sp, (resP q).Coprime q := by
    intro q hq
    have hqpr := hSp_pr q hq
    dsimp [resP]
    split_ifs with h3 hP
    · rw [h3]; decide
    · apply Nat.dvd_one.mp
      have h := Nat.dvd_sub (Nat.gcd_dvd_right (q - 1) q) (Nat.gcd_dvd_left (q - 1) q)
      rwa [show q - (q - 1) = 1 by have := hqpr.two_le; omega] at h
    · exact Nat.coprime_one_left q
  obtain ⟨ap, hap_cop, hap_mod⟩ := crt_prime_powers Sp (fun _ => 1) resP hSp_pr hresP_cop
  let Dp := ∏ q ∈ Sp, q ^ 1
  have hDp_pos : 0 < Dp := prod_prime_pow_pos hSp_pr
  have hDp_eq : Dp = Ppad * ∏ q ∈ Ssmall, q := by
    dsimp [Dp, Sp]
    rw [prod_insert hPpad_not_small, pow_one]
    congr 1
    exact prod_congr rfl fun _ _ => pow_one _
  have hPpad_dvd_Dp : Ppad ∣ Dp := by rw [hDp_eq]; exact dvd_mul_right _ _
  have hDp_ge_Z : 2 ^ (m0 + t) < Dp := hPpad_gt.trans_le (Nat.le_of_dvd hDp_pos hPpad_dvd_Dp)
  have hKDp_le : K * Dp ≤ 2 ^ (3 * m0 * 2 ^ m0) := by
    have hK_le : K ≤ 2 ^ (m0 * 2 ^ m0) := by
      have h1 : K ≤ 2 ^ m0 := (Nat.le_self_pow (by decide : 6 ≠ 0) K).trans hs_K
      exact h1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right m0 (by omega)))
    have hprim : (∏ q ∈ Ssmall, q) ≤ 2 ^ (m0 * 2 ^ m0) := by
      calc (∏ q ∈ Ssmall, q) ≤ (2 ^ m0) ^ (2 ^ m0) := primorial_le_pow (2 ^ m0) (by omega)
        _ = 2 ^ (m0 * 2 ^ m0) := (pow_mul 2 m0 (2 ^ m0)).symm
    have hpad_le : Ppad ≤ 2 ^ (m0 * 2 ^ m0) := by
      have h1 : 2 * 2 ^ (m0 + t) = 2 ^ (m0 + t + 1) := by rw [pow_succ]; ring
      have h2 : m0 + t + 1 ≤ m0 * 2 ^ m0 := by
        have : m0 + t + 1 ≤ 2 * m0 := by omega
        calc m0 + t + 1 ≤ 2 * m0 := this
          _ = m0 * 2 := by ring
          _ ≤ m0 * 2 ^ m0 := Nat.mul_le_mul_left m0 (by omega)
      exact hPpad_le.trans (h1 ▸ Nat.pow_le_pow_right (by decide) h2)
    calc K * Dp = K * (Ppad * ∏ q ∈ Ssmall, q) := by rw [hDp_eq]
      _ ≤ 2 ^ (m0 * 2 ^ m0) * (2 ^ (m0 * 2 ^ m0) * 2 ^ (m0 * 2 ^ m0)) :=
          Nat.mul_le_mul hK_le (Nat.mul_le_mul hpad_le hprim)
      _ = 2 ^ (m0 * 2 ^ m0 + (m0 * 2 ^ m0 + m0 * 2 ^ m0)) := by
          rw [← pow_add 2 (m0 * 2 ^ m0) (m0 * 2 ^ m0), ← pow_add 2 (m0 * 2 ^ m0)]
      _ = 2 ^ (3 * m0 * 2 ^ m0) := by congr 1; ring
  have hXp_le : (K * Dp) ^ 16 ≤ 2 ^ (48 * m0 * 2 ^ m0) := by
    calc (K * Dp) ^ 16 ≤ (2 ^ (3 * m0 * 2 ^ m0)) ^ 16 := Nat.pow_le_pow_left hKDp_le 16
      _ = 2 ^ (48 * m0 * 2 ^ m0) := by rw [← pow_mul]; congr 1; ring
  let Mp := 12 * m0 * 2 ^ m0
  have hRp4_le : (K * Dp) ^ 4 ≤ 2 ^ Mp := by
    calc (K * Dp) ^ 4 ≤ (2 ^ (3 * m0 * 2 ^ m0)) ^ 4 := Nat.pow_le_pow_left hKDp_le 4
      _ = 2 ^ Mp := by rw [← pow_mul]; congr 1; dsimp [Mp]; ring
  have hlogXp : Real.log (((K * Dp) ^ 16 : ℕ) : ℝ) ≤ 48 * (m0 : ℝ) * ((2 ^ m0 : ℕ) : ℝ) := by
    have h1 : Real.log (((K * Dp) ^ 16 : ℕ) : ℝ) ≤ Real.log ((2 ^ (48 * m0 * 2 ^ m0) : ℕ) : ℝ) := by
      apply Real.log_le_log
      · have : 1 ≤ (K * Dp) ^ 16 := one_le_pow₀ (Nat.mul_pos (by omega) hDp_pos)
        exact_mod_cast (show 0 < (K * Dp) ^ 16 by omega)
      · exact_mod_cast hXp_le
    have h2 := log_pow_two_le (48 * m0 * 2 ^ m0)
    have hcast : ((48 * m0 * 2 ^ m0 : ℕ) : ℝ) = 48 * (m0 : ℝ) * ((2 ^ m0 : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1, h2, hcast]
  have hP2_odd : Odd P2 := hP2.odd_of_ne_two (by omega)
  have hAvoid : ∀ p : ℕ, p.Prime → p ≡ ap [MOD Dp] →
      ∀ q ∈ (geom p P2).primeFactors, 2 ^ m0 < q ∧ ¬ q ∣ Dp := by
    intro p _ hpMod q hqpf
    have hqpr := Nat.prime_of_mem_primeFactors hqpf
    have hqdiv := Nat.dvd_of_mem_primeFactors hqpf
    have hnot_Sp : q ∉ Sp := by
      intro hqSp
      have hpq : p ≡ resP q [MOD q] := by
        have h1 := hpMod.of_dvd (dvd_prod_of_mem (fun x => x ^ 1) hqSp)
        have h2 := hap_mod q hqSp
        simpa only [pow_one] using h1.trans h2
      dsimp [resP] at hpq
      split_ifs at hpq with h3 hP
      · rw [h3] at hpq hqdiv
        exact not_dvd_geom_of_modEq_neg_one hP2_odd (by decide : Nat.Prime 3)
          (dvd_succ_of_modEq_pred (by decide) hpq) hqdiv
      · exact not_dvd_geom_of_modEq_neg_one hP2_odd hqpr
          (dvd_succ_of_modEq_pred hqpr.pos hpq) hqdiv
      · have hneP2 : q ≠ P2 := fun h => hP (Or.inl h)
        have hnd : ¬ q ∣ P2 := fun hd => hneP2 ((Nat.prime_dvd_prime_iff_eq hqpr hP2).mp hd)
        exact not_dvd_geom_of_modEq_one hpq hnd hqdiv
    have hqndDp : ¬ q ∣ Dp := fun hd =>
      hnot_Sp ((prime_dvd_prod_prime_pow_iff hSp_pr (fun _ _ => le_rfl) hqpr).mp hd)
    refine ⟨?_, hqndDp⟩
    by_contra! hle
    exact hnot_Sp (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩))
  have hZR4 : 2 ^ (m0 + t) ≤ (K * Dp) ^ 4 := by
    have h1 : 2 ^ (m0 + t) ≤ Dp := hDp_ge_Z.le
    have h2 : Dp ≤ K * Dp := Nat.le_mul_of_pos_left Dp (by omega)
    have h3 : K * Dp ≤ (K * Dp) ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) (K * Dp)
    exact h1.trans (h2.trans h3)
  have hcube_small : 48 * (P2 : ℝ) * Real.log (((K * Dp) ^ 16 : ℕ) : ℝ) ≤ ((2 ^ m0 : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlogXp (show (0 : ℝ) ≤ 48 * (P2 : ℝ) by positivity)
    have h2 : 48 * (P2 : ℝ) * (48 * (m0 : ℝ) * ((2 ^ m0 : ℕ) : ℝ)) ≤
        (2400 * (P2 : ℝ) * (m0 : ℝ)) * ((2 ^ m0 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ (P2 : ℝ) * (m0 : ℝ) * ((2 ^ m0 : ℕ) : ℝ) := by positivity
      linarith only [hnn]
    have h3 := mul_le_mul_of_nonneg_right hs_cube (show (0 : ℝ) ≤ ((2 ^ m0 : ℕ) : ℝ) by positivity)
    have hsq : ((2 ^ m0 : ℕ) : ℝ) * ((2 ^ m0 : ℕ) : ℝ) = ((2 ^ m0 : ℕ) : ℝ) ^ 2 := by ring
    linarith only [h1, h2, h3, hsq]
  have hN_small : (N : ℝ) * (1200 * (P2 : ℝ) ^ 2) * Real.log (((K * Dp) ^ 16 : ℕ) : ℝ) ≤
      ((K * Dp : ℕ) : ℝ) ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hlogXp (show (0 : ℝ) ≤ (N : ℝ) * (1200 * (P2 : ℝ) ^ 2) by positivity)
    have h2 : (N : ℝ) * (1200 * (P2 : ℝ) ^ 2) * (48 * (m0 : ℝ) * ((2 ^ m0 : ℕ) : ℝ)) ≤
        ((N : ℝ) * (60000 * (P2 : ℝ) ^ 2) * (m0 : ℝ)) * ((2 ^ m0 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ (N : ℝ) * (P2 : ℝ) ^ 2 * (m0 : ℝ) * ((2 ^ m0 : ℕ) : ℝ) := by positivity
      linarith only [hnn]
    have h3 := mul_le_mul_of_nonneg_right hs_N (show (0 : ℝ) ≤ ((2 ^ m0 : ℕ) : ℝ) by positivity)
    have h4 : 2 ^ (m0 + t) * 2 ^ m0 ≤ (K * Dp) ^ 4 := by
      have hDp_le : Dp ≤ K * Dp := Nat.le_mul_of_pos_left Dp (by omega)
      have hZ_le : 2 ^ (m0 + t) ≤ K * Dp := hDp_ge_Z.le.trans hDp_le
      have hm0_le : 2 ^ m0 ≤ 2 ^ (m0 + t) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right m0 t)
      calc 2 ^ (m0 + t) * 2 ^ m0 ≤ (K * Dp) * (K * Dp) := Nat.mul_le_mul hZ_le (hm0_le.trans hZ_le)
        _ = (K * Dp) ^ 2 := by ring
        _ ≤ (K * Dp) ^ 4 := Nat.pow_le_pow_right (Nat.mul_pos (by omega) hDp_pos) (by decide)
    have h4r : ((2 ^ (m0 + t) : ℕ) : ℝ) * ((2 ^ m0 : ℕ) : ℝ) ≤ ((K * Dp : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast h4
    linarith only [h1, h2, h3, h4r]
  have hm0_le_Mp : m0 ≤ Mp := by
    dsimp [Mp]
    calc m0 = 1 * m0 * 1 := by ring
      _ ≤ 12 * m0 * 2 ^ m0 := Nat.mul_le_mul (Nat.mul_le_mul (by decide) le_rfl) (by omega)
  obtain ⟨S, hScard, hSprop, hScop⟩ :=
    select_A1_T_family (N := N) hC hG hK hKC hDp_pos hap_cop hP2.two_le hE hs_K
      (by omega : P2 < 2 ^ m0) hZR4 hm0_le_Mp hRp4_le
      (by have : P2 ≤ 2 ^ m0 := by omega
          exact this.trans ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right m0 t)).trans
            (hZR4.trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hDp_pos) (by decide)))))
      hAvoid hs_win hcube_small hs_Z hN_small
  have hNsplit : S.card = Rmul * C + C := by
    rw [hScard]; dsimp [N]; ring
  obtain ⟨A1, T, hAT_eq, hAT_disj, hA1_card, hT_card⟩ := exists_subset_split hNsplit
  refine ⟨A1, T, hAT_disj, hA1_card, hT_card, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hAT_eq] at hp
    obtain ⟨hpr, hpgt, hple, hpMod, _, _, _, _⟩ := hSprop p hp
    have hsqrt : Nat.sqrt ((K * Dp) ^ 16) = (K * Dp) ^ 8 := sqrt_pow_sixteen (K * Dp)
    have hp_gtZ : 2 ^ (m0 + t) < p := by
      rw [hsqrt] at hpgt
      have h1 : Dp ≤ (K * Dp) ^ 8 :=
        (Nat.le_mul_of_pos_left Dp (by omega)).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
      exact hDp_ge_Z.trans_le (h1.trans hpgt.le)
    have hmem3 : 3 ∈ Sp := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩)
    have hmemP1 : P1 ∈ Sp := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), hP1⟩)
    have hmemP2 : P2 ∈ Sp := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), hP2⟩)
    have hmemPs : Pstar ∈ Sp := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), hPstar⟩)
    have hmod_at : ∀ q ∈ Sp, p ≡ resP q [MOD q] := fun q hq => by
      have h1 := hpMod.of_dvd (dvd_prod_of_mem (fun x => x ^ 1) hq)
      simpa only [pow_one] using h1.trans (hap_mod q hq)
    have hm3 : Nat.mod p 3 = 2 := by
      have h := hmod_at 3 hmem3
      simp only [resP, ↓reduceIte] at h
      exact h
    have hmP1 : p ≡ 1 [MOD P1] := by
      have h := hmod_at P1 hmemP1
      have hne3 : P1 ≠ 3 := by omega
      have hneP : ¬ (P1 = P2 ∨ P1 = Pstar) := by omega
      simp only [resP, hne3, hneP, ↓reduceIte] at h
      exact h
    have hmP2 : p ≡ P2 - 1 [MOD P2] := by
      have h := hmod_at P2 hmemP2
      have hne3 : P2 ≠ 3 := by omega
      simp only [resP, hne3, true_or, ↓reduceIte] at h
      exact h
    have hmPs : p ≡ Pstar - 1 [MOD Pstar] := by
      have h := hmod_at Pstar hmemPs
      have hne3 : Pstar ≠ 3 := by omega
      simp only [resP, hne3, or_true, ↓reduceIte] at h
      exact h
    exact ⟨hpr, hp_gtZ, hple.trans hXp_le, hm3, hmP1, hmP2, hmPs⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [hAT_eq] at hp₁ hp₂
    exact hScop p₁ hp₁ p₂ hp₂ hne
  · intro q hq
    rw [hAT_eq] at hq ⊢
    obtain ⟨p, hpS, hqp, hval⟩ := factor_pow_coprime_prod (S := S) (f := fun p => geom p P2)
      (fun _ _ => geom_pos hP2.pos) hScop hq
    obtain ⟨_, _, _, hpMod, hqrough, hqexp, _, _⟩ := hSprop p hpS
    have hqpr := Nat.prime_of_mem_primeFactors hqp
    have hqdiv := Nat.dvd_of_mem_primeFactors hqp
    have hmemP2 : P2 ∈ Sp := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), hP2⟩)
    have hmP2 : p ≡ P2 - 1 [MOD P2] := by
      have h := (hpMod.of_dvd (dvd_prod_of_mem (fun x => x ^ 1) hmemP2)).trans (hap_mod P2 hmemP2)
      have hne3 : P2 ≠ 3 := by omega
      simpa only [pow_one, resP, hne3, true_or, ↓reduceIte] using h
    have hneP2 : q ≠ P2 := fun heq =>
      not_dvd_geom_of_modEq_neg_one hP2_odd hP2 (dvd_succ_of_modEq_pred hP2.pos hmP2) (heq ▸ hqdiv)
    have hP2dvd : P2 ∣ q - 1 := by
      rcases geom_prime_dvd_cases hP2 hqpr (hSprop p hpS).1.pos hqdiv with h | h
      · exact absurd h hneP2
      · exact h.2.1
    exact ⟨(hqrough q hqp).1, hP2dvd, hval ▸ hqexp q hqp⟩
  · rw [hAT_eq]
    have heach : ∀ p ∈ S, geom p P2 ≤ 2 ^ (49 * P2 * m0 * 2 ^ m0) := by
      intro p hp
      have hple : p ≤ 2 ^ (48 * m0 * 2 ^ m0) := (hSprop p hp).2.2.1.trans hXp_le
      have h1 : geom p P2 ≤ P2 * p ^ P2 := by
        calc geom p P2 = ∑ i ∈ range P2, p ^ i := rfl
          _ ≤ ∑ _i ∈ range P2, p ^ P2 := sum_le_sum fun i hi =>
              Nat.pow_le_pow_right (hSprop p hp).1.pos (mem_range.mp hi).le
          _ = P2 * p ^ P2 := by rw [sum_const, card_range, smul_eq_mul]
      have hP2_2 : P2 ≤ 2 ^ (P2 * m0 * 2 ^ m0) := by
        have hle1 : P2 ≤ P2 * (m0 * 2 ^ m0) := Nat.le_mul_of_pos_right P2 (Nat.mul_pos (by omega) (by omega))
        rw [← mul_assoc] at hle1
        exact hle1.trans Nat.lt_two_pow_self.le
      calc geom p P2 ≤ P2 * p ^ P2 := h1
        _ ≤ 2 ^ (P2 * m0 * 2 ^ m0) * (2 ^ (48 * m0 * 2 ^ m0)) ^ P2 :=
            Nat.mul_le_mul hP2_2 (Nat.pow_le_pow_left hple P2)
        _ = 2 ^ (P2 * m0 * 2 ^ m0 + 48 * m0 * 2 ^ m0 * P2) := by
            rw [← pow_mul, ← pow_add 2 (P2 * m0 * 2 ^ m0)]
        _ = 2 ^ (49 * P2 * m0 * 2 ^ m0) := by congr 1; ring
    calc (∏ p ∈ S, geom p P2) ≤ ∏ _p ∈ S, 2 ^ (49 * P2 * m0 * 2 ^ m0) := prod_le_prod heach
      _ = (2 ^ (49 * P2 * m0 * 2 ^ m0)) ^ S.card := prod_const _
      _ = 2 ^ (49 * P2 * m0 * 2 ^ m0 * N) := by rw [hScard, ← pow_mul]
      _ ≤ 2 ^ (P2 * (Rmul + 1) * B0 * 2 ^ me) := by
          apply Nat.pow_le_pow_right (by decide)
          have h2me : 2 ^ me = 1024 * m0 ^ 2 * 2 ^ m0 := by
            dsimp [me, m0]
            calc 2 ^ (2 ^ s + 2 * s + 10)
                = 2 ^ 10 * (2 ^ s) ^ 2 * 2 ^ (2 ^ s) := by
                  rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
              _ = 1024 * (2 ^ s) ^ 2 * 2 ^ (2 ^ s) := by norm_num
          rw [h2me]
          have hNle : N ≤ 2 * (Rmul + 1) * B0 * m0 := by
            dsimp [N, C]
            have : me ≤ 2 * m0 := hme_le
            calc (Rmul + 1) * (B0 * me) ≤ (Rmul + 1) * (B0 * (2 * m0)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
              _ = 2 * (Rmul + 1) * B0 * m0 := by ring
          have h1 : 49 * P2 * m0 * 2 ^ m0 * N ≤
              49 * P2 * m0 * 2 ^ m0 * (2 * (Rmul + 1) * B0 * m0) :=
            Nat.mul_le_mul_left _ hNle
          have h2 : 49 * P2 * m0 * 2 ^ m0 * (2 * (Rmul + 1) * B0 * m0) =
              98 * (P2 * (Rmul + 1) * B0 * m0 ^ 2 * 2 ^ m0) := by ring
          have h3 : P2 * (Rmul + 1) * B0 * (1024 * m0 ^ 2 * 2 ^ m0) =
              1024 * (P2 * (Rmul + 1) * B0 * m0 ^ 2 * 2 ^ m0) := by ring
          rw [h3]
          exact h1.trans (h2.le.trans (Nat.mul_le_mul_right _ (by decide : 98 ≤ 1024)))
  · rw [hAT_eq]
    have heach : ∀ p ∈ S, p ^ P2 ≤ 2 ^ (48 * P2 * m0 * 2 ^ m0) := by
      intro p hp
      have hple : p ≤ 2 ^ (48 * m0 * 2 ^ m0) := (hSprop p hp).2.2.1.trans hXp_le
      calc p ^ P2 ≤ (2 ^ (48 * m0 * 2 ^ m0)) ^ P2 := Nat.pow_le_pow_left hple P2
        _ = 2 ^ (48 * P2 * m0 * 2 ^ m0) := by rw [← pow_mul]; congr 1; ring
    calc (∏ p ∈ S, p ^ P2) ≤ ∏ _p ∈ S, 2 ^ (48 * P2 * m0 * 2 ^ m0) := prod_le_prod heach
      _ = 2 ^ (48 * P2 * m0 * 2 ^ m0 * N) := by rw [prod_const, hScard, ← pow_mul]
      _ ≤ 2 ^ (P2 * (Rmul + 1) * B0 * 2 ^ me) := by
          apply Nat.pow_le_pow_right (by decide)
          have h2me : 2 ^ me = 1024 * m0 ^ 2 * 2 ^ m0 := by
            dsimp [me, m0]
            calc 2 ^ (2 ^ s + 2 * s + 10)
                = 2 ^ 10 * (2 ^ s) ^ 2 * 2 ^ (2 ^ s) := by
                  rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
              _ = 1024 * (2 ^ s) ^ 2 * 2 ^ (2 ^ s) := by norm_num
          rw [h2me]
          have hNle : N ≤ 2 * (Rmul + 1) * B0 * m0 := by
            dsimp [N, C]
            calc (Rmul + 1) * (B0 * me) ≤ (Rmul + 1) * (B0 * (2 * m0)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hme_le)
              _ = 2 * (Rmul + 1) * B0 * m0 := by ring
          have h1 := Nat.mul_le_mul_left (48 * P2 * m0 * 2 ^ m0) hNle
          have h2 : 48 * P2 * m0 * 2 ^ m0 * (2 * (Rmul + 1) * B0 * m0) =
              96 * (P2 * (Rmul + 1) * B0 * m0 ^ 2 * 2 ^ m0) := by ring
          have h3 : P2 * (Rmul + 1) * B0 * (1024 * m0 ^ 2 * 2 ^ m0) =
              1024 * (P2 * (Rmul + 1) * B0 * m0 ^ 2 * 2 ^ m0) := by ring
          rw [h3]
          exact h1.trans (h2.le.trans (Nat.mul_le_mul_right _ (by decide : 96 ≤ 1024)))
  · rw [hAT_eq]
    have hpf_sub : (∏ p ∈ S, geom p P2).primeFactors ⊆ S.biUnion fun p => (geom p P2).primeFactors := by
      intro q hq
      obtain ⟨p, hpS, hqp, _⟩ := factor_pow_coprime_prod (S := S) (f := fun p => geom p P2)
        (fun _ _ => geom_pos hP2.pos) hScop hq
      exact mem_biUnion.mpr ⟨p, hpS, hqp⟩
    have hbiu : ∀ U : Finset ℕ,
        (∑ q ∈ U.biUnion (fun p => (geom p P2).primeFactors), (1 : ℝ) / (q : ℝ)) ≤
          ∑ p ∈ U, ∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ) := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | @insert x U hx ihU =>
        rw [biUnion_insert, sum_insert hx]
        have hu := sum_union_inter (s₁ := (geom x P2).primeFactors)
          (s₂ := U.biUnion fun p => (geom p P2).primeFactors) (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))
        have hi : 0 ≤ ∑ q ∈ (geom x P2).primeFactors ∩
            U.biUnion (fun p => (geom p P2).primeFactors), (1 : ℝ) / (q : ℝ) :=
          sum_nonneg fun _ _ => by positivity
        linarith only [hu, hi, ihU]
    have hsum1 : (∑ q ∈ (∏ p ∈ S, geom p P2).primeFactors, (1 : ℝ) / (q : ℝ)) ≤
        (N : ℝ) * (200 * (P2 : ℝ) / ((2 ^ (m0 + t) : ℕ) : ℝ)) := by
      calc _ ≤ ∑ q ∈ S.biUnion (fun p => (geom p P2).primeFactors), (1 : ℝ) / (q : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hpf_sub (fun _ _ _ => by positivity)
        _ ≤ ∑ p ∈ S, ∑ q ∈ (geom p P2).primeFactors, (1 : ℝ) / (q : ℝ) := hbiu S
        _ ≤ ∑ _p ∈ S, 200 * (P2 : ℝ) / ((2 ^ (m0 + t) : ℕ) : ℝ) :=
            sum_le_sum fun p hp => (hSprop p hp).2.2.2.2.2.2.1
        _ = (N : ℝ) * (200 * (P2 : ℝ) / ((2 ^ (m0 + t) : ℕ) : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, hScard]
    have hZ_eq : ((2 ^ (m0 + t) : ℕ) : ℝ) =
        ((m0 : ℝ) ^ 3 * ((2 ^ me : ℕ) : ℝ)) / 1024 := by
      have hnat : 1024 * 2 ^ (m0 + t) = m0 ^ 3 * 2 ^ me := by
        dsimp [m0, me, t]
        calc 1024 * 2 ^ (2 ^ s + 5 * s)
            = 2 ^ (10 + 2 ^ s + 5 * s) := by
              rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add]; congr 1; omega
          _ = (2 ^ s) ^ 3 * 2 ^ (2 ^ s + 2 * s + 10) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
      have hcast : (1024 : ℝ) * ((2 ^ (m0 + t) : ℕ) : ℝ) = (m0 : ℝ) ^ 3 * ((2 ^ me : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith only [hcast]
    have hN_le : (N : ℝ) ≤ 2 * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) * (m0 : ℝ) := by
      have : N ≤ 2 * (Rmul + 1) * B0 * m0 := by
        dsimp [N, C]
        calc (Rmul + 1) * (B0 * me) ≤ (Rmul + 1) * (B0 * (2 * m0)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hme_le)
          _ = 2 * (Rmul + 1) * B0 * m0 := by ring
      exact_mod_cast this
    have hm0_pos : (0 : ℝ) < m0 := by exact_mod_cast (show 0 < m0 by omega)
    have h2me_pos : (0 : ℝ) < ((2 ^ me : ℕ) : ℝ) := by positivity
    calc (∑ q ∈ (∏ p ∈ S, geom p P2).primeFactors, (1 : ℝ) / (q : ℝ))
        ≤ (N : ℝ) * (200 * (P2 : ℝ) / ((2 ^ (m0 + t) : ℕ) : ℝ)) := hsum1
      _ ≤ (2 * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) * (m0 : ℝ)) *
            (200 * (P2 : ℝ) / (((m0 : ℝ) ^ 3 * ((2 ^ me : ℕ) : ℝ)) / 1024)) := by
          rw [hZ_eq]
          exact mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = (400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
            (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)) := by
          field_simp [hm0_pos.ne', h2me_pos.ne']
          ring
  · rw [hAT_eq]
    have hpf_sub : (∏ p ∈ S, geom p P2).primeFactors ⊆ S.biUnion fun p => (geom p P2).primeFactors := by
      intro q hq
      obtain ⟨p, hpS, hqp, _⟩ := factor_pow_coprime_prod (S := S) (f := fun p => geom p P2)
        (fun _ _ => geom_pos hP2.pos) hScop hq
      exact mem_biUnion.mpr ⟨p, hpS, hqp⟩
    have hlogM : Real.log ((Mp : ℝ) / (m0 : ℝ)) + 1 ≤ (m0 : ℝ) + 4 := by
      have hdiv : (Mp : ℝ) / (m0 : ℝ) = 12 * ((2 ^ m0 : ℕ) : ℝ) := by
        have hm0_pos : (0 : ℝ) < m0 := by exact_mod_cast (show 0 < m0 by omega)
        dsimp [Mp]; push_cast; field_simp [hm0_pos.ne']
      rw [hdiv, Real.log_mul (by norm_num) (by positivity)]
      have h12 : Real.log 12 ≤ 3 := by
        have : (12 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
        have h := Real.log_le_log (by norm_num) this
        rw [Real.log_pow] at h
        push_cast at h
        linarith only [h, Real.log_two_lt_d9]
      linarith only [h12, log_pow_two_le m0]
    have heach : ∀ p ∈ S, ((geom p P2).primeFactors.card : ℝ) ≤ 1000 * (P2 : ℝ) * (m0 : ℝ) := by
      intro p hp
      have h1 := (hSprop p hp).2.2.2.2.2.2.2
      have hP2_p1 : ((P2 + 1 : ℕ) : ℝ) ≤ 2 * (P2 : ℝ) := by
        exact_mod_cast (show P2 + 1 ≤ 2 * P2 by have := hP2.two_le; omega)
      have hP2_m1 : ((P2 - 1 : ℕ) : ℝ) ≤ (P2 : ℝ) := by exact_mod_cast Nat.sub_le P2 1
      have hm0_32r : (32 : ℝ) ≤ m0 := by exact_mod_cast hm0_32
      have hP2_nn : (0 : ℝ) ≤ P2 := Nat.cast_nonneg P2
      have h2 : 600 * ((P2 - 1 : ℕ) : ℝ) * (Real.log ((Mp : ℝ) / (m0 : ℝ)) + 1) ≤
          600 * (P2 : ℝ) * ((m0 : ℝ) + 4) := by
        refine mul_le_mul (by linarith only [hP2_m1]) hlogM ?_ (by positivity)
        have hm0_pos : (0 : ℝ) < m0 := by linarith only [hm0_32r]
        have hle : (1 : ℝ) ≤ (Mp : ℝ) / (m0 : ℝ) :=
          (one_le_div hm0_pos).mpr (by exact_mod_cast hm0_le_Mp)
        linarith only [Real.log_nonneg hle]
      nlinarith only [h1, h2, hP2_p1, hm0_32r, hP2_nn]
    have hcard_le : (((∏ p ∈ S, geom p P2).primeFactors.card : ℝ)) ≤
        (N : ℝ) * (1000 * (P2 : ℝ) * (m0 : ℝ)) := by
      have h1 : ((∏ p ∈ S, geom p P2).primeFactors.card : ℝ) ≤
          ∑ p ∈ S, ((geom p P2).primeFactors.card : ℝ) := by
        exact_mod_cast (card_le_card hpf_sub).trans card_biUnion_le
      calc _ ≤ ∑ _p ∈ S, 1000 * (P2 : ℝ) * (m0 : ℝ) := h1.trans (sum_le_sum heach)
        _ = (N : ℝ) * (1000 * (P2 : ℝ) * (m0 : ℝ)) := by rw [sum_const, nsmul_eq_mul, hScard]
    have hN_le : (N : ℝ) ≤ 2 * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) * (m0 : ℝ) := by
      have : N ≤ 2 * (Rmul + 1) * B0 * m0 := by
        dsimp [N, C]
        calc (Rmul + 1) * (B0 * me) ≤ (Rmul + 1) * (B0 * (2 * m0)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hme_le)
          _ = 2 * (Rmul + 1) * B0 * m0 := by ring
      exact_mod_cast this
    have hmul := mul_le_mul_of_nonneg_right hN_le (show (0 : ℝ) ≤ 1000 * (P2 : ℝ) * (m0 : ℝ) by positivity)
    have hre : 2 * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) * (m0 : ℝ) * (1000 * (P2 : ℝ) * (m0 : ℝ)) =
        2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) * (m0 : ℝ) ^ 2 := by ring
    linarith only [hcard_le, hmul, hre]

theorem step3_build_Q1 {C_grh : ℝ} {K : ℕ} (hC : 0 < C_grh) (hG : GrhBound C_grh)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C_grh + 1) ^ 2 ≤ K)
    {j Q0 L0 M0 P1 P2 P3 Pstar me C L1 : ℕ} {A0 A1 T : Finset ℕ} {sigAT : ℕ}
    (hj : 0 < j) (hQ0_gt3 : 3 < Q0)
    (hA0 : ∀ p ∈ A0, p.Prime ∧ 2 * j + 2 < p ∧ p < Q0)
    (hQ0 : Q0.Prime) (hL0 : L0.Prime) (hQ0L0 : Q0 < L0) (hM0_odd : Odd M0) (hM0_2 : 2 ≤ M0)
    (hQ0_val : ∀ p ∈ A0, (geom Q0 M0).factorization p = L0 - 1)
    (hQ0_ord : ∀ p ∈ A0, ∀ h, 1 ≤ h → h ≤ j → Nat.mod (Q0 ^ h) p ≠ 1)
    (hP1 : P1.Prime) (hP2 : P2.Prime) (hP3 : P3.Prime) (hPstar : Pstar.Prime)
    (hL0P1 : L0 < P1) (hM0P1 : M0 < P1) (hP1P2 : P1 < P2) (hP2P3 : P2 < P3) (hP3Ps : P3 < Pstar)
    (h5P1 : 5 < P1) (hE : 4 * (M0 * P1 + 1) ≤ Pstar - 1)
    (hA1T_disj : Disjoint A1 T)
    (hA1T_prop : ∀ p ∈ A1 ∪ T, p.Prime ∧ 2 ^ me < p ∧ p ≡ 1 [MOD P1] ∧ p ≡ P2 - 1 [MOD P2])
    (hsigAT_pos : 0 < sigAT)
    (hsigAT_pf : ∀ q ∈ sigAT.primeFactors, 2 ^ me < q ∧ P2 ∣ q - 1)
    (hP1_sigA0 : (∏ p ∈ A0, geom p L0) < P1)
    (hL1_ge : 3 ≤ L1)
    (hme_K : K ^ 6 ≤ 2 ^ me) (hme_M1 : M0 * P1 < 2 ^ me) (hme_Ps : Pstar < 2 ^ me)
    (hsigAT_le : sigAT ≤ 2 ^ (L1 * me * 2 ^ me))
    (hA1T_pow_le : (∏ p ∈ A1 ∪ T, p ^ P2) ≤ 2 ^ (L1 * me * 2 ^ me))
    (hKA0_le : K * (∏ p ∈ A0, p ^ L0) ≤ 2 ^ (me * 2 ^ me))
    (hcube1 : 12 * ((M0 * P1 : ℕ) : ℝ) * (16 * ((5 * L1 : ℕ) : ℝ) * (me : ℝ)) ≤ ((2 ^ me : ℕ) : ℝ))
    (hlog1 : 4 * (Real.log (4 * ((5 * L1 : ℕ) : ℝ)) + 1) ≤ (me : ℝ))
    (hC1 : 4 * ((M0 * P1 + 1 : ℕ) : ℝ) + 144 * ((M0 * P1 - 1 : ℕ) : ℝ) * (me : ℝ) ≤ (C : ℝ) / 8)
    (hT_ne : T.Nonempty) :
    let M1 := M0 * P1
    let sigA0 := ∏ p ∈ A0, geom p L0
    let L1' := 5 * L1
    ∃ Q1 w1 : ℕ, Q1.Prime ∧ 2 ^ me < Q1 ∧ Q1 ≤ 2 ^ (16 * L1' * me * 2 ^ me) ∧
      Q1 ∉ A0 ∧ Q1 ∉ A1 ∧ Q1 ∉ T ∧ Q1 ∉ sigA0.primeFactors ∧ Q1 ∉ sigAT.primeFactors ∧
      Nat.mod Q1 3 = 2 ∧ Q1 ≡ 1 [MOD P3] ∧ Q1 ≡ Pstar - 1 [MOD Pstar] ∧
      (∀ p ∈ A0, (geom Q1 M1).factorization p = L0 - 1 ∧ ∀ h, 1 ≤ h → h ≤ j → Nat.mod (Q1 ^ h) p ≠ 1) ∧
      (∀ p ∈ A1, (geom Q1 M1).factorization p = P2 - 1 ∧ ∀ h, 1 ≤ h → h < P1 → Nat.mod (Q1 ^ h) p ≠ 1) ∧
      (∀ t' ∈ T, ¬ t' ∣ geom Q1 M1) ∧
      (∀ q ∈ sigA0.primeFactors, Q1 ≡ q - 1 [MOD q] ∧ ¬ q ∣ geom Q1 M1) ∧
      (∀ q ∈ sigAT.primeFactors, ¬ q ∣ geom Q1 M1) ∧
      (∏ p ∈ A0, p ^ (L0 - 1)) * (∏ p ∈ A1, p ^ (P2 - 1)) * w1 = geom Q1 M1 ∧
      w1 ≠ 0 ∧
      (∀ q ∈ w1.primeFactors, 2 ^ me < q ∧ q ∉ A0 ∧ q ∉ A1 ∧ q ∉ T ∧
        q ∉ sigA0.primeFactors ∧ q ∉ sigAT.primeFactors ∧ q ≠ Q1 ∧ w1.factorization q < Pstar - 1) ∧
      (w1.primeFactors.card : ℝ) ≤ (C : ℝ) / 8 ∧
      w1 ≤ 2 ^ (17 * M1 * L1' * me * 2 ^ me) := by
  classical
  dsimp only
  let M1 := M0 * P1
  let sigA0 := ∏ p ∈ A0, geom p L0
  let L1' := 5 * L1
  have hM1_odd : Odd M1 := hM0_odd.mul (hP1.odd_of_ne_two (by omega))
  have hM1_pos : 0 < M1 := Nat.mul_pos (by omega) hP1.pos
  have hP2_sub1 : 1 ≤ P2 - 1 := by have := hP2.two_le; omega
  have hL0_sub1 : 1 ≤ L0 - 1 := by have := hL0.two_le; omega
  have hme_pos : 0 < me := by
    by_contra h0
    have hm0 : me = 0 := by omega
    rw [hm0, pow_zero] at hme_Ps
    omega
  have huA1_ex : ∀ p : ℕ, ∃ u : ℕ, p ∈ A1 →
      u.Coprime (p ^ P2) ∧ p ^ (P2 - 1) ∣ geom u P1 ∧ ¬ p ^ P2 ∣ geom u P1 ∧
        (geom u P1).factorization p = P2 - 1 ∧ ∀ h, 1 ≤ h → h < P1 → Nat.mod (u ^ h) p ≠ 1 := by
    intro p
    by_cases hp : p ∈ A1
    · have hp_pr := (hA1T_prop p (mem_union_left _ hp)).1
      have hp_mod := (hA1T_prop p (mem_union_left _ hp)).2.2.1
      have hP1dvd : P1 ∣ p - 1 := (Nat.modEq_iff_dvd' hp_pr.one_lt.le).mp hp_mod.symm
      obtain ⟨u, h1, h2, h3, h4, h5⟩ := hensel_geom_lift hP1 hp_pr hP1dvd hP2_sub1
      rw [Nat.sub_add_cancel hP2.one_lt.le] at h1 h3
      exact ⟨u, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose uA1 huA1 using huA1_ex
  let Ssmall := (range (2 ^ me + 1)).filter Nat.Prime
  let Srest := A0 ∪ A1 ∪ T ∪ sigAT.primeFactors
  let S1 := Ssmall ∪ Srest
  have hS1_pr : ∀ q ∈ S1, q.Prime := by
    intro q hq
    simp only [S1, Ssmall, Srest, mem_union, mem_filter] at hq
    rcases hq with ⟨_, hpr⟩ | (((hq | hq) | hq) | hq)
    · exact hpr
    · exact (hA0 q hq).1
    · exact (hA1T_prop q (mem_union_left _ hq)).1
    · exact (hA1T_prop q (mem_union_right _ hq)).1
    · exact Nat.prime_of_mem_primeFactors hq
  have hA0_lt_small : ∀ p ∈ A0, p < 2 ^ me := fun p hp => by
    have := (hA0 p hp).2.2; omega
  have hA0_disj_A1 : Disjoint A0 A1 := disjoint_left.mpr fun p hp0 hp1 => by
    have := hA0_lt_small p hp0
    have := (hA1T_prop p (mem_union_left _ hp1)).2.1
    omega
  have hA0_disj_T : Disjoint A0 T := disjoint_left.mpr fun p hp0 hpT => by
    have := hA0_lt_small p hp0
    have := (hA1T_prop p (mem_union_right _ hpT)).2.1
    omega
  have hA0_disj_sigAT : Disjoint A0 sigAT.primeFactors := disjoint_left.mpr fun p hp0 hq => by
    have := hA0_lt_small p hp0
    have := (hsigAT_pf p hq).1
    omega
  have hA1T_disj_sigAT : Disjoint (A1 ∪ T) sigAT.primeFactors := disjoint_left.mpr fun p hp1 hq => by
    have hpr := (hA1T_prop p hp1).1
    have hneg := (hA1T_prop p hp1).2.2.2
    have hpos_mod : p ≡ 1 [MOD P2] := ((Nat.modEq_iff_dvd' hpr.one_lt.le).mpr (hsigAT_pf p hq).2).symm
    have h2 : P2 - 1 ≡ 1 [MOD P2] := hneg.symm.trans hpos_mod
    have hdiv2 : P2 ∣ 2 := by
      have hadd := h2.add_right 1
      rw [Nat.sub_add_cancel hP2.one_lt.le] at hadd
      exact (hadd.dvd_iff (dvd_refl P2)).mp (dvd_refl P2)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
    omega
  have hsigA0_lt : ∀ q ∈ sigA0.primeFactors, q < P1 := fun q hq => by
    have hpos : 0 < sigA0 := prod_pos fun p _ => geom_pos hL0.pos
    exact (Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hq)).trans_lt hP1_sigA0
  have hsigA0_disj_A0 : Disjoint sigA0.primeFactors A0 := disjoint_left.mpr fun q hq hq0 => by
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqdiv := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hp0, hqp⟩ := (hqpr.prime.dvd_finsetProd_iff _).mp hqdiv
    have hqlt : q < L0 := (hA0 q hq0).2.2.trans hQ0L0
    rcases geom_prime_dvd_cases hL0 hqpr (hA0 p hp0).1.pos hqp with rfl | hdvd
    · omega
    · have := Nat.le_of_dvd (by have := hqpr.two_le; omega) hdvd.2.1
      omega
  let exp1 (q : ℕ) : ℕ :=
    if q ∈ A0 then L0 else if q ∈ A1 then P2 else 1
  let res1 (q : ℕ) : ℕ :=
    if q ∈ A0 then Q0
    else if q ∈ A1 then uA1 q
    else if q = 3 then 2
    else if q = P3 then 1
    else if q = 2 then 1
    else q - 1
  have hexp1_pos : ∀ q ∈ S1, 1 ≤ exp1 q := fun q _ => by
    dsimp [exp1]; split_ifs
    · exact hL0.one_lt.le
    · exact hP2.one_lt.le
    · exact le_rfl
  have hres1_cop : ∀ q ∈ S1, (res1 q).Coprime q := by
    intro q hq
    have hqpr := hS1_pr q hq
    dsimp [res1]
    split_ifs with h1 h2 h3 h4 h5
    · exact (Nat.coprime_primes hQ0 hqpr).mpr (by have := (hA0 q h1).2.2; omega)
    · exact (huA1 q h2).1.coprime_dvd_right (dvd_pow_self q hP2.ne_zero)
    · rw [h3]; decide
    · exact Nat.coprime_one_left q
    · exact Nat.coprime_one_left q
    · apply Nat.dvd_one.mp
      have h := Nat.dvd_sub (Nat.gcd_dvd_right (q - 1) q) (Nat.gcd_dvd_left (q - 1) q)
      rwa [show q - (q - 1) = 1 by have := hqpr.two_le; omega] at h
  obtain ⟨a1, ha1_cop, ha1_mod⟩ := crt_prime_powers S1 exp1 res1 hS1_pr hres1_cop
  let D1 := ∏ q ∈ S1, q ^ exp1 q
  have hD1_pos : 0 < D1 := prod_prime_pow_pos hS1_pr
  have hD1_gt_2me : 2 ^ me < D1 := by
    obtain ⟨t0, ht0⟩ := hT_ne
    have ht0S1 : t0 ∈ S1 := mem_union_right _ (mem_union_left _ (mem_union_right _ ht0))
    have ht0div : t0 ∣ D1 := (prime_dvd_prod_prime_pow_iff hS1_pr hexp1_pos (hS1_pr t0 ht0S1)).mpr ht0S1
    exact (hA1T_prop t0 (mem_union_right _ ht0)).2.1.trans_le (Nat.le_of_dvd hD1_pos ht0div)
  have hKD1_le : K * D1 ≤ 2 ^ (L1' * me * 2 ^ me) := by
    have hsplit : D1 ≤ (∏ q ∈ Ssmall, q) * (∏ q ∈ Srest, q ^ exp1 q) :=
      prod_union_prime_pow_le
        (fun q _ hqnot => by
          dsimp [exp1]
          have hna0 : q ∉ A0 := fun h => hqnot (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
          have hna1 : q ∉ A1 := fun h => hqnot (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
          simp [hna0, hna1])
        (fun q hq => (hS1_pr q hq).pos)
    have hrest_le : (∏ q ∈ Srest, q ^ exp1 q) ≤
        (∏ p ∈ A0, p ^ L0) * (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT := by
      have hd1 : Disjoint (A0 ∪ A1 ∪ T) sigAT.primeFactors := by
        rw [disjoint_union_left, disjoint_union_left]
        exact ⟨⟨hA0_disj_sigAT, disjoint_of_subset_left subset_union_left hA1T_disj_sigAT⟩,
          disjoint_of_subset_left subset_union_right hA1T_disj_sigAT⟩
      have hd2 : Disjoint (A0 ∪ A1) T := by
        rw [disjoint_union_left]; exact ⟨hA0_disj_T, hA1T_disj⟩
      dsimp [Srest]
      rw [prod_union hd1, prod_union hd2, prod_union hA0_disj_A1]
      have hA0_eq : (∏ p ∈ A0, p ^ exp1 p) = ∏ p ∈ A0, p ^ L0 :=
        prod_congr rfl fun p hp => by simp [exp1, hp]
      have hA1_le : (∏ p ∈ A1, p ^ exp1 p) ≤ ∏ p ∈ A1 ∪ T, p ^ P2 := by
        calc (∏ p ∈ A1, p ^ exp1 p) = ∏ p ∈ A1, p ^ P2 := prod_congr rfl fun p hp => by
              have hna0 : p ∉ A0 := disjoint_right.mp hA0_disj_A1 hp
              simp [exp1, hna0, hp]
          _ ≤ ∏ p ∈ A1 ∪ T, p ^ P2 := prod_le_prod_of_subset_of_one_le subset_union_left
              fun p hp _ => one_le_pow₀ (hA1T_prop p hp).1.pos
      have hT_le : (∏ t' ∈ T, t' ^ exp1 t') ≤ ∏ p ∈ A1 ∪ T, p ^ P2 := by
        calc (∏ t' ∈ T, t' ^ exp1 t') = ∏ t' ∈ T, t' := prod_congr rfl fun t' ht' => by
              have hna0 : t' ∉ A0 := disjoint_right.mp hA0_disj_T ht'
              have hna1 : t' ∉ A1 := disjoint_right.mp hA1T_disj ht'
              simp [exp1, hna0, hna1]
          _ ≤ ∏ t' ∈ T, t' ^ P2 := prod_le_prod fun t' ht' =>
              Nat.le_self_pow hP2.ne_zero t'
          _ ≤ ∏ p ∈ A1 ∪ T, p ^ P2 := prod_le_prod_of_subset_of_one_le subset_union_right
              fun p hp _ => one_le_pow₀ (hA1T_prop p hp).1.pos
      have hS_le : (∏ q ∈ sigAT.primeFactors, q ^ exp1 q) ≤ sigAT := by
        calc (∏ q ∈ sigAT.primeFactors, q ^ exp1 q) = ∏ q ∈ sigAT.primeFactors, q :=
              prod_congr rfl fun q hq => by
                have hna0 : q ∉ A0 := disjoint_right.mp hA0_disj_sigAT hq
                have hna1 : q ∉ A1 := disjoint_right.mp (disjoint_of_subset_left subset_union_left hA1T_disj_sigAT) hq
                simp [exp1, hna0, hna1]
          _ ≤ sigAT := Nat.le_of_dvd hsigAT_pos (Nat.prod_primeFactors_dvd sigAT)
      rw [hA0_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hA1_le) hT_le) hS_le
    have hprim : (∏ q ∈ Ssmall, q) ≤ 2 ^ (me * 2 ^ me) := by
      calc (∏ q ∈ Ssmall, q) ≤ (2 ^ me) ^ (2 ^ me) := primorial_le_pow (2 ^ me) (by omega)
        _ = 2 ^ (me * 2 ^ me) := (pow_mul 2 me (2 ^ me)).symm
    calc K * D1
        ≤ K * ((∏ q ∈ Ssmall, q) * ((∏ p ∈ A0, p ^ L0) * (∏ p ∈ A1 ∪ T, p ^ P2) *
            (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT)) :=
          Nat.mul_le_mul_left K (hsplit.trans (Nat.mul_le_mul_left _ hrest_le))
      _ = (K * (∏ p ∈ A0, p ^ L0)) * (∏ q ∈ Ssmall, q) *
            ((∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT) := by ring
      _ ≤ 2 ^ (me * 2 ^ me) * 2 ^ (me * 2 ^ me) *
            (2 ^ (L1 * me * 2 ^ me) * 2 ^ (L1 * me * 2 ^ me) * 2 ^ (L1 * me * 2 ^ me)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hKA0_le hprim)
            (Nat.mul_le_mul (Nat.mul_le_mul hA1T_pow_le hA1T_pow_le) hsigAT_le)
      _ = 2 ^ ((2 + 3 * L1) * me * 2 ^ me) := by
          rw [← pow_add 2 (me * 2 ^ me), ← pow_add 2 (L1 * me * 2 ^ me),
            ← pow_add 2 (L1 * me * 2 ^ me + L1 * me * 2 ^ me), ← pow_add 2]
          congr 1; ring
      _ ≤ 2 ^ (L1' * me * 2 ^ me) := by
          apply Nat.pow_le_pow_right (by decide)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [L1']; omega))
  let Mexp := 4 * L1' * me * 2 ^ me
  have hR1_4 : (K * D1) ^ 4 ≤ 2 ^ Mexp := by
    calc (K * D1) ^ 4 ≤ (2 ^ (L1' * me * 2 ^ me)) ^ 4 := Nat.pow_le_pow_left hKD1_le 4
      _ = 2 ^ Mexp := by rw [← pow_mul]; congr 1; dsimp [Mexp]; ring
  have hX1_le : (K * D1) ^ 16 ≤ 2 ^ (16 * L1' * me * 2 ^ me) := by
    calc (K * D1) ^ 16 ≤ (2 ^ (L1' * me * 2 ^ me)) ^ 16 := Nat.pow_le_pow_left hKD1_le 16
      _ = 2 ^ (16 * L1' * me * 2 ^ me) := by rw [← pow_mul]; congr 1; ring
  have hlogX1 : Real.log (((K * D1) ^ 16 : ℕ) : ℝ) ≤ 16 * (L1' : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
    have h1 : Real.log (((K * D1) ^ 16 : ℕ) : ℝ) ≤ Real.log ((2 ^ (16 * L1' * me * 2 ^ me) : ℕ) : ℝ) := by
      apply Real.log_le_log
      · have : 1 ≤ (K * D1) ^ 16 := one_le_pow₀ (Nat.mul_pos (by omega) hD1_pos)
        exact_mod_cast (show 0 < (K * D1) ^ 16 by omega)
      · exact_mod_cast hX1_le
    have h2 := log_pow_two_le (16 * L1' * me * 2 ^ me)
    have hcast : ((16 * L1' * me * 2 ^ me : ℕ) : ℝ) =
        16 * (L1' : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1, h2, hcast]
  have hYR4 : 2 ^ me ≤ (K * D1) ^ 4 :=
    hD1_gt_2me.le.trans ((Nat.le_mul_of_pos_left D1 (by omega)).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  have hcube_small : 12 * (M1 : ℝ) * Real.log (((K * D1) ^ 16 : ℕ) : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlogX1 (show (0 : ℝ) ≤ 12 * (M1 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcube1 (show (0 : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) by positivity)
    have hre : 12 * (M1 : ℝ) * (16 * (L1' : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ)) =
        (12 * ((M0 * P1 : ℕ) : ℝ) * (16 * ((5 * L1 : ℕ) : ℝ) * (me : ℝ))) * ((2 ^ me : ℕ) : ℝ) := by
      dsimp [M1, L1']; ring
    have hsq : ((2 ^ me : ℕ) : ℝ) * ((2 ^ me : ℕ) : ℝ) = ((2 ^ me : ℕ) : ℝ) ^ 2 := by ring
    linarith only [h1, h2, hre, hsq]
  have hme_le_Mexp : me ≤ Mexp := by
    dsimp [Mexp, L1']
    have h1 : 1 ≤ 4 * (5 * L1) := by omega
    have h2 : 1 ≤ 2 ^ me := Nat.one_le_pow me 2 (by decide)
    calc me = 1 * me * 1 := by ring
      _ ≤ 4 * (5 * L1) * me * 2 ^ me := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  obtain ⟨Q1, hQ1_pr, hQ1_gt, hQ1_le, hQ1_mod, hQ1_exp, hQ1_omg⟩ :=
    select_geom_prime (d := M1) (E := Pstar - 1) (m := me) (M := Mexp)
      hC hG hK hKC hD1_pos ha1_cop hM1_pos hE hme_K hme_M1 hYR4 hme_le_Mexp hR1_4
      (hme_M1.le.trans (hYR4.trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hD1_pos) (by decide))))
      hcube_small
  have hsqrt : Nat.sqrt ((K * D1) ^ 16) = (K * D1) ^ 8 := sqrt_pow_sixteen (K * D1)
  have hD1_lt_Q1 : D1 < Q1 := by
    rw [hsqrt] at hQ1_gt
    have h1 : D1 ≤ (K * D1) ^ 8 :=
      (Nat.le_mul_of_pos_left D1 (by omega)).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
    exact h1.trans_lt hQ1_gt
  have hQ1_not_S1 : Q1 ∉ S1 := fun h => by
    have hd : Q1 ∣ D1 := (prime_dvd_prod_prime_pow_iff hS1_pr hexp1_pos hQ1_pr).mpr h
    have := Nat.le_of_dvd hD1_pos hd
    omega
  have hmod_at : ∀ q ∈ S1, Q1 ≡ res1 q [MOD q ^ exp1 q] := fun q hq =>
    (hQ1_mod.of_dvd (dvd_prod_of_mem (fun x => x ^ exp1 x) hq)).trans (ha1_mod q hq)
  have hQ1_A0 : ∀ p ∈ A0, (geom Q1 M1).factorization p = L0 - 1 ∧
      ∀ h, 1 ≤ h → h ≤ j → Nat.mod (Q1 ^ h) p ≠ 1 := by
    intro p hp
    have hpS1 : p ∈ S1 := mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hp)))
    have hp_pr := (hA0 p hp).1
    have hmodp : Q1 ≡ Q0 [MOD p ^ L0] := by
      have h := hmod_at p hpS1
      simpa only [exp1, res1, hp, ↓reduceIte] using h
    have hmodp' : Q1 ≡ Q0 [MOD p ^ ((L0 - 1) + 1)] := by rwa [Nat.sub_add_cancel hL0.one_lt.le]
    have hval0 : (geom Q1 M0).factorization p = L0 - 1 :=
      geom_exact_val_of_modEq hp_pr (by omega) hmodp' (hQ0_val p hp)
    have hpdiv0 : p ∣ geom Q1 M0 :=
      (dvd_pow_self p (by omega : L0 - 1 ≠ 0)).trans
        ((hp_pr.pow_dvd_iff_le_factorization (geom_pos (by omega)).ne').mpr hval0.ge)
    have hndP1 : ¬ p ∣ P1 := fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hP1).mp hd
      have := (hA0 p hp).2.2; omega
    have hval1 : (geom Q1 M1).factorization p = L0 - 1 :=
      geom_mul_exact_val hp_pr (by omega) hP1.pos hpdiv0 hval0 hndP1
    refine ⟨hval1, fun h hh1 hhj heq => ?_⟩
    have hmod1 : Q1 ≡ Q0 [MOD p] := hmodp.of_dvd (dvd_pow_self p hL0.ne_zero)
    have hpow : Q1 ^ h ≡ Q0 ^ h [MOD p] := hmod1.pow h
    exact hQ0_ord p hp h hh1 hhj (Eq.trans hpow.symm heq)
  have hQ1_A1 : ∀ p ∈ A1, (geom Q1 M1).factorization p = P2 - 1 ∧
      ∀ h, 1 ≤ h → h < P1 → Nat.mod (Q1 ^ h) p ≠ 1 := by
    intro p hp
    have hpS1 : p ∈ S1 := mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hp)))
    have hp_pr := (hA1T_prop p (mem_union_left _ hp)).1
    have hna0 : p ∉ A0 := disjoint_right.mp hA0_disj_A1 hp
    have hmodp : Q1 ≡ uA1 p [MOD p ^ P2] := by
      have h := hmod_at p hpS1
      simpa only [exp1, res1, hna0, hp, ↓reduceIte] using h
    have hmodp' : Q1 ≡ uA1 p [MOD p ^ ((P2 - 1) + 1)] := by rwa [Nat.sub_add_cancel hP2.one_lt.le]
    have hval0 : (geom Q1 P1).factorization p = P2 - 1 :=
      geom_exact_val_of_modEq hp_pr hP1.pos hmodp' (huA1 p hp).2.2.2.1
    have hpdiv0 : p ∣ geom Q1 P1 :=
      (dvd_pow_self p (by omega : P2 - 1 ≠ 0)).trans
        ((hp_pr.pow_dvd_iff_le_factorization (geom_pos hP1.pos).ne').mpr hval0.ge)
    have hndM0 : ¬ p ∣ M0 := fun hd => by
      have hle := Nat.le_of_dvd (by omega) hd
      have := (hA1T_prop p (mem_union_left _ hp)).2.1
      omega
    have hval1 : (geom Q1 M1).factorization p = P2 - 1 := by
      have hcomm : M1 = P1 * M0 := mul_comm M0 P1
      rw [hcomm]
      exact geom_mul_exact_val hp_pr hP1.pos (by omega) hpdiv0 hval0 hndM0
    refine ⟨hval1, fun h hh1 hhj heq => ?_⟩
    have hmod1 : Q1 ≡ uA1 p [MOD p] := hmodp.of_dvd (dvd_pow_self p hP2.ne_zero)
    have hpow : Q1 ^ h ≡ (uA1 p) ^ h [MOD p] := hmod1.pow h
    exact (huA1 p hp).2.2.2.2 h hh1 hhj (Eq.trans hpow.symm heq)
  have hQ1_other_ndvd : ∀ q ∈ S1, q ∉ A0 → q ∉ A1 → ¬ q ∣ geom Q1 M1 := by
    intro q hqS1 hna0 hna1
    have hqpr := hS1_pr q hqS1
    have hmodq : Q1 ≡ res1 q [MOD q] := by
      have h := hmod_at q hqS1
      simpa only [exp1, hna0, hna1, ↓reduceIte, pow_one] using h
    dsimp [res1] at hmodq
    simp only [hna0, hna1, ↓reduceIte] at hmodq
    split_ifs at hmodq with h3 hP3_eq h2
    · rw [h3] at hmodq ⊢
      exact not_dvd_geom_of_modEq_neg_one hM1_odd (by decide : Nat.Prime 3)
        (dvd_succ_of_modEq_pred (by decide) hmodq)
    · rw [hP3_eq] at hmodq ⊢
      have hnd : ¬ P3 ∣ M1 := by
        intro hd
        rcases hP3.dvd_mul.mp hd with h | h
        · have := Nat.le_of_dvd (by omega) h; omega
        · have heq := (Nat.prime_dvd_prime_iff_eq hP3 hP1).mp h; omega
      exact not_dvd_geom_of_modEq_one hmodq hnd
    · rw [h2] at hmodq ⊢
      have hnd : ¬ 2 ∣ M1 := fun h => by obtain ⟨k, hk⟩ := hM1_odd; obtain ⟨m, hm⟩ := h; omega
      exact not_dvd_geom_of_modEq_one hmodq hnd
    · exact not_dvd_geom_of_modEq_neg_one hM1_odd hqpr (dvd_succ_of_modEq_pred hqpr.pos hmodq)
  let kdiv (p : ℕ) : ℕ := if p ∈ A0 then L0 - 1 else P2 - 1
  have hquot := exact_quot_of_factorization (G := geom Q1 M1) (T := A0 ∪ A1) (k := kdiv)
    (geom_pos hM1_pos).ne'
    (fun p hp => by rcases mem_union.mp hp with hp0 | hp1; exact (hA0 p hp0).1; exact (hA1T_prop p (mem_union_left _ hp1)).1)
    (fun p _ => by dsimp [kdiv]; split_ifs <;> omega)
    (fun p hp => by
      rcases mem_union.mp hp with hp0 | hp1
      · simp only [kdiv, hp0, ↓reduceIte]; exact (hQ1_A0 p hp0).1
      · have hna0 : p ∉ A0 := disjoint_right.mp hA0_disj_A1 hp1
        simp only [kdiv, hna0, ↓reduceIte]; exact (hQ1_A1 p hp1).1)
  have hMdiv_eq : (∏ p ∈ A0 ∪ A1, p ^ kdiv p) =
      (∏ p ∈ A0, p ^ (L0 - 1)) * (∏ p ∈ A1, p ^ (P2 - 1)) := by
    rw [prod_union hA0_disj_A1]
    congr 1
    · exact prod_congr rfl fun p hp => by simp [kdiv, hp]
    · exact prod_congr rfl fun p hp => by
        have hna0 : p ∉ A0 := disjoint_right.mp hA0_disj_A1 hp
        simp [kdiv, hna0]
  let w1 := geom Q1 M1 / ((∏ p ∈ A0, p ^ (L0 - 1)) * (∏ p ∈ A1, p ^ (P2 - 1)))
  obtain ⟨_, hw1_mul, hw1_ne0, _, hw1_pf, hw1_val⟩ := hquot
  rw [hMdiv_eq] at hw1_mul hw1_ne0 hw1_pf hw1_val
  have hw1_sub : w1.primeFactors ⊆ (geom Q1 M1).primeFactors.filter fun q => 2 ^ me < q ∧ ¬ q ∣ D1 := by
    intro q hq
    rw [hw1_pf] at hq
    obtain ⟨hqG, hqnotA⟩ := mem_sdiff.mp hq
    have hqpr := Nat.prime_of_mem_primeFactors hqG
    have hqdiv := Nat.dvd_of_mem_primeFactors hqG
    have hqnotS1 : q ∉ S1 := fun hqS1 =>
      hQ1_other_ndvd q hqS1 (fun h => hqnotA (mem_union_left _ h))
        (fun h => hqnotA (mem_union_right _ h)) hqdiv
    have hqndD1 : ¬ q ∣ D1 := fun hd =>
      hqnotS1 ((prime_dvd_prod_prime_pow_iff hS1_pr hexp1_pos hqpr).mp hd)
    have hqgt : 2 ^ me < q := by
      by_contra! hle
      exact hqnotS1 (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩))
    exact mem_filter.mpr ⟨hqG, hqgt, hqndD1⟩
  have hmem3 : 3 ∈ S1 := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩)
  have hmemP3 : P3 ∈ S1 := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hP3⟩)
  have hmemPs : Pstar ∈ S1 := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hPstar⟩)
  have h3notA0 : 3 ∉ A0 := fun h => by have := (hA0 3 h).2.1; omega
  have h3notA1 : 3 ∉ A1 := fun h => by have := (hA1T_prop 3 (mem_union_left _ h)).2.1; omega
  have hP3notA0 : P3 ∉ A0 := fun h => by have := (hA0 P3 h).2.2; omega
  have hP3notA1 : P3 ∉ A1 := fun h => by have := (hA1T_prop P3 (mem_union_left _ h)).2.1; omega
  have hPsnotA0 : Pstar ∉ A0 := fun h => by have := (hA0 Pstar h).2.2; omega
  have hPsnotA1 : Pstar ∉ A1 := fun h => by have := (hA1T_prop Pstar (mem_union_left _ h)).2.1; omega
  refine ⟨Q1, w1, hQ1_pr, hD1_gt_2me.trans hD1_lt_Q1, hQ1_le.trans hX1_le,
    fun h => hQ1_not_S1 (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))),
    fun h => hQ1_not_S1 (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))),
    fun h => hQ1_not_S1 (mem_union_right _ (mem_union_left _ (mem_union_right _ h))),
    fun h => hQ1_not_S1 (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by have := hsigA0_lt Q1 h; omega), hQ1_pr⟩)),
    fun h => hQ1_not_S1 (mem_union_right _ (mem_union_right _ h)), ?_, ?_, ?_, hQ1_A0, hQ1_A1, ?_, ?_, ?_,
    hw1_mul, hw1_ne0, ?_, ?_, ?_⟩
  · have h := hmod_at 3 hmem3
    have hm : Q1 ≡ 2 [MOD 3] := by
      simpa only [exp1, res1, h3notA0, h3notA1, ↓reduceIte, pow_one] using h
    exact hm
  · have h := hmod_at P3 hmemP3
    have hne3 : P3 ≠ 3 := by omega
    simpa only [exp1, res1, hP3notA0, hP3notA1, hne3, ↓reduceIte, pow_one] using h
  · have h := hmod_at Pstar hmemPs
    have hne3 : Pstar ≠ 3 := by omega
    have hneP3 : Pstar ≠ P3 := by omega
    have hne2 : Pstar ≠ 2 := by omega
    simpa only [exp1, res1, hPsnotA0, hPsnotA1, hne3, hneP3, hne2, ↓reduceIte, pow_one] using h
  · intro t' ht'
    exact hQ1_other_ndvd t' (mem_union_right _ (mem_union_left _ (mem_union_right _ ht')))
      (disjoint_right.mp hA0_disj_T ht') (disjoint_right.mp hA1T_disj ht')
  · intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqlt := hsigA0_lt q hq
    have hqS1 : q ∈ S1 := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩)
    have hna0 : q ∉ A0 := disjoint_left.mp hsigA0_disj_A0 hq
    have hna1 : q ∉ A1 := fun h => by have := (hA1T_prop q (mem_union_left _ h)).2.1; omega
    have hqgeL0 : L0 ≤ q := by
      obtain ⟨p, hp0, hqp⟩ := (hqpr.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hq)
      rcases geom_prime_dvd_cases hL0 hqpr (hA0 p hp0).1.pos hqp with rfl | hdvd
      · exact le_rfl
      · have := Nat.le_of_dvd (by have := hqpr.two_le; omega) hdvd.2.1; omega
    have hne3 : q ≠ 3 := by have := hQ0.two_le; omega
    have hneP3 : q ≠ P3 := by omega
    have hne2 : q ≠ 2 := by have := hQ0.two_le; omega
    refine ⟨?_, hQ1_other_ndvd q hqS1 hna0 hna1⟩
    have h := hmod_at q hqS1
    simpa only [exp1, res1, hna0, hna1, hne3, hneP3, hne2, ↓reduceIte, pow_one] using h
  · intro q hq
    exact hQ1_other_ndvd q (mem_union_right _ (mem_union_right _ hq)) (disjoint_right.mp hA0_disj_sigAT hq)
      (disjoint_right.mp (disjoint_of_subset_left subset_union_left hA1T_disj_sigAT) hq)
  · intro q hq
    have hqF := mem_filter.mp (hw1_sub hq)
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqndD1 : ¬ q ∣ D1 := hqF.2.2
    have hqnotS1 : q ∉ S1 := fun h => hqndD1 ((prime_dvd_prod_prime_pow_iff hS1_pr hexp1_pos hqpr).mpr h)
    have hqneQ1 : q ≠ Q1 := by
      intro heq
      rw [heq] at hqF
      have hdiv := Nat.dvd_of_mem_primeFactors hqF.1
      have hmod1 : geom Q1 M1 ≡ 1 [MOD Q1] := by
        have h1 : geom Q1 M1 ≡ geom 0 M1 [MOD Q1] :=
          Nat.ModEq.sum fun i _ => (dvd_refl Q1).modEq_zero_nat.pow i
        have h0 : geom 0 M1 = 1 := by
          cases hM : M1 with
          | zero => omega
          | succ k => simp [geom, Finset.sum_range_succ']
        rwa [h0] at h1
      exact hQ1_pr.not_dvd_one ((hmod1.dvd_iff (dvd_refl Q1)).mp hdiv)
    refine ⟨hqF.2.1,
      fun h => hqnotS1 (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))),
      fun h => hqnotS1 (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))),
      fun h => hqnotS1 (mem_union_right _ (mem_union_left _ (mem_union_right _ h))),
      fun h => hqnotS1 (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by have := hsigA0_lt q h; omega), hqpr⟩)),
      fun h => hqnotS1 (mem_union_right _ (mem_union_right _ h)), hqneQ1, ?_⟩
    rw [hw1_val q hq]
    exact hQ1_exp q hqpr hqF.2.1 hqndD1
  · have h1 : (w1.primeFactors.card : ℝ) ≤
        (((geom Q1 M1).primeFactors.filter fun q => 2 ^ me < q ∧ ¬ q ∣ D1).card : ℝ) := by
      exact_mod_cast card_le_card hw1_sub
    have hdiv : (Mexp : ℝ) / (me : ℝ) = (4 * (L1' : ℝ)) * ((2 ^ me : ℕ) : ℝ) := by
      have hmepos_r : (0 : ℝ) < me := by exact_mod_cast hme_pos
      dsimp [Mexp]; push_cast; field_simp [hmepos_r.ne']
    have hlogM : Real.log ((Mexp : ℝ) / (me : ℝ)) + 1 ≤ (me : ℝ) := by
      rw [hdiv]
      exact log_const_mul_pow_two_le (by dsimp [L1']; omega) hlog1
    have hmul := mul_le_mul_of_nonneg_left hlogM (show (0 : ℝ) ≤ 144 * ((M1 - 1 : ℕ) : ℝ) by positivity)
    linarith only [h1, hQ1_omg, hmul, hC1]
  · have hw1_le : w1 ≤ geom Q1 M1 := Nat.div_le_self _ _
    have hLpos : M1 ≤ L1' * me * 2 ^ me := by
      have h1 : M1 ≤ 2 ^ me := hme_M1.le
      have h2 : 1 ≤ L1' * me := Nat.mul_pos (by dsimp [L1']; omega) hme_pos
      exact h1.trans (Nat.le_mul_of_pos_left _ h2)
    have hQ1_le' : Q1 ≤ 2 ^ (16 * (L1' * me * 2 ^ me)) := by
      have := hQ1_le.trans hX1_le
      rwa [show 16 * L1' * me * 2 ^ me = 16 * (L1' * me * 2 ^ me) by ring] at this
    calc w1 ≤ geom Q1 M1 := hw1_le
      _ ≤ 2 ^ (17 * M1 * (L1' * me * 2 ^ me)) := geom_le_pow_two_17 hQ1_pr.pos hM1_pos hLpos hQ1_le'
      _ = 2 ^ (17 * M1 * L1' * me * 2 ^ me) := by congr 1; ring

theorem step4_build_Q2 {C_grh : ℝ} {K : ℕ} (hC : 0 < C_grh) (hG : GrhBound C_grh)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C_grh + 1) ^ 2 ≤ K)
    {j Q0 L0 M0 P1 P2 P3 Pstar me C L1' Q1 w1 : ℕ} {A0 A1 T : Finset ℕ} {sigAT : ℕ}
    (hA0 : ∀ p ∈ A0, p.Prime ∧ 2 * j + 2 < p ∧ p < Q0)
    (hQ0L0 : Q0 < L0) (hL0P1 : L0 < P1)
    (hP1 : P1.Prime) (hP2 : P2.Prime) (hP3 : P3.Prime) (hPstar : Pstar.Prime)
    (h5P1 : 5 < P1) (hP1P2 : P1 < P2) (hP2P3 : P2 < P3) (hP3Ps : P3 < Pstar)
    (hM0_2 : 2 ≤ M0) (hE : 4 * (P2 * P3 + 1) ≤ Pstar - 1)
    (hA1T_prop : ∀ p ∈ A1 ∪ T, p.Prime ∧ 2 ^ me < p ∧ p ≡ P2 - 1 [MOD P2])
    (hsigAT_pos : 0 < sigAT)
    (hsigAT_pf : ∀ q ∈ sigAT.primeFactors, 2 ^ me < q ∧ P2 ∣ q - 1 ∧ sigAT.factorization q < Pstar - 1)
    (hP1_sigA0 : (∏ p ∈ A0, geom p L0) < P1)
    (hQ1_pr : Q1.Prime) (hQ1_gt : 2 ^ me < Q1) (hQ1_le : Q1 ≤ 2 ^ (16 * L1' * me * 2 ^ me))
    (hQ1_P3 : Q1 ≡ 1 [MOD P3])
    (hQ1_notA1 : Q1 ∉ A1) (hQ1_notT : Q1 ∉ T) (hQ1_notAT : Q1 ∉ sigAT.primeFactors)
    (hw1_pos : 0 < w1) (hw1_le : w1 ≤ 2 ^ (17 * (M0 * P1) * L1' * me * 2 ^ me))
    (hw1_pf : ∀ q ∈ w1.primeFactors, 2 ^ me < q ∧ q ∉ A1 ∧ q ∉ T ∧ q ∉ sigAT.primeFactors ∧ q ≠ Q1)
    (hL1'_ge : 1 ≤ L1') (hme_K : K ^ 6 ≤ 2 ^ me) (hme_M2 : P2 * P3 < 2 ^ me) (hme_Ps : Pstar < 2 ^ me)
    (hK_le : K ≤ 2 ^ (me * 2 ^ me))
    (hsigAT_le : sigAT ≤ 2 ^ (L1' * me * 2 ^ me))
    (hA1T_le : (∏ p ∈ A1 ∪ T, p) ≤ 2 ^ (L1' * me * 2 ^ me))
    (hcube2 : 12 * ((P2 * P3 : ℕ) : ℝ) *
      (16 * ((40 * (M0 * P1 + Pstar + 1) * L1' : ℕ) : ℝ) * (me : ℝ)) ≤ ((2 ^ me : ℕ) : ℝ))
    (hlog2 : 4 * (Real.log (4 * ((40 * (M0 * P1 + Pstar + 1) * L1' : ℕ) : ℝ)) + 1) ≤ (me : ℝ))
    (hC2 : 4 * ((P2 * P3 + 1 : ℕ) : ℝ) + 144 * ((P2 * P3 - 1 : ℕ) : ℝ) * (me : ℝ) ≤ (C : ℝ) / 8) :
    let M1 := M0 * P1
    let M2 := P2 * P3
    let sigA0 := ∏ p ∈ A0, geom p L0
    let L2 := 40 * (M1 + Pstar + 1) * L1'
    ∃ Q2 w2 : ℕ, Q2.Prime ∧ 2 ^ me < Q2 ∧ Q2 ≤ 2 ^ (16 * L2 * me * 2 ^ me) ∧
      Q2 ∉ A0 ∧ Q2 ∉ A1 ∧ Q2 ∉ T ∧ Q2 ∉ sigA0.primeFactors ∧ Q2 ∉ sigAT.primeFactors ∧
      Q2 ≠ Q1 ∧ Q2 ∉ w1.primeFactors ∧
      Nat.mod Q2 3 = 2 ∧ Q2 ≡ Pstar - 1 [MOD Pstar] ∧
      ((geom Q2 M2).factorization Q1 = M1 - 1 ∧ ∀ h, 1 ≤ h → h < P3 → Nat.mod (Q2 ^ h) Q1 ≠ 1) ∧
      (∀ q ∈ sigAT.primeFactors,
        (geom Q2 M2).factorization q = Pstar - 1 - sigAT.factorization q ∧
        ∀ h, 1 ≤ h → h < P2 → Nat.mod (Q2 ^ h) q ≠ 1) ∧
      (∀ q ∈ A0 ∪ A1 ∪ T ∪ sigA0.primeFactors ∪ w1.primeFactors, ¬ q ∣ geom Q2 M2) ∧
      Q1 ^ (M1 - 1) * (∏ q ∈ sigAT.primeFactors, q ^ (Pstar - 1 - sigAT.factorization q)) * w2 =
        geom Q2 M2 ∧
      w2 ≠ 0 ∧
      (∀ q ∈ w2.primeFactors, 2 ^ me < q ∧ q ∉ A0 ∧ q ∉ A1 ∧ q ∉ T ∧
        q ∉ sigA0.primeFactors ∧ q ∉ sigAT.primeFactors ∧ q ≠ Q1 ∧ q ∉ w1.primeFactors ∧
        q ≠ Q2 ∧ w2.factorization q < Pstar - 1) ∧
      (w2.primeFactors.card : ℝ) ≤ (C : ℝ) / 8 ∧
      w2 ≤ 2 ^ (17 * M2 * L2 * me * 2 ^ me) := by
  classical
  dsimp only
  let M1 := M0 * P1
  let M2 := P2 * P3
  let sigA0 := ∏ p ∈ A0, geom p L0
  let L2 := 40 * (M1 + Pstar + 1) * L1'
  have hM1_2 : 2 ≤ M1 := by have h1 := hP1.two_le; dsimp [M1]; nlinarith only [hM0_2, h1]
  have hM2_odd : Odd M2 := (hP2.odd_of_ne_two (by omega)).mul (hP3.odd_of_ne_two (by omega))
  have hM2_pos : 0 < M2 := Nat.mul_pos hP2.pos hP3.pos
  have hme_pos : 0 < me := by
    by_contra h0
    have hm0 : me = 0 := by omega
    rw [hm0, pow_zero] at hme_Ps
    omega
  have hP3dvd : P3 ∣ Q1 - 1 := (Nat.modEq_iff_dvd' hQ1_pr.one_lt.le).mp hQ1_P3.symm
  obtain ⟨uQ1, huQ1_cop, huQ1_dvd, huQ1_ndvd, huQ1_val, huQ1_ord⟩ :=
    hensel_geom_lift hP3 hQ1_pr hP3dvd (by omega : 1 ≤ M1 - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M1)] at huQ1_cop huQ1_ndvd
  have huAT_ex : ∀ q : ℕ, ∃ u : ℕ, q ∈ sigAT.primeFactors →
      u.Coprime (q ^ (Pstar - sigAT.factorization q)) ∧
        q ^ (Pstar - 1 - sigAT.factorization q) ∣ geom u P2 ∧
        ¬ q ^ (Pstar - sigAT.factorization q) ∣ geom u P2 ∧
        (geom u P2).factorization q = Pstar - 1 - sigAT.factorization q ∧
        ∀ h, 1 ≤ h → h < P2 → Nat.mod (u ^ h) q ≠ 1 := by
    intro q
    by_cases hq : q ∈ sigAT.primeFactors
    · have hqpr := Nat.prime_of_mem_primeFactors hq
      have hP2q := (hsigAT_pf q hq).2.1
      have hvlt := (hsigAT_pf q hq).2.2
      obtain ⟨u, h1, h2, h3, h4, h5⟩ :=
        hensel_geom_lift hP2 hqpr hP2q (by omega : 1 ≤ Pstar - 1 - sigAT.factorization q)
      have hexp_eq : Pstar - 1 - sigAT.factorization q + 1 = Pstar - sigAT.factorization q := by omega
      rw [hexp_eq] at h1 h3
      exact ⟨u, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨1, fun h => absurd h hq⟩
  choose uAT huAT using huAT_ex
  let Ssmall := (range (2 ^ me + 1)).filter Nat.Prime
  let Srest := insert Q1 (sigAT.primeFactors ∪ (A1 ∪ T) ∪ w1.primeFactors)
  let S2 := Ssmall ∪ Srest
  have hS2_pr : ∀ q ∈ S2, q.Prime := by
    intro q hq
    simp only [S2, Ssmall, Srest, mem_union, mem_insert, mem_filter] at hq
    rcases hq with ⟨_, hpr⟩ | rfl | ((hq | (hq | hq)) | hq)
    · exact hpr
    · exact hQ1_pr
    · exact Nat.prime_of_mem_primeFactors hq
    · exact (hA1T_prop q (mem_union_left _ hq)).1
    · exact (hA1T_prop q (mem_union_right _ hq)).1
    · exact Nat.prime_of_mem_primeFactors hq
  have hA1T_disj_sigAT : Disjoint (A1 ∪ T) sigAT.primeFactors := disjoint_left.mpr fun p hp1 hq => by
    have hpr := (hA1T_prop p hp1).1
    have hneg := (hA1T_prop p hp1).2.2
    have hpos_mod : p ≡ 1 [MOD P2] := ((Nat.modEq_iff_dvd' hpr.one_lt.le).mpr (hsigAT_pf p hq).2.1).symm
    have h2 : P2 - 1 ≡ 1 [MOD P2] := hneg.symm.trans hpos_mod
    have hdiv2 : P2 ∣ 2 := by
      have hadd := h2.add_right 1
      rw [Nat.sub_add_cancel hP2.one_lt.le] at hadd
      exact (hadd.dvd_iff (dvd_refl P2)).mp (dvd_refl P2)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
    omega
  let exp2 (q : ℕ) : ℕ :=
    if q = Q1 then M1 else if q ∈ sigAT.primeFactors then Pstar - sigAT.factorization q else 1
  let res2 (q : ℕ) : ℕ :=
    if q = Q1 then uQ1
    else if q ∈ sigAT.primeFactors then uAT q
    else if q = 2 then 1
    else q - 1
  have hexp2_pos : ∀ q ∈ S2, 1 ≤ exp2 q := fun q _ => by
    dsimp [exp2]
    split_ifs with h1 h2
    · omega
    · have := (hsigAT_pf q h2).2.2; omega
    · exact le_rfl
  have hres2_cop : ∀ q ∈ S2, (res2 q).Coprime q := by
    intro q hq
    have hqpr := hS2_pr q hq
    dsimp [res2]
    split_ifs with h1 h2 h3
    · rw [h1]; exact huQ1_cop.coprime_dvd_right (dvd_pow_self Q1 (by omega))
    · have hvlt := (hsigAT_pf q h2).2.2
      exact (huAT q h2).1.coprime_dvd_right (dvd_pow_self q (by omega))
    · exact Nat.coprime_one_left q
    · apply Nat.dvd_one.mp
      have h := Nat.dvd_sub (Nat.gcd_dvd_right (q - 1) q) (Nat.gcd_dvd_left (q - 1) q)
      rwa [show q - (q - 1) = 1 by have := hqpr.two_le; omega] at h
  obtain ⟨a2, ha2_cop, ha2_mod⟩ := crt_prime_powers S2 exp2 res2 hS2_pr hres2_cop
  let D2 := ∏ q ∈ S2, q ^ exp2 q
  have hD2_pos : 0 < D2 := prod_prime_pow_pos hS2_pr
  have hD2_gt_2me : 2 ^ me < D2 := by
    have hQ1S2 : Q1 ∈ S2 := mem_union_right _ (mem_insert_self Q1 _)
    have hQ1div : Q1 ∣ D2 := (prime_dvd_prod_prime_pow_iff hS2_pr hexp2_pos hQ1_pr).mpr hQ1S2
    exact hQ1_gt.trans_le (Nat.le_of_dvd hD2_pos hQ1div)
  have hKD2_le : K * D2 ≤ 2 ^ (L2 * me * 2 ^ me) := by
    have hsplit : D2 ≤ (∏ q ∈ Ssmall, q) * (∏ q ∈ Srest, q ^ exp2 q) :=
      prod_union_prime_pow_le
        (fun q _ hqnot => by
          dsimp [exp2]
          have hn1 : q ≠ Q1 := fun h => hqnot (h ▸ mem_insert_self Q1 _)
          have hn2 : q ∉ sigAT.primeFactors := fun h =>
            hqnot (mem_insert_of_mem (mem_union_left _ (mem_union_left _ h)))
          simp [hn1, hn2])
        (fun q hq => (hS2_pr q hq).pos)
    have hQ1_not_rest : Q1 ∉ sigAT.primeFactors ∪ (A1 ∪ T) ∪ w1.primeFactors := by
      simp only [mem_union]
      rintro ((h | h | h) | h)
      · exact hQ1_notAT h
      · exact hQ1_notA1 h
      · exact hQ1_notT h
      · exact (hw1_pf Q1 h).2.2.2.2 rfl
    have hdw1 : Disjoint (sigAT.primeFactors ∪ (A1 ∪ T)) w1.primeFactors :=
      disjoint_right.mpr fun q hq hmem => by
        obtain ⟨_, hna1, hnt, hnat, _⟩ := hw1_pf q hq
        simp only [mem_union] at hmem
        rcases hmem with h | h | h
        · exact hnat h
        · exact hna1 h
        · exact hnt h
    have hrest_le : (∏ q ∈ Srest, q ^ exp2 q) ≤ Q1 ^ M1 * sigAT ^ Pstar * (∏ p ∈ A1 ∪ T, p) * w1 := by
      dsimp [Srest]
      rw [prod_insert hQ1_not_rest, prod_union hdw1, prod_union hA1T_disj_sigAT.symm]
      have hQ1_eq : Q1 ^ exp2 Q1 = Q1 ^ M1 := by simp only [exp2, ↓reduceIte]
      have hAT_le : (∏ q ∈ sigAT.primeFactors, q ^ exp2 q) ≤ sigAT ^ Pstar := by
        have heq : (∏ q ∈ sigAT.primeFactors, q ^ exp2 q) =
            ∏ q ∈ sigAT.primeFactors, q ^ (Pstar - sigAT.factorization q) :=
          prod_congr rfl fun q hq => by
            have hne : q ≠ Q1 := fun h => hQ1_notAT (h ▸ hq)
            simp only [exp2, hne, hq, ↓reduceIte]
        rw [heq]
        exact prod_primeFactors_le_pow hsigAT_pos fun q _ => Nat.sub_le Pstar _
      have hA1T_eq : (∏ p ∈ A1 ∪ T, p ^ exp2 p) = ∏ p ∈ A1 ∪ T, p :=
        prod_congr rfl fun p hp => by
          have hn1 : p ≠ Q1 := fun h => by
            rcases mem_union.mp hp with h1 | h2
            · exact hQ1_notA1 (h ▸ h1)
            · exact hQ1_notT (h ▸ h2)
          have hn2 : p ∉ sigAT.primeFactors := disjoint_left.mp hA1T_disj_sigAT hp
          simp only [exp2, hn1, hn2, ↓reduceIte, pow_one]
      have hw1_div : (∏ q ∈ w1.primeFactors, q ^ exp2 q) ≤ w1 := by
        calc (∏ q ∈ w1.primeFactors, q ^ exp2 q) = ∏ q ∈ w1.primeFactors, q :=
              prod_congr rfl fun q hq => by
                obtain ⟨_, _, _, hnat, hnq1⟩ := hw1_pf q hq
                simp only [exp2, hnq1, hnat, ↓reduceIte, pow_one]
          _ ≤ w1 := Nat.le_of_dvd hw1_pos (Nat.prod_primeFactors_dvd w1)
      rw [hQ1_eq, hA1T_eq]
      calc Q1 ^ M1 * ((∏ q ∈ sigAT.primeFactors, q ^ exp2 q) * (∏ p ∈ A1 ∪ T, p) *
              (∏ q ∈ w1.primeFactors, q ^ exp2 q))
          = Q1 ^ M1 * (∏ q ∈ sigAT.primeFactors, q ^ exp2 q) * (∏ p ∈ A1 ∪ T, p) *
              (∏ q ∈ w1.primeFactors, q ^ exp2 q) := by ring
        _ ≤ Q1 ^ M1 * sigAT ^ Pstar * (∏ p ∈ A1 ∪ T, p) * w1 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hAT_le) le_rfl) hw1_div
    have hprim : (∏ q ∈ Ssmall, q) ≤ 2 ^ (me * 2 ^ me) := by
      calc (∏ q ∈ Ssmall, q) ≤ (2 ^ me) ^ (2 ^ me) := primorial_le_pow (2 ^ me) (by omega)
        _ = 2 ^ (me * 2 ^ me) := (pow_mul 2 me (2 ^ me)).symm
    have hQ1M1 : Q1 ^ M1 ≤ 2 ^ (16 * M1 * L1' * me * 2 ^ me) := by
      calc Q1 ^ M1 ≤ (2 ^ (16 * L1' * me * 2 ^ me)) ^ M1 := Nat.pow_le_pow_left hQ1_le M1
        _ = 2 ^ (16 * M1 * L1' * me * 2 ^ me) := by rw [← pow_mul]; congr 1; ring
    have hATPs : sigAT ^ Pstar ≤ 2 ^ (Pstar * L1' * me * 2 ^ me) := by
      calc sigAT ^ Pstar ≤ (2 ^ (L1' * me * 2 ^ me)) ^ Pstar := Nat.pow_le_pow_left hsigAT_le Pstar
        _ = 2 ^ (Pstar * L1' * me * 2 ^ me) := by rw [← pow_mul]; congr 1; ring
    calc K * D2
        ≤ K * ((∏ q ∈ Ssmall, q) * (Q1 ^ M1 * sigAT ^ Pstar * (∏ p ∈ A1 ∪ T, p) * w1)) :=
          Nat.mul_le_mul_left K (hsplit.trans (Nat.mul_le_mul_left _ hrest_le))
      _ ≤ 2 ^ (me * 2 ^ me) * (2 ^ (me * 2 ^ me) *
            (2 ^ (16 * M1 * L1' * me * 2 ^ me) * 2 ^ (Pstar * L1' * me * 2 ^ me) *
              2 ^ (L1' * me * 2 ^ me) * 2 ^ (17 * M1 * L1' * me * 2 ^ me))) :=
          Nat.mul_le_mul hK_le (Nat.mul_le_mul hprim
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hQ1M1 hATPs) hA1T_le) hw1_le))
      _ = 2 ^ ((2 + (33 * M1 + Pstar + 1) * L1') * me * 2 ^ me) := by
          rw [← pow_add 2 (16 * M1 * L1' * me * 2 ^ me),
            ← pow_add 2 (16 * M1 * L1' * me * 2 ^ me + Pstar * L1' * me * 2 ^ me),
            ← pow_add 2 (16 * M1 * L1' * me * 2 ^ me + Pstar * L1' * me * 2 ^ me + L1' * me * 2 ^ me),
            ← pow_add 2 (me * 2 ^ me), ← pow_add 2 (me * 2 ^ me)]
          congr 1; ring
      _ ≤ 2 ^ (L2 * me * 2 ^ me) := by
          apply Nat.pow_le_pow_right (by decide)
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
          dsimp [L2]
          nlinarith only [hL1'_ge]
  let Mexp := 4 * L2 * me * 2 ^ me
  have hR2_4 : (K * D2) ^ 4 ≤ 2 ^ Mexp := by
    calc (K * D2) ^ 4 ≤ (2 ^ (L2 * me * 2 ^ me)) ^ 4 := Nat.pow_le_pow_left hKD2_le 4
      _ = 2 ^ Mexp := by rw [← pow_mul]; congr 1; dsimp [Mexp]; ring
  have hX2_le : (K * D2) ^ 16 ≤ 2 ^ (16 * L2 * me * 2 ^ me) := by
    calc (K * D2) ^ 16 ≤ (2 ^ (L2 * me * 2 ^ me)) ^ 16 := Nat.pow_le_pow_left hKD2_le 16
      _ = 2 ^ (16 * L2 * me * 2 ^ me) := by rw [← pow_mul]; congr 1; ring
  have hlogX2 : Real.log (((K * D2) ^ 16 : ℕ) : ℝ) ≤ 16 * (L2 : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
    have h1 : Real.log (((K * D2) ^ 16 : ℕ) : ℝ) ≤ Real.log ((2 ^ (16 * L2 * me * 2 ^ me) : ℕ) : ℝ) := by
      apply Real.log_le_log
      · have : 1 ≤ (K * D2) ^ 16 := one_le_pow₀ (Nat.mul_pos (by omega) hD2_pos)
        exact_mod_cast (show 0 < (K * D2) ^ 16 by omega)
      · exact_mod_cast hX2_le
    have h2 := log_pow_two_le (16 * L2 * me * 2 ^ me)
    have hcast : ((16 * L2 * me * 2 ^ me : ℕ) : ℝ) =
        16 * (L2 : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1, h2, hcast]
  have hYR4 : 2 ^ me ≤ (K * D2) ^ 4 :=
    hD2_gt_2me.le.trans ((Nat.le_mul_of_pos_left D2 (by omega)).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  have hcube_small : 12 * (M2 : ℝ) * Real.log (((K * D2) ^ 16 : ℕ) : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlogX2 (show (0 : ℝ) ≤ 12 * (M2 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcube2 (show (0 : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) by positivity)
    have hre : 12 * (M2 : ℝ) * (16 * (L2 : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ)) =
        (12 * ((P2 * P3 : ℕ) : ℝ) * (16 * ((40 * (M0 * P1 + Pstar + 1) * L1' : ℕ) : ℝ) * (me : ℝ))) *
          ((2 ^ me : ℕ) : ℝ) := by
      dsimp [M2, L2, M1]; ring
    have hsq : ((2 ^ me : ℕ) : ℝ) * ((2 ^ me : ℕ) : ℝ) = ((2 ^ me : ℕ) : ℝ) ^ 2 := by ring
    linarith only [h1, h2, hre, hsq]
  have hL2_pos : 1 ≤ L2 := by dsimp [L2]; nlinarith only [hL1'_ge]
  have hme_le_Mexp : me ≤ Mexp := by
    dsimp [Mexp]
    have h1 : 1 ≤ 4 * L2 := by omega
    have h2 : 1 ≤ 2 ^ me := Nat.one_le_pow me 2 (by decide)
    calc me = 1 * me * 1 := by ring
      _ ≤ 4 * L2 * me * 2 ^ me := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  obtain ⟨Q2, hQ2_pr, hQ2_gt, hQ2_le, hQ2_mod, hQ2_exp, hQ2_omg⟩ :=
    select_geom_prime (d := M2) (E := Pstar - 1) (m := me) (M := Mexp)
      hC hG hK hKC hD2_pos ha2_cop hM2_pos hE hme_K hme_M2 hYR4 hme_le_Mexp hR2_4
      (hme_M2.le.trans (hYR4.trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hD2_pos) (by decide))))
      hcube_small
  have hsqrt : Nat.sqrt ((K * D2) ^ 16) = (K * D2) ^ 8 := sqrt_pow_sixteen (K * D2)
  have hD2_lt_Q2 : D2 < Q2 := by
    rw [hsqrt] at hQ2_gt
    have h1 : D2 ≤ (K * D2) ^ 8 :=
      (Nat.le_mul_of_pos_left D2 (by omega)).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
    exact h1.trans_lt hQ2_gt
  have hQ2_not_S2 : Q2 ∉ S2 := fun h => by
    have hd : Q2 ∣ D2 := (prime_dvd_prod_prime_pow_iff hS2_pr hexp2_pos hQ2_pr).mpr h
    have := Nat.le_of_dvd hD2_pos hd
    omega
  have hmod_at : ∀ q ∈ S2, Q2 ≡ res2 q [MOD q ^ exp2 q] := fun q hq =>
    (hQ2_mod.of_dvd (dvd_prod_of_mem (fun x => x ^ exp2 x) hq)).trans (ha2_mod q hq)
  have hQ2_Q1 : (geom Q2 M2).factorization Q1 = M1 - 1 ∧
      ∀ h, 1 ≤ h → h < P3 → Nat.mod (Q2 ^ h) Q1 ≠ 1 := by
    have hQ1S2 : Q1 ∈ S2 := mem_union_right _ (mem_insert_self Q1 _)
    have hmodQ1 : Q2 ≡ uQ1 [MOD Q1 ^ M1] := by
      have h := hmod_at Q1 hQ1S2
      simpa only [exp2, res2, ↓reduceIte] using h
    have hmodQ1' : Q2 ≡ uQ1 [MOD Q1 ^ ((M1 - 1) + 1)] := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ M1)]
    have hval0 : (geom Q2 P3).factorization Q1 = M1 - 1 :=
      geom_exact_val_of_modEq hQ1_pr hP3.pos hmodQ1' huQ1_val
    have hdiv0 : Q1 ∣ geom Q2 P3 :=
      (dvd_pow_self Q1 (by omega : M1 - 1 ≠ 0)).trans
        ((hQ1_pr.pow_dvd_iff_le_factorization (geom_pos hP3.pos).ne').mpr hval0.ge)
    have hndP2 : ¬ Q1 ∣ P2 := fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq hQ1_pr hP2).mp hd; omega
    have hval1 : (geom Q2 M2).factorization Q1 = M1 - 1 := by
      have hcomm : M2 = P3 * P2 := mul_comm P2 P3
      rw [hcomm]
      exact geom_mul_exact_val hQ1_pr hP3.pos hP2.pos hdiv0 hval0 hndP2
    refine ⟨hval1, fun h hh1 hhj heq => ?_⟩
    have hmod1 : Q2 ≡ uQ1 [MOD Q1] := hmodQ1.of_dvd (dvd_pow_self Q1 (by omega))
    exact huQ1_ord h hh1 hhj (Eq.trans (hmod1.pow h).symm heq)
  have hQ2_AT : ∀ q ∈ sigAT.primeFactors,
      (geom Q2 M2).factorization q = Pstar - 1 - sigAT.factorization q ∧
      ∀ h, 1 ≤ h → h < P2 → Nat.mod (Q2 ^ h) q ≠ 1 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqS2 : q ∈ S2 := mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_union_left _ hq)))
    have hneQ1 : q ≠ Q1 := fun h => hQ1_notAT (h ▸ hq)
    have hvlt := (hsigAT_pf q hq).2.2
    have hmodq : Q2 ≡ uAT q [MOD q ^ (Pstar - sigAT.factorization q)] := by
      have h := hmod_at q hqS2
      simpa only [exp2, res2, hneQ1, hq, ↓reduceIte] using h
    have hmodq' : Q2 ≡ uAT q [MOD q ^ ((Pstar - 1 - sigAT.factorization q) + 1)] := by
      rwa [show Pstar - 1 - sigAT.factorization q + 1 = Pstar - sigAT.factorization q by omega]
    have hval0 : (geom Q2 P2).factorization q = Pstar - 1 - sigAT.factorization q :=
      geom_exact_val_of_modEq hqpr hP2.pos hmodq' (huAT q hq).2.2.2.1
    have hdiv0 : q ∣ geom Q2 P2 :=
      (dvd_pow_self q (by omega : Pstar - 1 - sigAT.factorization q ≠ 0)).trans
        ((hqpr.pow_dvd_iff_le_factorization (geom_pos hP2.pos).ne').mpr hval0.ge)
    have hndP3 : ¬ q ∣ P3 := fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq hqpr hP3).mp hd
      have := (hsigAT_pf q hq).1; omega
    have hval1 : (geom Q2 M2).factorization q = Pstar - 1 - sigAT.factorization q :=
      geom_mul_exact_val hqpr hP2.pos hP3.pos hdiv0 hval0 hndP3
    refine ⟨hval1, fun h hh1 hhj heq => ?_⟩
    have hmod1 : Q2 ≡ uAT q [MOD q] := hmodq.of_dvd (dvd_pow_self q (by omega))
    exact (huAT q hq).2.2.2.2 h hh1 hhj (Eq.trans (hmod1.pow h).symm heq)
  have hQ2_other_ndvd : ∀ q ∈ S2, q ≠ Q1 → q ∉ sigAT.primeFactors → ¬ q ∣ geom Q2 M2 := by
    intro q hqS2 hnq1 hnat
    have hqpr := hS2_pr q hqS2
    have hmodq : Q2 ≡ res2 q [MOD q] := by
      have h := hmod_at q hqS2
      simpa only [exp2, hnq1, hnat, ↓reduceIte, pow_one] using h
    dsimp [res2] at hmodq
    simp only [hnq1, hnat, ↓reduceIte] at hmodq
    split_ifs at hmodq with h2
    · rw [h2] at hmodq ⊢
      have hnd : ¬ 2 ∣ M2 := fun h => by obtain ⟨k, hk⟩ := hM2_odd; obtain ⟨m, hm⟩ := h; omega
      exact not_dvd_geom_of_modEq_one hmodq hnd
    · exact not_dvd_geom_of_modEq_neg_one hM2_odd hqpr (dvd_succ_of_modEq_pred hqpr.pos hmodq)
  let Tdiv := insert Q1 sigAT.primeFactors
  let kdiv (q : ℕ) : ℕ := if q = Q1 then M1 - 1 else Pstar - 1 - sigAT.factorization q
  have hquot := exact_quot_of_factorization (G := geom Q2 M2) (T := Tdiv) (k := kdiv)
    (geom_pos hM2_pos).ne'
    (fun q hq => by rcases mem_insert.mp hq with rfl | hqAT; exact hQ1_pr; exact Nat.prime_of_mem_primeFactors hqAT)
    (fun q hq => by
      dsimp [kdiv]
      split_ifs with h1
      · omega
      · have hqAT : q ∈ sigAT.primeFactors := (mem_insert.mp hq).resolve_left h1
        have := (hsigAT_pf q hqAT).2.2; omega)
    (fun q hq => by
      rcases mem_insert.mp hq with rfl | hqAT
      · simp only [kdiv, ↓reduceIte]; exact hQ2_Q1.1
      · have hne : q ≠ Q1 := fun h => hQ1_notAT (h ▸ hqAT)
        simp only [kdiv, hne, ↓reduceIte]; exact (hQ2_AT q hqAT).1)
  have hMdiv_eq : (∏ q ∈ Tdiv, q ^ kdiv q) =
      Q1 ^ (M1 - 1) * (∏ q ∈ sigAT.primeFactors, q ^ (Pstar - 1 - sigAT.factorization q)) := by
    dsimp [Tdiv]
    rw [prod_insert hQ1_notAT]
    congr 1
    · simp [kdiv]
    · exact prod_congr rfl fun q hq => by
        have hne : q ≠ Q1 := fun h => hQ1_notAT (h ▸ hq)
        simp [kdiv, hne]
  let w2 := geom Q2 M2 / (Q1 ^ (M1 - 1) * ∏ q ∈ sigAT.primeFactors, q ^ (Pstar - 1 - sigAT.factorization q))
  obtain ⟨_, hw2_mul, hw2_ne0, _, hw2_pf, hw2_val⟩ := hquot
  rw [hMdiv_eq] at hw2_mul hw2_ne0 hw2_pf hw2_val
  have hw2_sub : w2.primeFactors ⊆ (geom Q2 M2).primeFactors.filter fun q => 2 ^ me < q ∧ ¬ q ∣ D2 := by
    intro q hq
    rw [hw2_pf] at hq
    obtain ⟨hqG, hqnotT⟩ := mem_sdiff.mp hq
    have hqpr := Nat.prime_of_mem_primeFactors hqG
    have hqdiv := Nat.dvd_of_mem_primeFactors hqG
    have hqnotS2 : q ∉ S2 := fun hqS2 =>
      hQ2_other_ndvd q hqS2 (fun h => hqnotT (h ▸ mem_insert_self Q1 _))
        (fun h => hqnotT (mem_insert_of_mem h)) hqdiv
    have hqndD2 : ¬ q ∣ D2 := fun hd =>
      hqnotS2 ((prime_dvd_prod_prime_pow_iff hS2_pr hexp2_pos hqpr).mp hd)
    have hqgt : 2 ^ me < q := by
      by_contra! hle
      exact hqnotS2 (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩))
    exact mem_filter.mpr ⟨hqG, hqgt, hqndD2⟩
  have hsigA0_lt : ∀ q ∈ sigA0.primeFactors, q < P1 := fun q hq => by
    have hpos : 0 < sigA0 := prod_pos fun p _ => geom_pos (by omega)
    exact (Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hq)).trans_lt hP1_sigA0
  have hmem3 : 3 ∈ S2 := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩)
  have hmemPs : Pstar ∈ S2 := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hPstar⟩)
  refine ⟨Q2, w2, hQ2_pr, hD2_gt_2me.trans hD2_lt_Q2, hQ2_le.trans hX2_le,
    fun h => hQ2_not_S2 (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by have := (hA0 Q2 h).2.2; omega), hQ2_pr⟩)),
    fun h => hQ2_not_S2 (mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_union_left _ h))))),
    fun h => hQ2_not_S2 (mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_union_right _ h))))),
    fun h => hQ2_not_S2 (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by have := hsigA0_lt Q2 h; omega), hQ2_pr⟩)),
    fun h => hQ2_not_S2 (mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_union_left _ h)))),
    fun h => hQ2_not_S2 (mem_union_right _ (h ▸ mem_insert_self Q1 _)),
    fun h => hQ2_not_S2 (mem_union_right _ (mem_insert_of_mem (mem_union_right _ h))),
    ?_, ?_, hQ2_Q1, hQ2_AT, ?_, hw2_mul, hw2_ne0, ?_, ?_, ?_⟩
  · have h := hmod_at 3 hmem3
    have h1 : 3 ≠ Q1 := by omega
    have h2 : 3 ∉ sigAT.primeFactors := fun hm => by have := (hsigAT_pf 3 hm).1; omega
    have h32 : (3 : ℕ) ≠ 2 := by decide
    have hm : Q2 ≡ 2 [MOD 3] := by
      simpa only [exp2, res2, h1, h2, h32, ↓reduceIte, pow_one] using h
    exact hm
  · have h := hmod_at Pstar hmemPs
    have h1 : Pstar ≠ Q1 := by omega
    have h2 : Pstar ∉ sigAT.primeFactors := fun hm => by have := (hsigAT_pf Pstar hm).1; omega
    have h3 : Pstar ≠ 2 := by omega
    simpa only [exp2, res2, h1, h2, h3, ↓reduceIte, pow_one] using h
  · intro q hq
    simp only [mem_union] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · have hqpr := (hA0 q hq).1
      have hqlt : q < 2 ^ me := by have := (hA0 q hq).2.2; omega
      exact hQ2_other_ndvd q (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩))
        (by omega) (fun hm => by have := (hsigAT_pf q hm).1; omega)
    · exact hQ2_other_ndvd q
        (mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_union_left _ hq)))))
        (fun h => hQ1_notA1 (h ▸ hq))
        (disjoint_left.mp hA1T_disj_sigAT (mem_union_left _ hq))
    · exact hQ2_other_ndvd q
        (mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_union_right _ hq)))))
        (fun h => hQ1_notT (h ▸ hq))
        (disjoint_left.mp hA1T_disj_sigAT (mem_union_right _ hq))
    · have hqpr := Nat.prime_of_mem_primeFactors hq
      have hqlt : q < 2 ^ me := by have := hsigA0_lt q hq; omega
      exact hQ2_other_ndvd q (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩))
        (by omega) (fun hm => by have := (hsigAT_pf q hm).1; omega)
    · obtain ⟨_, _, _, hnat, hnq1⟩ := hw1_pf q hq
      exact hQ2_other_ndvd q (mem_union_right _ (mem_insert_of_mem (mem_union_right _ hq))) hnq1 hnat
  · intro q hq
    have hqF := mem_filter.mp (hw2_sub hq)
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqndD2 : ¬ q ∣ D2 := hqF.2.2
    have hqnotS2 : q ∉ S2 := fun h => hqndD2 ((prime_dvd_prod_prime_pow_iff hS2_pr hexp2_pos hqpr).mpr h)
    have hqneQ2 : q ≠ Q2 := by
      intro heq
      rw [heq] at hqF
      have hdiv := Nat.dvd_of_mem_primeFactors hqF.1
      have hmod1 : geom Q2 M2 ≡ 1 [MOD Q2] := by
        have h1 : geom Q2 M2 ≡ geom 0 M2 [MOD Q2] :=
          Nat.ModEq.sum fun i _ => (dvd_refl Q2).modEq_zero_nat.pow i
        have h0 : geom 0 M2 = 1 := by
          cases hM : M2 with
          | zero => omega
          | succ k => simp [geom, Finset.sum_range_succ']
        rwa [h0] at h1
      exact hQ2_pr.not_dvd_one ((hmod1.dvd_iff (dvd_refl Q2)).mp hdiv)
    refine ⟨hqF.2.1,
      fun h => hqnotS2 (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by have := (hA0 q h).2.2; omega), hqpr⟩)),
      fun h => hqnotS2 (mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_union_left _ h))))),
      fun h => hqnotS2 (mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_union_right _ h))))),
      fun h => hqnotS2 (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by have := hsigA0_lt q h; omega), hqpr⟩)),
      fun h => hqnotS2 (mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_union_left _ h)))),
      fun h => hqnotS2 (mem_union_right _ (h ▸ mem_insert_self Q1 _)),
      fun h => hqnotS2 (mem_union_right _ (mem_insert_of_mem (mem_union_right _ h))),
      hqneQ2, ?_⟩
    rw [hw2_val q hq]
    exact hQ2_exp q hqpr hqF.2.1 hqndD2
  · have h1 : (w2.primeFactors.card : ℝ) ≤
        (((geom Q2 M2).primeFactors.filter fun q => 2 ^ me < q ∧ ¬ q ∣ D2).card : ℝ) := by
      exact_mod_cast card_le_card hw2_sub
    have hdiv : (Mexp : ℝ) / (me : ℝ) = (4 * (L2 : ℝ)) * ((2 ^ me : ℕ) : ℝ) := by
      have hmepos_r : (0 : ℝ) < me := by exact_mod_cast hme_pos
      dsimp [Mexp]; push_cast; field_simp [hmepos_r.ne']
    have hlogM : Real.log ((Mexp : ℝ) / (me : ℝ)) + 1 ≤ (me : ℝ) := by
      rw [hdiv]
      exact log_const_mul_pow_two_le hL2_pos hlog2
    have hmul := mul_le_mul_of_nonneg_left hlogM (show (0 : ℝ) ≤ 144 * ((M2 - 1 : ℕ) : ℝ) by positivity)
    linarith only [h1, hQ2_omg, hmul, hC2]
  · have hw2_le : w2 ≤ geom Q2 M2 := Nat.div_le_self _ _
    have hLpos : M2 ≤ L2 * me * 2 ^ me := by
      have h1 : M2 ≤ 2 ^ me := hme_M2.le
      have h2 : 1 ≤ L2 * me := Nat.mul_pos hL2_pos hme_pos
      exact h1.trans (Nat.le_mul_of_pos_left _ h2)
    have hQ2_le' : Q2 ≤ 2 ^ (16 * (L2 * me * 2 ^ me)) := by
      have := hQ2_le.trans hX2_le
      rwa [show 16 * L2 * me * 2 ^ me = 16 * (L2 * me * 2 ^ me) by ring] at this
    calc w2 ≤ geom Q2 M2 := hw2_le
      _ ≤ 2 ^ (17 * M2 * (L2 * me * 2 ^ me)) := geom_le_pow_two_17 hQ2_pr.pos hM2_pos hLpos hQ2_le'
      _ = 2 ^ (17 * M2 * L2 * me * 2 ^ me) := by congr 1; ring

private lemma step5_KDe_bound
    {K P2 P3 Pstar M1 me L2 Q1 Q2 w1 w2 sigA0 sigAT : ℕ} {A1 T : Finset ℕ}
    {expE : ℕ → ℕ}
    (hP2 : P2.Prime) (hPstar : Pstar.Prime) (hL2_ge : 1 ≤ L2) (h2me_ge7 : 7 ≤ 2 ^ me)
    (hA1T_disj : Disjoint A1 T)
    (hA1T_prop : ∀ p ∈ A1 ∪ T, p.Prime ∧ 2 ^ me < p ∧ p ≡ P2 - 1 [MOD P2])
    (hsigAT_pos : 0 < sigAT) (hFprod_pos : 0 < sigA0 * w1 * w2)
    (hQ1_le : Q1 ≤ 2 ^ (16 * L2 * me * 2 ^ me))
    (hQ2_le : Q2 ≤ 2 ^ (16 * L2 * me * 2 ^ me))
    (hw1_le : w1 ≤ 2 ^ (17 * M1 * L2 * me * 2 ^ me))
    (hw2_le : w2 ≤ 2 ^ (17 * (P2 * P3) * L2 * me * 2 ^ me))
    (hKsig_le : K * 4 * sigA0 ^ Pstar ≤ 2 ^ (me * 2 ^ me))
    (hsigAT_le : sigAT ≤ 2 ^ (L2 * me * 2 ^ me))
    (hA1T_pow_le : (∏ p ∈ A1 ∪ T, p ^ P2) ≤ 2 ^ (L2 * me * 2 ^ me))
    (h2not : 2 ∉ insert Q2 (insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ (sigA0 * w1 * w2).primeFactors)))
    (hQ2not : Q2 ∉ insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ (sigA0 * w1 * w2).primeFactors))
    (hQ1not : Q1 ∉ T ∪ A1 ∪ sigAT.primeFactors ∪ (sigA0 * w1 * w2).primeFactors)
    (hdF : Disjoint (T ∪ A1 ∪ sigAT.primeFactors) (sigA0 * w1 * w2).primeFactors)
    (hdAT : Disjoint (T ∪ A1) sigAT.primeFactors)
    (hSe_pos : ∀ q ∈ (range (2 ^ me + 1)).filter Nat.Prime ∪
      insert 2 (insert Q2 (insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ (sigA0 * w1 * w2).primeFactors))), 0 < q)
    (hsmall_exp : ∀ q ∈ (range (2 ^ me + 1)).filter Nat.Prime,
      q ∉ insert 2 (insert Q2 (insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ (sigA0 * w1 * w2).primeFactors))) →
      expE q = 1)
    (hexp2 : expE 2 = 2) (hexpQ2 : expE Q2 = P2 * P3) (hexpQ1 : expE Q1 = 1)
    (hexpT : ∀ t' ∈ T, expE t' = P2) (hexpA1 : ∀ p ∈ A1, expE p = 1)
    (hexpAT : ∀ q ∈ sigAT.primeFactors, expE q = 1)
    (hexpF : ∀ q ∈ (sigA0 * w1 * w2).primeFactors, expE q = Pstar - (sigA0 * w1 * w2).factorization q) :
    K * (∏ q ∈ (range (2 ^ me + 1)).filter Nat.Prime ∪
      insert 2 (insert Q2 (insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ (sigA0 * w1 * w2).primeFactors))),
      q ^ expE q) ≤
      2 ^ (100 * Pstar * (P2 * P3 + M1 + 1) * L2 * me * 2 ^ me) := by
  let M2 := P2 * P3
  let Fprod := sigA0 * w1 * w2
  let Le := 100 * Pstar * (M2 + M1 + 1) * L2
  let Ssmall := (range (2 ^ me + 1)).filter Nat.Prime
  let Srest := insert 2 (insert Q2 (insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ Fprod.primeFactors)))
  have hsplit : (∏ q ∈ Ssmall ∪ Srest, q ^ expE q) ≤
      (∏ q ∈ Ssmall, q) * (∏ q ∈ Srest, q ^ expE q) :=
    prod_union_prime_pow_le hsmall_exp hSe_pos
  have hrest_le : (∏ q ∈ Srest, q ^ expE q) ≤
      4 * Q2 ^ M2 * Q1 * (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT * Fprod ^ Pstar := by
    dsimp [Srest]
    rw [prod_insert h2not, prod_insert hQ2not, prod_insert hQ1not,
      prod_union hdF, prod_union hdAT, prod_union hA1T_disj.symm]
    have h2_eq : 2 ^ expE 2 = 4 := by rw [hexp2]; decide
    have hQ2_eq : Q2 ^ expE Q2 = Q2 ^ M2 := by rw [hexpQ2]
    have hQ1_eq : Q1 ^ expE Q1 = Q1 := by rw [hexpQ1, pow_one]
    have hT_le : (∏ t' ∈ T, t' ^ expE t') ≤ ∏ p ∈ A1 ∪ T, p ^ P2 := by
      calc (∏ t' ∈ T, t' ^ expE t') = ∏ t' ∈ T, t' ^ P2 :=
            prod_congr rfl fun t' ht' => by rw [hexpT t' ht']
        _ ≤ ∏ p ∈ A1 ∪ T, p ^ P2 := prod_le_prod_of_subset_of_one_le subset_union_right
            fun p hp _ => one_le_pow₀ (hA1T_prop p hp).1.pos
    have hA1_le : (∏ p ∈ A1, p ^ expE p) ≤ ∏ p ∈ A1 ∪ T, p ^ P2 := by
      calc (∏ p ∈ A1, p ^ expE p) = ∏ p ∈ A1, p :=
            prod_congr rfl fun p hp => by rw [hexpA1 p hp, pow_one]
        _ ≤ ∏ p ∈ A1, p ^ P2 := prod_le_prod fun p _ => Nat.le_self_pow hP2.ne_zero p
        _ ≤ ∏ p ∈ A1 ∪ T, p ^ P2 := prod_le_prod_of_subset_of_one_le subset_union_left
            fun p hp _ => one_le_pow₀ (hA1T_prop p hp).1.pos
    have hAT_le : (∏ q ∈ sigAT.primeFactors, q ^ expE q) ≤ sigAT := by
      calc (∏ q ∈ sigAT.primeFactors, q ^ expE q) = ∏ q ∈ sigAT.primeFactors, q :=
            prod_congr rfl fun q hq => by rw [hexpAT q hq, pow_one]
        _ ≤ sigAT := Nat.le_of_dvd hsigAT_pos (Nat.prod_primeFactors_dvd sigAT)
    have hF_le : (∏ q ∈ Fprod.primeFactors, q ^ expE q) ≤ Fprod ^ Pstar := by
      rw [prod_congr rfl fun q hq => by rw [hexpF q hq]]
      exact prod_primeFactors_le_pow hFprod_pos fun q _ => Nat.sub_le Pstar _
    rw [h2_eq, hQ2_eq, hQ1_eq]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hT_le hA1_le) hAT_le) hF_le
    calc 4 * (Q2 ^ M2 * (Q1 * ((∏ x ∈ T, x ^ expE x) * (∏ x ∈ A1, x ^ expE x) *
            (∏ x ∈ sigAT.primeFactors, x ^ expE x) * (∏ x ∈ Fprod.primeFactors, x ^ expE x))))
        ≤ 4 * (Q2 ^ M2 * (Q1 * ((∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT * Fprod ^ Pstar))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmul))
      _ = 4 * Q2 ^ M2 * Q1 * (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT * Fprod ^ Pstar := by ring
  have hprim : (∏ q ∈ Ssmall, q) ≤ 2 ^ (me * 2 ^ me) := by
    calc (∏ q ∈ Ssmall, q) ≤ (2 ^ me) ^ (2 ^ me) := primorial_le_pow (2 ^ me) (by omega)
      _ = 2 ^ (me * 2 ^ me) := (pow_mul 2 me (2 ^ me)).symm
  have hQ2M2 : Q2 ^ M2 ≤ 2 ^ (16 * M2 * L2 * me * 2 ^ me) := by
    calc Q2 ^ M2 ≤ (2 ^ (16 * L2 * me * 2 ^ me)) ^ M2 := Nat.pow_le_pow_left hQ2_le M2
      _ = 2 ^ (16 * M2 * L2 * me * 2 ^ me) := by rw [← pow_mul]; congr 1; ring
  have hw1Ps : w1 ^ Pstar ≤ 2 ^ (17 * Pstar * M1 * L2 * me * 2 ^ me) := by
    calc w1 ^ Pstar ≤ (2 ^ (17 * M1 * L2 * me * 2 ^ me)) ^ Pstar := Nat.pow_le_pow_left hw1_le Pstar
      _ = 2 ^ (17 * Pstar * M1 * L2 * me * 2 ^ me) := by rw [← pow_mul]; congr 1; ring
  have hw2Ps : w2 ^ Pstar ≤ 2 ^ (17 * Pstar * M2 * L2 * me * 2 ^ me) := by
    calc w2 ^ Pstar ≤ (2 ^ (17 * M2 * L2 * me * 2 ^ me)) ^ Pstar := Nat.pow_le_pow_left hw2_le Pstar
      _ = 2 ^ (17 * Pstar * M2 * L2 * me * 2 ^ me) := by rw [← pow_mul]; congr 1; ring
  have hFpow : Fprod ^ Pstar = sigA0 ^ Pstar * w1 ^ Pstar * w2 ^ Pstar := by
    dsimp [Fprod]; rw [mul_pow, mul_pow]
  have hprod_le :
      (K * 4 * sigA0 ^ Pstar) * (∏ q ∈ Ssmall, q) *
        (Q2 ^ M2 * Q1 * (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT *
          w1 ^ Pstar * w2 ^ Pstar) ≤
      2 ^ ((2 + (16 * M2 + 19 + 17 * Pstar * M1 + 17 * Pstar * M2) * L2) * me * 2 ^ me) := by
    have h1 : (K * 4 * sigA0 ^ Pstar) * (∏ q ∈ Ssmall, q) ≤ 2 ^ (2 * me * 2 ^ me) := by
      calc (K * 4 * sigA0 ^ Pstar) * (∏ q ∈ Ssmall, q)
          ≤ 2 ^ (me * 2 ^ me) * 2 ^ (me * 2 ^ me) := Nat.mul_le_mul hKsig_le hprim
        _ = 2 ^ (2 * me * 2 ^ me) := by rw [← pow_add]; congr 1; ring
    have h2 : Q2 ^ M2 * Q1 ≤ 2 ^ ((16 * M2 + 16) * L2 * me * 2 ^ me) := by
      calc Q2 ^ M2 * Q1
          ≤ 2 ^ (16 * M2 * L2 * me * 2 ^ me) * 2 ^ (16 * L2 * me * 2 ^ me) := Nat.mul_le_mul hQ2M2 hQ1_le
        _ = 2 ^ ((16 * M2 + 16) * L2 * me * 2 ^ me) := by rw [← pow_add]; congr 1; ring
    have h3 : (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT ≤ 2 ^ (3 * L2 * me * 2 ^ me) := by
      calc (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT
          ≤ 2 ^ (L2 * me * 2 ^ me) * 2 ^ (L2 * me * 2 ^ me) * 2 ^ (L2 * me * 2 ^ me) :=
            Nat.mul_le_mul (Nat.mul_le_mul hA1T_pow_le hA1T_pow_le) hsigAT_le
        _ = 2 ^ (3 * L2 * me * 2 ^ me) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have h4 : w1 ^ Pstar * w2 ^ Pstar ≤ 2 ^ ((17 * Pstar * M1 + 17 * Pstar * M2) * L2 * me * 2 ^ me) := by
      calc w1 ^ Pstar * w2 ^ Pstar
          ≤ 2 ^ (17 * Pstar * M1 * L2 * me * 2 ^ me) * 2 ^ (17 * Pstar * M2 * L2 * me * 2 ^ me) :=
            Nat.mul_le_mul hw1Ps hw2Ps
        _ = 2 ^ ((17 * Pstar * M1 + 17 * Pstar * M2) * L2 * me * 2 ^ me) := by rw [← pow_add]; congr 1; ring
    have h234 : Q2 ^ M2 * Q1 * (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT *
        w1 ^ Pstar * w2 ^ Pstar ≤
        2 ^ ((16 * M2 + 19 + 17 * Pstar * M1 + 17 * Pstar * M2) * L2 * me * 2 ^ me) := by
      calc Q2 ^ M2 * Q1 * (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT *
              w1 ^ Pstar * w2 ^ Pstar
          = (Q2 ^ M2 * Q1) * ((∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT) *
              (w1 ^ Pstar * w2 ^ Pstar) := by ring
        _ ≤ 2 ^ ((16 * M2 + 16) * L2 * me * 2 ^ me) * 2 ^ (3 * L2 * me * 2 ^ me) *
              2 ^ ((17 * Pstar * M1 + 17 * Pstar * M2) * L2 * me * 2 ^ me) :=
            Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4
        _ = 2 ^ ((16 * M2 + 19 + 17 * Pstar * M1 + 17 * Pstar * M2) * L2 * me * 2 ^ me) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
    calc (K * 4 * sigA0 ^ Pstar) * (∏ q ∈ Ssmall, q) *
            (Q2 ^ M2 * Q1 * (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT *
              w1 ^ Pstar * w2 ^ Pstar)
        ≤ 2 ^ (2 * me * 2 ^ me) *
            2 ^ ((16 * M2 + 19 + 17 * Pstar * M1 + 17 * Pstar * M2) * L2 * me * 2 ^ me) :=
          Nat.mul_le_mul h1 h234
      _ = 2 ^ ((2 + (16 * M2 + 19 + 17 * Pstar * M1 + 17 * Pstar * M2) * L2) * me * 2 ^ me) := by
          rw [← pow_add]; congr 1; ring
  calc K * (∏ q ∈ Ssmall ∪ Srest, q ^ expE q)
      ≤ K * ((∏ q ∈ Ssmall, q) * (4 * Q2 ^ M2 * Q1 * (∏ p ∈ A1 ∪ T, p ^ P2) *
          (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT * Fprod ^ Pstar)) :=
        Nat.mul_le_mul_left K (hsplit.trans (Nat.mul_le_mul_left _ hrest_le))
    _ = (K * 4 * sigA0 ^ Pstar) * (∏ q ∈ Ssmall, q) *
          (Q2 ^ M2 * Q1 * (∏ p ∈ A1 ∪ T, p ^ P2) * (∏ p ∈ A1 ∪ T, p ^ P2) * sigAT *
            w1 ^ Pstar * w2 ^ Pstar) := by rw [hFpow]; ring
    _ ≤ 2 ^ ((2 + (16 * M2 + 19 + 17 * Pstar * M1 + 17 * Pstar * M2) * L2) * me * 2 ^ me) := hprod_le
    _ ≤ 2 ^ (Le * me * 2 ^ me) := by
        apply Nat.pow_le_pow_right (by decide)
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        have hPs1 : 1 ≤ Pstar := hPstar.pos
        dsimp [Le]
        have h1 : 16 * M2 + 19 + 17 * Pstar * M1 + 17 * Pstar * M2 ≤ 98 * Pstar * (M2 + M1 + 1) := by
          nlinarith only [hPs1]
        have hA : 1 ≤ Pstar * (M2 + M1 + 1) := Nat.mul_pos hPs1 (by omega)
        have h2 : 2 ≤ 2 * (Pstar * (M2 + M1 + 1)) * L2 := by nlinarith only [hA, hL2_ge]
        have h3 : (16 * M2 + 19 + 17 * Pstar * M1 + 17 * Pstar * M2) * L2 ≤
            (98 * Pstar * (M2 + M1 + 1)) * L2 := Nat.mul_le_mul_right L2 h1
        have h4 : 2 * (Pstar * (M2 + M1 + 1)) * L2 + (98 * Pstar * (M2 + M1 + 1)) * L2 =
            100 * Pstar * (M2 + M1 + 1) * L2 := by ring
        omega

private def step5_expE (Q2 M2 P2 Pstar Fprod : ℕ) (T : Finset ℕ) (q : ℕ) : ℕ :=
  if q = 2 then 2
  else if q = Q2 then M2
  else if q ∈ T then P2
  else if q ∈ Fprod.primeFactors then Pstar - Fprod.factorization q
  else 1

private def step5_resE (Q2 M2 P2 Pstar Fprod : ℕ) (T : Finset ℕ) (sigAT : ℕ)
    (aAT : ℕ → ℕ) (q : ℕ) : ℕ :=
  if q = 2 then 1
  else if q = Q2 then Q2 ^ (M2 - 1) - 1
  else if q ∈ T then q ^ (P2 - 1) - 1
  else if q ∈ Fprod.primeFactors then q ^ (Pstar - 1 - Fprod.factorization q) - 1
  else if q = Pstar then 2
  else if q ∈ sigAT.primeFactors then aAT q
  else 1

private lemma step5_congs_aux
    {j Q0 L0 P1 P2 P3 Pstar me Q1 Q2 Fprod sigAT e : ℕ} {A0 A1 T : Finset ℕ}
    {aAT : ℕ → ℕ}
    (hA0 : ∀ p ∈ A0, p.Prime ∧ 2 * j + 2 < p ∧ p < Q0)
    (hQ0L0 : Q0 < L0) (hL0P1 : L0 < P1)
    (hP2 : P2.Prime) (hP3 : P3.Prime) (hPstar : Pstar.Prime)
    (h5P1 : 5 < P1) (hP1P2 : P1 < P2) (hP2P3 : P2 < P3) (hP3Ps : P3 < Pstar)
    (hA1T_disj : Disjoint A1 T)
    (hA1T_prop : ∀ p ∈ A1 ∪ T, p.Prime ∧ 2 ^ me < p ∧ p ≡ P2 - 1 [MOD P2])
    (hsigAT_pf : ∀ q ∈ sigAT.primeFactors, 2 ^ me < q ∧ P2 ∣ q - 1)
    (hA1T_disj_sigAT : Disjoint (A1 ∪ T) sigAT.primeFactors)
    (hQ1_gt : 2 ^ me < Q1) (hQ1_notT : Q1 ∉ T) (hQ1_notAT : Q1 ∉ sigAT.primeFactors)
    (hQ2_pr : Q2.Prime) (hQ2_gt : 2 ^ me < Q2)
    (hQ2_notA1 : Q2 ∉ A1) (hQ2_notT : Q2 ∉ T) (hQ2_notAT : Q2 ∉ sigAT.primeFactors) (hQ2_neQ1 : Q2 ≠ Q1)
    (hme_Ps : Pstar < 2 ^ me)
    (hFprod_not_3 : 3 ∉ Fprod.primeFactors) (hFprod_not_Ps : Pstar ∉ Fprod.primeFactors)
    (hFprod_not_Q1 : Q1 ∉ Fprod.primeFactors)
    (hFprod_disj_A0 : Disjoint Fprod.primeFactors A0) (hFprod_disj_A1 : Disjoint Fprod.primeFactors A1)
    (hFprod_disj_AT : Disjoint Fprod.primeFactors sigAT.primeFactors)
    (haAT : ∀ q ∈ sigAT.primeFactors, ¬ q ∣ aAT q + 1)
    (he_pr : e.Prime)
    (hmod_at : ∀ q ∈ (range (2 ^ me + 1)).filter Nat.Prime ∪
      insert 2 (insert Q2 (insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ Fprod.primeFactors))),
      e ≡ step5_resE Q2 (P2 * P3) P2 Pstar Fprod T sigAT aAT q
        [MOD q ^ step5_expE Q2 (P2 * P3) P2 Pstar Fprod T q]) :
    Nat.mod e 4 = 1 ∧ Nat.mod e 3 = 1 ∧ Nat.mod e Pstar = 2 ∧
    (∀ q ∈ A0 ∪ A1 ∪ {Q1} ∪ sigAT.primeFactors, ¬ q ∣ e + 1) ∧
    (∀ q ∈ T ∪ {Q2}, q ∣ e + 1 ∧ Nat.mod (e ^ 2) q = 1) := by
  let M2 := P2 * P3
  let Se := (range (2 ^ me + 1)).filter Nat.Prime ∪
    insert 2 (insert Q2 (insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ Fprod.primeFactors)))
  have hM2_ge4 : 4 ≤ M2 := by
    have h1 := hP2.two_le; have h2 := hP3.two_le
    dsimp [M2]; nlinarith only [h1, h2]
  have hmem2 : 2 ∈ Se := mem_union_right _ (mem_insert_self 2 _)
  have hmem3 : 3 ∈ Se := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩)
  have hmemPs : Pstar ∈ Se := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hPstar⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hmod_at 2 hmem2
    have hm : e ≡ 1 [MOD 4] := by
      simpa only [step5_expE, step5_resE, ↓reduceIte, show 2 ^ 2 = 4 by decide] using h
    exact hm
  · have h := hmod_at 3 hmem3
    have h1 : 3 ≠ Q2 := by omega
    have h2 : 3 ∉ T := fun ht => by have := (hA1T_prop 3 (mem_union_right _ ht)).2.1; omega
    have h3 : 3 ≠ Pstar := by omega
    have h4 : 3 ∉ sigAT.primeFactors := fun ht => by have := (hsigAT_pf 3 ht).1; omega
    have h32 : (3 : ℕ) ≠ 2 := by decide
    have hm : e ≡ 1 [MOD 3] := by
      simpa only [step5_expE, step5_resE, h32, h1, h2, h3, h4, hFprod_not_3, ↓reduceIte, pow_one] using h
    exact hm
  · have h := hmod_at Pstar hmemPs
    have h1 : Pstar ≠ 2 := by omega
    have h2 : Pstar ≠ Q2 := by omega
    have h3 : Pstar ∉ T := fun ht => by have := (hA1T_prop Pstar (mem_union_right _ ht)).2.1; omega
    have hmod : e ≡ 2 [MOD Pstar] := by
      simpa only [step5_expE, step5_resE, h1, h2, h3, hFprod_not_Ps, ↓reduceIte, pow_one] using h
    exact Eq.trans hmod (Nat.mod_eq_of_lt (by omega : 2 < Pstar))
  · intro q hq
    simp only [mem_union, mem_singleton] at hq
    rcases hq with ((hq | hq) | hq) | hq
    · have hqpr := (hA0 q hq).1
      have hqlt : q < 2 ^ me := by have := (hA0 q hq).2.2; omega
      have hqSe : q ∈ Se := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩)
      have h1 : q ≠ 2 := by have := (hA0 q hq).2.1; omega
      have h2 : q ≠ Q2 := by omega
      have h3 : q ∉ T := fun ht => by have := (hA1T_prop q (mem_union_right _ ht)).2.1; omega
      have h4 : q ∉ Fprod.primeFactors := disjoint_right.mp hFprod_disj_A0 hq
      have h5 : q ≠ Pstar := by have := (hA0 q hq).2.2; omega
      have h6 : q ∉ sigAT.primeFactors := fun ht => by have := (hsigAT_pf q ht).1; omega
      have hmod : e ≡ 1 [MOD q] := by
        have h := hmod_at q hqSe
        simpa only [step5_expE, step5_resE, h1, h2, h3, h4, h5, h6, ↓reduceIte, pow_one] using h
      intro hdiv
      have hdiv2 : q ∣ 2 := ((hmod.add_right 1).dvd_iff (dvd_refl q)).mp hdiv
      have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
      have := hqpr.two_le; omega
    · have hqpr := (hA1T_prop q (mem_union_left _ hq)).1
      have hqSe : q ∈ Se := mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_left _ (mem_union_right _ hq))))))
      have h1 : q ≠ 2 := by have := (hA1T_prop q (mem_union_left _ hq)).2.1; omega
      have h2 : q ≠ Q2 := fun h => hQ2_notA1 (h ▸ hq)
      have h3 : q ∉ T := disjoint_left.mp hA1T_disj hq
      have h4 : q ∉ Fprod.primeFactors := disjoint_right.mp hFprod_disj_A1 hq
      have h5 : q ≠ Pstar := by have := (hA1T_prop q (mem_union_left _ hq)).2.1; omega
      have h6 : q ∉ sigAT.primeFactors := disjoint_left.mp hA1T_disj_sigAT (mem_union_left _ hq)
      have hmod : e ≡ 1 [MOD q] := by
        have h := hmod_at q hqSe
        simpa only [step5_expE, step5_resE, h1, h2, h3, h4, h5, h6, ↓reduceIte, pow_one] using h
      intro hdiv
      have hdiv2 : q ∣ 2 := ((hmod.add_right 1).dvd_iff (dvd_refl q)).mp hdiv
      have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
      have := hqpr.two_le; omega
    · rw [hq]
      have hqSe : Q1 ∈ Se := mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self Q1 _)))
      have h1 : Q1 ≠ 2 := by omega
      have h5 : Q1 ≠ Pstar := by omega
      have hmod : e ≡ 1 [MOD Q1] := by
        have h := hmod_at Q1 hqSe
        simpa only [step5_expE, step5_resE, h1, hQ2_neQ1.symm, hQ1_notT, hFprod_not_Q1, h5,
          hQ1_notAT, ↓reduceIte, pow_one] using h
      intro hdiv
      have hdiv2 : Q1 ∣ 2 := ((hmod.add_right 1).dvd_iff (dvd_refl Q1)).mp hdiv
      have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
      omega
    · have hqSe : q ∈ Se := mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_right _ hq)))))
      have h1 : q ≠ 2 := by have := (hsigAT_pf q hq).1; omega
      have h2 : q ≠ Q2 := fun h => hQ2_notAT (h ▸ hq)
      have h3 : q ∉ T := disjoint_right.mp (disjoint_of_subset_left subset_union_right hA1T_disj_sigAT) hq
      have h4 : q ∉ Fprod.primeFactors := disjoint_right.mp hFprod_disj_AT hq
      have h5 : q ≠ Pstar := by have := (hsigAT_pf q hq).1; omega
      have hmod : e ≡ aAT q [MOD q] := by
        have h := hmod_at q hqSe
        simpa only [step5_expE, step5_resE, h1, h2, h3, h4, h5, hq, ↓reduceIte, pow_one] using h
      intro hdiv
      exact haAT q hq (((hmod.add_right 1).dvd_iff (dvd_refl q)).mp hdiv)
  · intro q hq
    have hdiv_pr : q.Prime ∧ q ∣ e + 1 := by
      rcases mem_union.mp hq with hT | hQ2
      · have hqpr := (hA1T_prop q (mem_union_right _ hT)).1
        have hqSe : q ∈ Se := mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (mem_union_left _ (mem_union_left _ hT))))))
        have h1 : q ≠ 2 := by have := (hA1T_prop q (mem_union_right _ hT)).2.1; omega
        have h2 : q ≠ Q2 := fun h => hQ2_notT (h ▸ hT)
        have hmod := hmod_at q hqSe
        simp only [step5_expE, step5_resE, h1, h2, hT, ↓reduceIte] at hmod
        have hP2_eq : P2 = (P2 - 1) + 1 := by have := hP2.two_le; omega
        rw [hP2_eq] at hmod
        have hv := succ_exact_val_of_modEq hqpr hmod
        refine ⟨hqpr, (dvd_pow_self q (by have := hP2.two_le; omega)).trans
          ((hqpr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero e)).mpr hv.ge)⟩
      · rw [mem_singleton.mp hQ2]
        have hqSe : Q2 ∈ Se := mem_union_right _ (mem_insert_of_mem (mem_insert_self Q2 _))
        have h1 : Q2 ≠ 2 := by omega
        have hmod := hmod_at Q2 hqSe
        simp only [step5_expE, step5_resE, h1, ↓reduceIte] at hmod
        have hM2_eq : P2 * P3 = (P2 * P3 - 1) + 1 := by dsimp [M2] at hM2_ge4; omega
        rw [hM2_eq] at hmod
        have hv := succ_exact_val_of_modEq hQ2_pr hmod
        refine ⟨hQ2_pr, (dvd_pow_self Q2 (by dsimp [M2] at hM2_ge4; omega)).trans
          ((hQ2_pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero e)).mpr hv.ge)⟩
    obtain ⟨hqpr, hdiv⟩ := hdiv_pr
    refine ⟨hdiv, ?_⟩
    have hsq : q ∣ e ^ 2 - 1 := by
      have hid : e ^ 2 - 1 = (e - 1) * (e + 1) := by
        have he1 : 1 ≤ e := he_pr.pos
        zify [he1, one_le_pow₀ he1]
        ring
      rw [hid]
      exact hdiv.trans (dvd_mul_left _ _)
    have he2 : 1 ≤ e ^ 2 := one_le_pow₀ he_pr.pos
    have hmod1 : e ^ 2 ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' he2).mpr hsq).symm
    exact Eq.trans hmod1 (Nat.mod_eq_of_lt hqpr.one_lt)

private theorem step5_crt_data
    {K j Q0 L0 M0 P1 P2 P3 Pstar me L2 Q1 Q2 w1 w2 : ℕ} {A0 A1 T : Finset ℕ} {sigAT : ℕ}
    (hA0 : ∀ p ∈ A0, p.Prime ∧ 2 * j + 2 < p ∧ p < Q0)
    (hL0 : L0.Prime) (hL0_5 : 5 ≤ L0) (hQ0L0 : Q0 < L0) (hL0P1 : L0 < P1)
    (hP2 : P2.Prime) (hP3 : P3.Prime) (hPstar : Pstar.Prime)
    (h5P1 : 5 < P1) (hP1P2 : P1 < P2) (hP2P3 : P2 < P3) (hP3Ps : P3 < Pstar)
    (hA1T_disj : Disjoint A1 T)
    (hA1T_prop : ∀ p ∈ A1 ∪ T, p.Prime ∧ 2 ^ me < p ∧ p ≡ P2 - 1 [MOD P2])
    (hsigAT_pos : 0 < sigAT)
    (hsigAT_pf : ∀ q ∈ sigAT.primeFactors, 2 ^ me < q ∧ P2 ∣ q - 1)
    (hP1_sigA0 : (∏ p ∈ A0, geom p L0) < P1)
    (hQ1_pr : Q1.Prime) (hQ1_gt : 2 ^ me < Q1) (hQ1_le : Q1 ≤ 2 ^ (16 * L2 * me * 2 ^ me))
    (hQ1_notA1 : Q1 ∉ A1) (hQ1_notT : Q1 ∉ T) (hQ1_notAT : Q1 ∉ sigAT.primeFactors)
    (hw1_pos : 0 < w1) (hw1_le : w1 ≤ 2 ^ (17 * (M0 * P1) * L2 * me * 2 ^ me))
    (hw1_pf : ∀ q ∈ w1.primeFactors, 2 ^ me < q ∧ q ∉ A1 ∧ q ∉ T ∧ q ∉ sigAT.primeFactors ∧
      q ≠ Q1 ∧ w1.factorization q < Pstar - 1)
    (hQ2_pr : Q2.Prime) (hQ2_gt : 2 ^ me < Q2) (hQ2_le : Q2 ≤ 2 ^ (16 * L2 * me * 2 ^ me))
    (hQ2_notA1 : Q2 ∉ A1) (hQ2_notT : Q2 ∉ T) (hQ2_notAT : Q2 ∉ sigAT.primeFactors)
    (hQ2_neQ1 : Q2 ≠ Q1) (hQ2_notw1 : Q2 ∉ w1.primeFactors)
    (hw2_pos : 0 < w2) (hw2_le : w2 ≤ 2 ^ (17 * (P2 * P3) * L2 * me * 2 ^ me))
    (hw2_pf : ∀ q ∈ w2.primeFactors, 2 ^ me < q ∧ q ∉ A1 ∧ q ∉ T ∧ q ∉ sigAT.primeFactors ∧
      q ≠ Q1 ∧ q ∉ w1.primeFactors ∧ q ≠ Q2 ∧ w2.factorization q < Pstar - 1)
    (hL2_ge : 1 ≤ L2) (hme_Ps : Pstar < 2 ^ me)
    (hKsig_le : K * 4 * (∏ p ∈ A0, geom p L0) ^ Pstar ≤ 2 ^ (me * 2 ^ me))
    (hsigAT_le : sigAT ≤ 2 ^ (L2 * me * 2 ^ me))
    (hA1T_pow_le : (∏ p ∈ A1 ∪ T, p ^ P2) ≤ 2 ^ (L2 * me * 2 ^ me)) :
    let M1 := M0 * P1
    let M2 := P2 * P3
    let sigA0 := ∏ p ∈ A0, geom p L0
    let Fprod := sigA0 * w1 * w2
    let Le := 100 * Pstar * (M2 + M1 + 1) * L2
    let c0 := 2 * Q2 ^ (M2 - 1) * (∏ t' ∈ T, t' ^ (P2 - 1)) *
      (∏ q ∈ Fprod.primeFactors, q ^ (Pstar - 1 - Fprod.factorization q))
    ∃ De ae : ℕ, 0 < De ∧ 2 ^ me < De ∧ ae.Coprime De ∧ K * De ≤ 2 ^ (Le * me * 2 ^ me) ∧
      c0 ∣ De ∧ c0 ∣ ae + 1 ∧
      (∀ e : ℕ, e.Prime → e ≡ ae [MOD De] →
        ∀ p ∈ ((e + 1) / c0).primeFactors, 2 ^ me < p ∧ ¬ p ∣ De) ∧
      (∀ q ∈ sigAT.primeFactors, q.Prime ∧ q ∣ De ∧ ¬ q ∣ c0 ∧
        ∀ r : ℕ, q ∣ geom r 3 → ¬ (c0 * r ≡ ae + 1 [MOD q])) ∧
      (∀ q ∈ A0 ∪ A1 ∪ T ∪ sigA0.primeFactors ∪ sigAT.primeFactors ∪ {Q1, Q2} ∪
        w1.primeFactors ∪ w2.primeFactors, q ∣ De) ∧
      (∀ e : ℕ, e.Prime → e ≡ ae [MOD De] →
        Nat.mod e 4 = 1 ∧ Nat.mod e 3 = 1 ∧ Nat.mod e Pstar = 2 ∧
        (∀ q ∈ A0 ∪ A1 ∪ {Q1} ∪ sigAT.primeFactors, ¬ q ∣ e + 1) ∧
        (∀ q ∈ T ∪ {Q2}, q ∣ e + 1 ∧ Nat.mod (e ^ 2) q = 1)) := by
  dsimp only
  let M1 := M0 * P1
  let M2 := P2 * P3
  let sigA0 := ∏ p ∈ A0, geom p L0
  let Fprod := sigA0 * w1 * w2
  let Le := 100 * Pstar * (M2 + M1 + 1) * L2
  have hsigA0_pos : 0 < sigA0 := prod_pos fun p _ => geom_pos hL0.pos
  have hFprod_pos : 0 < Fprod := Nat.mul_pos (Nat.mul_pos hsigA0_pos hw1_pos) hw2_pos
  have h2me_ge7 : 7 ≤ 2 ^ me := by
    have : 7 ≤ Pstar := by omega
    omega
  have hsigA0_lt : ∀ q ∈ sigA0.primeFactors, q < P1 := fun q hq =>
    (Nat.le_of_dvd hsigA0_pos (Nat.dvd_of_mem_primeFactors hq)).trans_lt hP1_sigA0
  have hsigA0_geL0 : ∀ q ∈ sigA0.primeFactors, L0 ≤ q := fun q hq => by
    have hqpr := Nat.prime_of_mem_primeFactors hq
    obtain ⟨p, hp0, hqp⟩ := (hqpr.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hq)
    rcases geom_prime_dvd_cases hL0 hqpr (hA0 p hp0).1.pos hqp with rfl | hdvd
    · exact le_rfl
    · have := Nat.le_of_dvd (by have := hqpr.two_le; omega) hdvd.2.1; omega
  have hsigA0_cop_w1 : sigA0.Coprime w1 := by
    apply Nat.coprime_of_dvd
    intro q hqpr hq0 hq1
    have hlt := hsigA0_lt q (Nat.mem_primeFactors.mpr ⟨hqpr, hq0, hsigA0_pos.ne'⟩)
    have hgt := (hw1_pf q (Nat.mem_primeFactors.mpr ⟨hqpr, hq1, hw1_pos.ne'⟩)).1
    omega
  have hsigA0_cop_w2 : sigA0.Coprime w2 := by
    apply Nat.coprime_of_dvd
    intro q hqpr hq0 hq2
    have hlt := hsigA0_lt q (Nat.mem_primeFactors.mpr ⟨hqpr, hq0, hsigA0_pos.ne'⟩)
    have hgt := (hw2_pf q (Nat.mem_primeFactors.mpr ⟨hqpr, hq2, hw2_pos.ne'⟩)).1
    omega
  have hw1_cop_w2 : w1.Coprime w2 := by
    apply Nat.coprime_of_dvd
    intro q hqpr hq1 hq2
    have hnot := (hw2_pf q (Nat.mem_primeFactors.mpr ⟨hqpr, hq2, hw2_pos.ne'⟩)).2.2.2.2.2.1
    exact hnot (Nat.mem_primeFactors.mpr ⟨hqpr, hq1, hw1_pos.ne'⟩)
  have hFprod_pf : Fprod.primeFactors = sigA0.primeFactors ∪ w1.primeFactors ∪ w2.primeFactors := by
    dsimp [Fprod]
    rw [Nat.primeFactors_mul (Nat.mul_pos hsigA0_pos hw1_pos).ne' hw2_pos.ne',
      Nat.primeFactors_mul hsigA0_pos.ne' hw1_pos.ne']
  have hFprod_val_lt : ∀ q ∈ Fprod.primeFactors, Fprod.factorization q < Pstar - 1 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    rw [hFprod_pf] at hq
    dsimp [Fprod]
    rw [Nat.factorization_mul (Nat.mul_pos hsigA0_pos hw1_pos).ne' hw2_pos.ne',
      Nat.factorization_mul hsigA0_pos.ne' hw1_pos.ne', Finsupp.add_apply, Finsupp.add_apply]
    rcases mem_union.mp hq with hq01 | hq2
    · rcases mem_union.mp hq01 with hq0 | hq1
      · have h1 : w1.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hqpr.not_dvd_one (hsigA0_cop_w1 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq0) hd)
        have h2 : w2.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hqpr.not_dvd_one (hsigA0_cop_w2 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq0) hd)
        rw [h1, h2, add_zero, add_zero]
        have hv : 2 ^ sigA0.factorization q ≤ sigA0 :=
          (Nat.pow_le_pow_left hqpr.two_le _).trans
            (Nat.le_of_dvd hsigA0_pos ((hqpr.pow_dvd_iff_le_factorization hsigA0_pos.ne').mpr le_rfl))
        have hlt : sigA0.factorization q < 2 ^ sigA0.factorization q := Nat.lt_two_pow_self
        omega
      · have h0 : sigA0.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hqpr.not_dvd_one (hsigA0_cop_w1 ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hq1))
        have h2 : w2.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hqpr.not_dvd_one (hw1_cop_w2 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq1) hd)
        rw [h0, h2, zero_add, add_zero]
        exact (hw1_pf q hq1).2.2.2.2.2
    · have h0 : sigA0.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hqpr.not_dvd_one (hsigA0_cop_w2 ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hq2))
      have h1 : w1.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hqpr.not_dvd_one (hw1_cop_w2 ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hq2))
      rw [h0, h1, zero_add, zero_add]
      exact (hw2_pf q hq2).2.2.2.2.2.2.2
  let c0 := 2 * Q2 ^ (M2 - 1) * (∏ t' ∈ T, t' ^ (P2 - 1)) *
    (∏ q ∈ Fprod.primeFactors, q ^ (Pstar - 1 - Fprod.factorization q))
  have hA1T_disj_sigAT : Disjoint (A1 ∪ T) sigAT.primeFactors := disjoint_left.mpr fun p hp1 hq => by
    have hpr := (hA1T_prop p hp1).1
    have hneg := (hA1T_prop p hp1).2.2
    have hpos_mod : p ≡ 1 [MOD P2] := ((Nat.modEq_iff_dvd' hpr.one_lt.le).mpr (hsigAT_pf p hq).2).symm
    have h2 : P2 - 1 ≡ 1 [MOD P2] := hneg.symm.trans hpos_mod
    have hdiv2 : P2 ∣ 2 := by
      have hadd := h2.add_right 1
      rw [Nat.sub_add_cancel hP2.one_lt.le] at hadd
      exact (hadd.dvd_iff (dvd_refl P2)).mp (dvd_refl P2)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
    omega
  have hFprod_not_2 : 2 ∉ Fprod.primeFactors := by
    rw [hFprod_pf]; simp only [mem_union]
    rintro ((h | h) | h)
    · have := hsigA0_geL0 2 h; omega
    · have := (hw1_pf 2 h).1; omega
    · have := (hw2_pf 2 h).1; omega
  have hFprod_not_3 : 3 ∉ Fprod.primeFactors := by
    rw [hFprod_pf]; simp only [mem_union]
    rintro ((h | h) | h)
    · have := hsigA0_geL0 3 h; omega
    · have := (hw1_pf 3 h).1; omega
    · have := (hw2_pf 3 h).1; omega
  have hFprod_not_Ps : Pstar ∉ Fprod.primeFactors := by
    rw [hFprod_pf]; simp only [mem_union]
    rintro ((h | h) | h)
    · have := hsigA0_lt Pstar h; omega
    · have := (hw1_pf Pstar h).1; omega
    · have := (hw2_pf Pstar h).1; omega
  have hFprod_not_Q2 : Q2 ∉ Fprod.primeFactors := by
    rw [hFprod_pf]; simp only [mem_union]
    rintro ((h | h) | h)
    · have := hsigA0_lt Q2 h; omega
    · exact hQ2_notw1 h
    · exact (hw2_pf Q2 h).2.2.2.2.2.2.1 rfl
  have hFprod_not_Q1 : Q1 ∉ Fprod.primeFactors := by
    rw [hFprod_pf]; simp only [mem_union]
    rintro ((h | h) | h)
    · have := hsigA0_lt Q1 h; omega
    · exact (hw1_pf Q1 h).2.2.2.2.1 rfl
    · exact (hw2_pf Q1 h).2.2.2.2.1 rfl
  have hFprod_disj_A0 : Disjoint Fprod.primeFactors A0 := disjoint_left.mpr fun q hq hq0 => by
    rw [hFprod_pf] at hq; simp only [mem_union] at hq
    rcases hq with ((h | h) | h)
    · have := hsigA0_geL0 q h; have := (hA0 q hq0).2.2; omega
    · have := (hw1_pf q h).1; have := (hA0 q hq0).2.2; omega
    · have := (hw2_pf q h).1; have := (hA0 q hq0).2.2; omega
  have hFprod_disj_A1 : Disjoint Fprod.primeFactors A1 := disjoint_left.mpr fun q hq hq1 => by
    rw [hFprod_pf] at hq; simp only [mem_union] at hq
    rcases hq with ((h | h) | h)
    · have := hsigA0_lt q h; have := (hA1T_prop q (mem_union_left _ hq1)).2.1; omega
    · exact (hw1_pf q h).2.1 hq1
    · exact (hw2_pf q h).2.1 hq1
  have hFprod_disj_T : Disjoint Fprod.primeFactors T := disjoint_left.mpr fun q hq hqT => by
    rw [hFprod_pf] at hq; simp only [mem_union] at hq
    rcases hq with ((h | h) | h)
    · have := hsigA0_lt q h; have := (hA1T_prop q (mem_union_right _ hqT)).2.1; omega
    · exact (hw1_pf q h).2.2.1 hqT
    · exact (hw2_pf q h).2.2.1 hqT
  have hFprod_disj_AT : Disjoint Fprod.primeFactors sigAT.primeFactors := disjoint_left.mpr fun q hq hqAT => by
    rw [hFprod_pf] at hq; simp only [mem_union] at hq
    rcases hq with ((h | h) | h)
    · have := hsigA0_lt q h; have := (hsigAT_pf q hqAT).1; omega
    · exact (hw1_pf q h).2.2.2.1 hqAT
    · exact (hw2_pf q h).2.2.2.1 hqAT
  have haAT_ex : ∀ q : ℕ, ∃ a : ℕ, q ∈ sigAT.primeFactors →
      a < q ∧ a.Coprime q ∧ ¬ q ∣ a + 1 ∧ ∀ r : ℕ, q ∣ geom r 3 → ¬ (c0 * r ≡ a + 1 [MOD q]) := by
    intro q
    by_cases hq : q ∈ sigAT.primeFactors
    · have hqpr := Nat.prime_of_mem_primeFactors hq
      have hq7 : 7 ≤ q := by have := (hsigAT_pf q hq).1; omega
      obtain ⟨a, h1, h2, h3, h4⟩ := exists_good_residue_euler hqpr hq7 c0
      exact ⟨a, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨1, fun h => absurd h hq⟩
  choose aAT haAT using haAT_ex
  let Ssmall := (range (2 ^ me + 1)).filter Nat.Prime
  let Srest := insert 2 (insert Q2 (insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ Fprod.primeFactors)))
  let Se := Ssmall ∪ Srest
  have hSe_pr : ∀ q ∈ Se, q.Prime := by
    intro q hq
    simp only [Se, Ssmall, Srest, mem_union, mem_insert, mem_filter] at hq
    rcases hq with ⟨_, hpr⟩ | rfl | rfl | rfl | (((hq | hq) | hq) | hq)
    · exact hpr
    · exact Nat.prime_two
    · exact hQ2_pr
    · exact hQ1_pr
    · exact (hA1T_prop q (mem_union_right _ hq)).1
    · exact (hA1T_prop q (mem_union_left _ hq)).1
    · exact Nat.prime_of_mem_primeFactors hq
    · exact Nat.prime_of_mem_primeFactors hq
  let expE := step5_expE Q2 M2 P2 Pstar Fprod T
  let resE := step5_resE Q2 M2 P2 Pstar Fprod T sigAT aAT
  have hM2_ge4 : 4 ≤ M2 := by
    have h1 := hP2.two_le; have h2 := hP3.two_le
    dsimp [M2]; nlinarith only [h1, h2]
  have hexpE_pos : ∀ q ∈ Se, 1 ≤ expE q := fun q _ => by
    dsimp [expE, step5_expE]
    split_ifs with h1 h2 h3 h4
    · decide
    · omega
    · exact hP2.one_lt.le
    · have := hFprod_val_lt q h4; omega
    · exact le_rfl
  have hresE_cop : ∀ q ∈ Se, (resE q).Coprime q := by
    intro q hq
    have hqpr := hSe_pr q hq
    dsimp [resE, step5_resE]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact Nat.coprime_one_left q
    · rw [h2]; exact pow_pred_coprime hQ2_pr.pos (by omega)
    · exact pow_pred_coprime hqpr.pos (by have := hP2.two_le; omega)
    · have := hFprod_val_lt q h4; exact pow_pred_coprime hqpr.pos (by omega)
    · rw [h5]; exact (Nat.coprime_primes Nat.prime_two hPstar).mpr (by omega)
    · exact (haAT q h6).2.1
    · exact Nat.coprime_one_left q
  obtain ⟨ae, hae_cop, hae_mod⟩ := crt_prime_powers Se expE resE hSe_pr hresE_cop
  let De := ∏ q ∈ Se, q ^ expE q
  have hDe_pos : 0 < De := prod_prime_pow_pos hSe_pr
  have hDe_gt_2me : 2 ^ me < De := by
    have hQ2Se : Q2 ∈ Se := mem_union_right _ (mem_insert_of_mem (mem_insert_self Q2 _))
    have hQ2div : Q2 ∣ De := (prime_dvd_prod_prime_pow_iff hSe_pr hexpE_pos hQ2_pr).mpr hQ2Se
    exact hQ2_gt.trans_le (Nat.le_of_dvd hDe_pos hQ2div)
  have hKDe_le : K * De ≤ 2 ^ (Le * me * 2 ^ me) := by
    have h2not : 2 ∉ insert Q2 (insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ Fprod.primeFactors)) := by
      simp only [mem_insert, mem_union]
      rintro (h | h | (((h | h) | h) | h))
      · omega
      · omega
      · have := (hA1T_prop 2 (mem_union_right _ h)).2.1; omega
      · have := (hA1T_prop 2 (mem_union_left _ h)).2.1; omega
      · have := (hsigAT_pf 2 h).1; omega
      · exact hFprod_not_2 h
    have hQ2not : Q2 ∉ insert Q1 (T ∪ A1 ∪ sigAT.primeFactors ∪ Fprod.primeFactors) := by
      simp only [mem_insert, mem_union]
      rintro (h | (((h | h) | h) | h))
      · exact hQ2_neQ1 h
      · exact hQ2_notT h
      · exact hQ2_notA1 h
      · exact hQ2_notAT h
      · exact hFprod_not_Q2 h
    have hQ1not : Q1 ∉ T ∪ A1 ∪ sigAT.primeFactors ∪ Fprod.primeFactors := by
      simp only [mem_union]
      rintro (((h | h) | h) | h)
      · exact hQ1_notT h
      · exact hQ1_notA1 h
      · exact hQ1_notAT h
      · exact hFprod_not_Q1 h
    have hdF : Disjoint (T ∪ A1 ∪ sigAT.primeFactors) Fprod.primeFactors := by
      rw [disjoint_union_left, disjoint_union_left]
      exact ⟨⟨hFprod_disj_T.symm, hFprod_disj_A1.symm⟩, hFprod_disj_AT.symm⟩
    have hdAT : Disjoint (T ∪ A1) sigAT.primeFactors := by
      rw [union_comm]; exact hA1T_disj_sigAT
    exact step5_KDe_bound hP2 hPstar hL2_ge h2me_ge7 hA1T_disj hA1T_prop hsigAT_pos hFprod_pos
      hQ1_le hQ2_le hw1_le hw2_le hKsig_le hsigAT_le hA1T_pow_le h2not hQ2not hQ1not hdF hdAT
      (fun q hq => (hSe_pr q hq).pos)
      (fun q _ hqnot => by
        dsimp [expE, step5_expE]
        have hn2 : q ≠ 2 := fun h => hqnot (by rw [h]; exact mem_insert_self 2 _)
        have hnQ2 : q ≠ Q2 := fun h => hqnot (mem_insert_of_mem (by rw [h]; exact mem_insert_self Q2 _))
        have hnT : q ∉ T := fun h => hqnot (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))))
        have hnF : q ∉ Fprod.primeFactors := fun h => hqnot (mem_insert_of_mem (mem_insert_of_mem
          (mem_insert_of_mem (mem_union_right _ h))))
        simp [hn2, hnQ2, hnT, hnF])
      (by simp only [expE, step5_expE, ↓reduceIte])
      (by have hne : Q2 ≠ 2 := by omega
          simp only [expE, step5_expE, hne, ↓reduceIte]; rfl)
      (by have h1 : Q1 ≠ 2 := by omega
          simp only [expE, step5_expE, h1, hQ2_neQ1.symm, hQ1_notT, hFprod_not_Q1, ↓reduceIte])
      (fun t' ht' => by
        have h1 : t' ≠ 2 := by have := (hA1T_prop t' (mem_union_right _ ht')).2.1; omega
        have h2 : t' ≠ Q2 := fun h => hQ2_notT (h ▸ ht')
        simp only [expE, step5_expE, h1, h2, ht', ↓reduceIte])
      (fun p hp => by
        have h1 : p ≠ 2 := by have := (hA1T_prop p (mem_union_left _ hp)).2.1; omega
        have h2 : p ≠ Q2 := fun h => hQ2_notA1 (h ▸ hp)
        have h3 : p ∉ T := disjoint_left.mp hA1T_disj hp
        have h4 : p ∉ Fprod.primeFactors := disjoint_right.mp hFprod_disj_A1 hp
        simp only [expE, step5_expE, h1, h2, h3, h4, ↓reduceIte])
      (fun q hq => by
        have h1 : q ≠ 2 := by have := (hsigAT_pf q hq).1; omega
        have h2 : q ≠ Q2 := fun h => hQ2_notAT (h ▸ hq)
        have h3 : q ∉ T := disjoint_right.mp (disjoint_of_subset_left subset_union_right hA1T_disj_sigAT) hq
        have h4 : q ∉ Fprod.primeFactors := disjoint_right.mp hFprod_disj_AT hq
        simp only [expE, step5_expE, h1, h2, h3, h4, ↓reduceIte])
      (fun q hq => by
        have h1 : q ≠ 2 := fun h => hFprod_not_2 (h ▸ hq)
        have h2 : q ≠ Q2 := fun h => hFprod_not_Q2 (h ▸ hq)
        have h3 : q ∉ T := disjoint_left.mp hFprod_disj_T hq
        change step5_expE Q2 M2 P2 Pstar Fprod T q = Pstar - Fprod.factorization q
        have hq' : q ∈ Fprod.primeFactors := hq
        simp only [step5_expE, h1, h2, h3, hq', ↓reduceIte])
  let Tc0 := insert 2 (insert Q2 (T ∪ Fprod.primeFactors))
  let kc0 (q : ℕ) : ℕ :=
    if q = 2 then 1
    else if q = Q2 then M2 - 1
    else if q ∈ T then P2 - 1
    else Pstar - 1 - Fprod.factorization q
  have hc0_eq : c0 = ∏ q ∈ Tc0, q ^ kc0 q := by
    have h2n : 2 ∉ insert Q2 (T ∪ Fprod.primeFactors) := by
      simp only [mem_insert, mem_union]
      rintro (h | h | h)
      · omega
      · have := (hA1T_prop 2 (mem_union_right _ h)).2.1; omega
      · exact hFprod_not_2 h
    have hQ2n : Q2 ∉ T ∪ Fprod.primeFactors := by
      simp only [mem_union]; rintro (h | h); exact hQ2_notT h; exact hFprod_not_Q2 h
    dsimp [Tc0]
    rw [prod_insert h2n, prod_insert hQ2n, prod_union hFprod_disj_T.symm]
    have h1 : 2 ^ kc0 2 = 2 := by simp only [kc0, ↓reduceIte, pow_one]
    have h2 : Q2 ^ kc0 Q2 = Q2 ^ (M2 - 1) := by
      have hne : Q2 ≠ 2 := by omega
      simp only [kc0, hne, ↓reduceIte]
    have h3 : (∏ t' ∈ T, t' ^ kc0 t') = ∏ t' ∈ T, t' ^ (P2 - 1) :=
      prod_congr rfl fun t' ht' => by
        have h1' : t' ≠ 2 := by have := (hA1T_prop t' (mem_union_right _ ht')).2.1; omega
        have h2' : t' ≠ Q2 := fun h => hQ2_notT (h ▸ ht')
        simp only [kc0, h1', h2', ht', ↓reduceIte]
    have h4 : (∏ q ∈ Fprod.primeFactors, q ^ kc0 q) =
        ∏ q ∈ Fprod.primeFactors, q ^ (Pstar - 1 - Fprod.factorization q) :=
      prod_congr rfl fun q hq => by
        have h1' : q ≠ 2 := fun h => hFprod_not_2 (h ▸ hq)
        have h2' : q ≠ Q2 := fun h => hFprod_not_Q2 (h ▸ hq)
        have h3' : q ∉ T := disjoint_left.mp hFprod_disj_T hq
        simp only [kc0, h1', h2', h3', ↓reduceIte]
    rw [h1, h2, h3, h4]; dsimp [c0]; ring
  have hTc0_sub : Tc0 ⊆ Se := fun q hq => by
    simp only [Tc0, mem_insert, mem_union] at hq
    rcases hq with rfl | rfl | hq | hq
    · exact mem_union_right _ (mem_insert_self 2 _)
    · exact mem_union_right _ (mem_insert_of_mem (mem_insert_self q _))
    · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_left _ (mem_union_left _ hq))))))
    · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hq))))
  have hTc0_pr : ∀ q ∈ Tc0, q.Prime := fun q hq => hSe_pr q (hTc0_sub hq)
  have hkc0_pos : ∀ q ∈ Tc0, 1 ≤ kc0 q := fun q hq => by
    dsimp [kc0]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · omega
    · have := hP2.two_le; omega
    · have hqF : q ∈ Fprod.primeFactors := by
        simp only [Tc0, mem_insert, mem_union] at hq
        rcases hq with h | h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3
        · exact h
      have := hFprod_val_lt q hqF; omega
  have hexpE_Tc0 : ∀ q ∈ Tc0, expE q = kc0 q + 1 := fun q hq => by
    dsimp [expE, step5_expE, kc0]
    split_ifs with h1 h2 h3 h4
    · rfl
    · omega
    · have := hP2.two_le; omega
    · have := hFprod_val_lt q h4; omega
    · exfalso
      simp only [Tc0, mem_insert, mem_union] at hq
      rcases hq with h | h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h
  have hresE_Tc0 : ∀ q ∈ Tc0, resE q = q ^ kc0 q - 1 := fun q hq => by
    dsimp [resE, step5_resE, kc0]
    split_ifs with h1 h2 h3 h4
    · rw [h1]; decide
    · rw [h2]
    · rfl
    · rfl
    all_goals
      exfalso
      simp only [Tc0, mem_insert, mem_union] at hq
      rcases hq with h | h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h
  have hc0_dvd_De : c0 ∣ De := by
    rw [hc0_eq]
    have h1 : (∏ q ∈ Tc0, q ^ kc0 q) ∣ (∏ q ∈ Tc0, q ^ expE q) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q hq => pow_dvd_pow q (by rw [hexpE_Tc0 q hq]; omega)
    exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ hTc0_sub)
  have hc0_dvd_ae1 : c0 ∣ ae + 1 := by
    rw [hc0_eq]
    have haux : ∀ U : Finset ℕ, U ⊆ Tc0 → (∏ q ∈ U, q ^ kc0 q) ∣ ae + 1 := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | @insert p U hpU ih =>
        intro hUsub
        rw [prod_insert hpU]
        have hpTc0 := hUsub (mem_insert_self p U)
        have hpPr := hTc0_pr p hpTc0
        have hcop : (p ^ kc0 p).Coprime (∏ q ∈ U, q ^ kc0 q) := by
          apply Nat.Coprime.prod_right
          intro q hqU
          have hne : p ≠ q := fun h => hpU (h ▸ hqU)
          exact ((Nat.coprime_primes hpPr (hTc0_pr q (hUsub (mem_insert_of_mem hqU)))).mpr hne).pow _ _
        have hp_dvd : p ^ kc0 p ∣ ae + 1 := by
          have hmod := hae_mod p (hTc0_sub hpTc0)
          rw [hexpE_Tc0 p hpTc0, hresE_Tc0 p hpTc0] at hmod
          have hv := succ_exact_val_of_modEq hpPr hmod
          exact (hpPr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero ae)).mpr hv.ge
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd (ih fun q hq => hUsub (mem_insert_of_mem hq))
    exact haux Tc0 Subset.rfl
  refine ⟨De, ae, hDe_pos, hDe_gt_2me, hae_cop, hKDe_le, hc0_dvd_De, hc0_dvd_ae1, ?_, ?_, ?_, ?_⟩
  · intro e _ heMod p hp
    have hpPr := Nat.prime_of_mem_primeFactors hp
    have hval_Tc0 : ∀ q ∈ Tc0, (e + 1).factorization q = kc0 q := fun q hq => by
      have hmod := (heMod.of_dvd (dvd_prod_of_mem (fun x => x ^ expE x) (hTc0_sub hq))).trans
        (hae_mod q (hTc0_sub hq))
      rw [hexpE_Tc0 q hq, hresE_Tc0 q hq] at hmod
      exact succ_exact_val_of_modEq (hTc0_pr q hq) hmod
    have hq_res := exact_quot_of_factorization (G := e + 1) (T := Tc0) (k := kc0)
      (Nat.succ_ne_zero e) hTc0_pr hkc0_pos hval_Tc0
    rw [← hc0_eq] at hq_res
    obtain ⟨_, _, _, _, hupf, _⟩ := hq_res
    rw [hupf] at hp
    obtain ⟨hpE1, hpnotTc0⟩ := mem_sdiff.mp hp
    have hpdivE1 := Nat.dvd_of_mem_primeFactors hpE1
    have hpnotSe : p ∉ Se := by
      intro hpSe
      have hmod := (heMod.of_dvd (dvd_prod_of_mem (fun x => x ^ expE x) hpSe)).trans (hae_mod p hpSe)
      have hn2 : p ≠ 2 := fun h => hpnotTc0 (by rw [h]; exact mem_insert_self 2 _)
      have hnQ2 : p ≠ Q2 := fun h => hpnotTc0 (mem_insert_of_mem (by rw [h]; exact mem_insert_self Q2 _))
      have hnT : p ∉ T := fun h => hpnotTc0 (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h)))
      have hnF : p ∉ Fprod.primeFactors := fun h =>
        hpnotTc0 (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h)))
      simp only [expE, resE, step5_expE, step5_resE, hn2, hnQ2, hnT, hnF, ↓reduceIte, pow_one] at hmod
      split_ifs at hmod with hPs hAT
      · have hsucc : e + 1 ≡ 3 [MOD Pstar] := by rw [hPs] at hmod; exact hmod.add_right 1
        have hdiv3 : Pstar ∣ 3 := (hsucc.dvd_iff (dvd_refl Pstar)).mp (hPs ▸ hpdivE1)
        have := Nat.le_of_dvd (by decide : 0 < 3) hdiv3
        omega
      · exact (haAT p hAT).2.2.1 ((hmod.add_right 1).dvd_iff (dvd_refl p) |>.mp hpdivE1)
      · have hsucc : e + 1 ≡ 2 [MOD p] := hmod.add_right 1
        have hdiv2 : p ∣ 2 := (hsucc.dvd_iff (dvd_refl p)).mp hpdivE1
        have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
        have := hpPr.two_le; omega
    have hpndDe : ¬ p ∣ De := fun hd =>
      hpnotSe ((prime_dvd_prod_prime_pow_iff hSe_pr hexpE_pos hpPr).mp hd)
    refine ⟨?_, hpndDe⟩
    by_contra! hle
    exact hpnotSe (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hpPr⟩))
  · intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqSe : q ∈ Se := mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hq)))))
    have hqdivDe : q ∣ De := (prime_dvd_prod_prime_pow_iff hSe_pr hexpE_pos hqpr).mpr hqSe
    have hqnotTc0 : q ∉ Tc0 := by
      simp only [Tc0, mem_insert, mem_union]
      rintro (h | h | h | h)
      · have := (hsigAT_pf 2 (h ▸ hq)).1; omega
      · exact hQ2_notAT (h ▸ hq)
      · exact disjoint_left.mp hA1T_disj_sigAT (mem_union_right _ h) hq
      · exact disjoint_left.mp hFprod_disj_AT h hq
    have hqndc0 : ¬ q ∣ c0 := by
      rw [hc0_eq]
      exact fun hd => hqnotTc0 ((prime_dvd_prod_prime_pow_iff hTc0_pr hkc0_pos hqpr).mp hd)
    refine ⟨hqpr, hqdivDe, hqndc0, ?_⟩
    have hn2 : q ≠ 2 := fun h => hqnotTc0 (by rw [h]; exact mem_insert_self 2 _)
    have hnQ2 : q ≠ Q2 := fun h => hqnotTc0 (mem_insert_of_mem (by rw [h]; exact mem_insert_self Q2 _))
    have hnT : q ∉ T := fun h => hqnotTc0 (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h)))
    have hnF : q ∉ Fprod.primeFactors := fun h =>
      hqnotTc0 (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h)))
    have hnPs : q ≠ Pstar := by have := (hsigAT_pf q hq).1; omega
    have hmod_q : ae ≡ aAT q [MOD q] := by
      have h := hae_mod q hqSe
      simpa only [expE, resE, step5_expE, step5_resE, hn2, hnQ2, hnT, hnF, hnPs, hq, ↓reduceIte, pow_one] using h
    intro r hrdiv hcr
    exact (haAT q hq).2.2.2 r hrdiv (hcr.trans (hmod_q.add_right 1))
  · intro q hq
    have hqSe : q ∈ Se := by
      simp only [mem_union, mem_insert, mem_singleton] at hq
      rcases hq with (((((((h | h) | h) | h) | h) | (rfl | rfl)) | h) | h)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by have := (hA0 q h).2.2; omega), (hA0 q h).1⟩)
      · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (mem_union_left _ (mem_union_right _ h))))))
      · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))))
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by have := hsigA0_lt q h; omega),
          Nat.prime_of_mem_primeFactors h⟩)
      · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (mem_union_right _ h)))))
      · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self q _)))
      · exact mem_union_right _ (mem_insert_of_mem (mem_insert_self q _))
      · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_right _ (by rw [hFprod_pf]; exact mem_union_left _ (mem_union_right _ h))))))
      · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_right _ (by rw [hFprod_pf]; exact mem_union_right _ h)))))
    exact (prime_dvd_prod_prime_pow_iff hSe_pr hexpE_pos (hSe_pr q hqSe)).mpr hqSe
  · intro e he_pr he_mod
    have hmod_at : ∀ q ∈ Se, e ≡ resE q [MOD q ^ expE q] := fun q hq =>
      (he_mod.of_dvd (dvd_prod_of_mem (fun x => x ^ expE x) hq)).trans (hae_mod q hq)
    exact step5_congs_aux hA0 hQ0L0 hL0P1 hP2 hP3 hPstar h5P1 hP1P2 hP2P3 hP3Ps
      hA1T_disj hA1T_prop hsigAT_pf hA1T_disj_sigAT hQ1_gt hQ1_notT hQ1_notAT
      hQ2_pr hQ2_gt hQ2_notA1 hQ2_notT hQ2_notAT hQ2_neQ1 hme_Ps
      hFprod_not_3 hFprod_not_Ps hFprod_not_Q1
      hFprod_disj_A0 hFprod_disj_A1 hFprod_disj_AT (fun q hq => (haAT q hq).2.2.1) he_pr hmod_at

theorem step5_build_e {C_grh : ℝ} {K : ℕ} (hC : 0 < C_grh) (hG : GrhBound C_grh)
    (hK : 10000 ≤ K) (hKC : (10 ^ 10 : ℝ) * (C_grh + 1) ^ 2 ≤ K)
    {j Q0 L0 M0 P1 P2 P3 Pstar me C L2 Q1 Q2 w1 w2 : ℕ} {A0 A1 T : Finset ℕ} {sigAT : ℕ}
    (hA0 : ∀ p ∈ A0, p.Prime ∧ 2 * j + 2 < p ∧ p < Q0)
    (hL0 : L0.Prime) (hL0_5 : 5 ≤ L0) (hQ0L0 : Q0 < L0) (hL0P1 : L0 < P1)
    (hP2 : P2.Prime) (hP3 : P3.Prime) (hPstar : Pstar.Prime)
    (h5P1 : 5 < P1) (hP1P2 : P1 < P2) (hP2P3 : P2 < P3) (hP3Ps : P3 < Pstar)
    (hA1T_disj : Disjoint A1 T)
    (hA1T_prop : ∀ p ∈ A1 ∪ T, p.Prime ∧ 2 ^ me < p ∧ p ≡ P2 - 1 [MOD P2])
    (hsigAT_pos : 0 < sigAT)
    (hsigAT_pf : ∀ q ∈ sigAT.primeFactors, 2 ^ me < q ∧ P2 ∣ q - 1)
    (hP1_sigA0 : (∏ p ∈ A0, geom p L0) < P1)
    (hQ1_pr : Q1.Prime) (hQ1_gt : 2 ^ me < Q1) (hQ1_le : Q1 ≤ 2 ^ (16 * L2 * me * 2 ^ me))
    (hQ1_notA1 : Q1 ∉ A1) (hQ1_notT : Q1 ∉ T) (hQ1_notAT : Q1 ∉ sigAT.primeFactors)
    (hw1_pos : 0 < w1) (hw1_le : w1 ≤ 2 ^ (17 * (M0 * P1) * L2 * me * 2 ^ me))
    (hw1_pf : ∀ q ∈ w1.primeFactors, 2 ^ me < q ∧ q ∉ A1 ∧ q ∉ T ∧ q ∉ sigAT.primeFactors ∧
      q ≠ Q1 ∧ w1.factorization q < Pstar - 1)
    (hQ2_pr : Q2.Prime) (hQ2_gt : 2 ^ me < Q2) (hQ2_le : Q2 ≤ 2 ^ (16 * L2 * me * 2 ^ me))
    (hQ2_notA1 : Q2 ∉ A1) (hQ2_notT : Q2 ∉ T) (hQ2_notAT : Q2 ∉ sigAT.primeFactors)
    (hQ2_neQ1 : Q2 ≠ Q1) (hQ2_notw1 : Q2 ∉ w1.primeFactors)
    (hw2_pos : 0 < w2) (hw2_le : w2 ≤ 2 ^ (17 * (P2 * P3) * L2 * me * 2 ^ me))
    (hw2_pf : ∀ q ∈ w2.primeFactors, 2 ^ me < q ∧ q ∉ A1 ∧ q ∉ T ∧ q ∉ sigAT.primeFactors ∧
      q ≠ Q1 ∧ q ∉ w1.primeFactors ∧ q ≠ Q2 ∧ w2.factorization q < Pstar - 1)
    (hL2_ge : 1 ≤ L2) (hme_K : K ^ 6 ≤ 2 ^ me) (hme_Ps : Pstar < 2 ^ me)
    (hKsig_le : K * 4 * (∏ p ∈ A0, geom p L0) ^ Pstar ≤ 2 ^ (me * 2 ^ me))
    (hsigAT_le : sigAT ≤ 2 ^ (L2 * me * 2 ^ me))
    (hA1T_pow_le : (∏ p ∈ A1 ∪ T, p ^ P2) ≤ 2 ^ (L2 * me * 2 ^ me))
    (hcubeE : 24 * (16 * ((100 * Pstar * (P2 * P3 + M0 * P1 + 1) * L2 : ℕ) : ℝ) * (me : ℝ)) ≤
      ((2 ^ me : ℕ) : ℝ))
    (hlogE : 4 * (Real.log (4 * ((100 * Pstar * (P2 * P3 + M0 * P1 + 1) * L2 : ℕ) : ℝ)) + 1) ≤
      (me : ℝ))
    (hErrE : 912 * Real.exp (32 * ((100 * Pstar * (P2 * P3 + M0 * P1 + 1) * L2 : ℕ) : ℝ)) *
      ((sigAT.primeFactors.card : ℝ) / ((2 ^ me : ℕ) : ℝ) +
        (16 * ((100 * Pstar * (P2 * P3 + M0 * P1 + 1) * L2 : ℕ) : ℝ) * (me : ℝ) *
          ((2 ^ me : ℕ) : ℝ) + 1) * ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ 1)
    (hCE : 13 + 144 * (me : ℝ) ≤ (C : ℝ) / 2) :
    let M2 := P2 * P3
    let sigA0 := ∏ p ∈ A0, geom p L0
    let Fprod := sigA0 * w1 * w2
    let c0 := 2 * Q2 ^ (M2 - 1) * (∏ t' ∈ T, t' ^ (P2 - 1)) *
      (∏ q ∈ Fprod.primeFactors, q ^ (Pstar - 1 - Fprod.factorization q))
    ∃ e u : ℕ, e.Prime ∧ 2 ^ me < e ∧ Nat.mod e 4 = 1 ∧ Nat.mod e 3 = 1 ∧ Nat.mod e Pstar = 2 ∧
      e ∉ A0 ∧ e ∉ A1 ∧ e ∉ T ∧ e ∉ sigA0.primeFactors ∧ e ∉ sigAT.primeFactors ∧
      e ≠ Q1 ∧ e ∉ w1.primeFactors ∧ e ≠ Q2 ∧ e ∉ w2.primeFactors ∧
      c0 * u = e + 1 ∧ u ≠ 0 ∧
      (∀ p ∈ u.primeFactors, 2 ^ me < p ∧ p ∉ A0 ∧ p ∉ A1 ∧ p ∉ T ∧
        p ∉ sigA0.primeFactors ∧ p ∉ sigAT.primeFactors ∧ p ≠ Q1 ∧ p ∉ w1.primeFactors ∧
        p ≠ Q2 ∧ p ∉ w2.primeFactors ∧ p ≠ e ∧ u.factorization p < 3) ∧
      (∀ q ∈ A0 ∪ A1 ∪ {Q1} ∪ sigAT.primeFactors, ¬ q ∣ e + 1) ∧
      (∀ q ∈ T ∪ {Q2}, q ∣ e + 1 ∧ Nat.mod (e ^ 2) q = 1) ∧
      (u.primeFactors.card : ℝ) +
        ((sigAT.primeFactors.filter fun q => hasHit3 u q = true).card : ℝ) ≤ (C : ℝ) / 2 := by
  dsimp only
  let M1 := M0 * P1
  let M2 := P2 * P3
  let sigA0 := ∏ p ∈ A0, geom p L0
  let Fprod := sigA0 * w1 * w2
  let Le := 100 * Pstar * (M2 + M1 + 1) * L2
  let c0 := 2 * Q2 ^ (M2 - 1) * (∏ t' ∈ T, t' ^ (P2 - 1)) *
    (∏ q ∈ Fprod.primeFactors, q ^ (Pstar - 1 - Fprod.factorization q))
  have hme_pos : 0 < me := by
    by_contra h0
    have hm0 : me = 0 := by omega
    rw [hm0, pow_zero] at hme_Ps
    omega
  obtain ⟨De, ae, hDe_pos, hDe_gt_2me, hae_cop, hKDe_le, hc0_dvd_De, hc0_dvd_ae1,
    hAvoid, hQ_cond, hdivDe, hcongs⟩ :=
    step5_crt_data hA0 hL0 hL0_5 hQ0L0 hL0P1 hP2 hP3 hPstar h5P1 hP1P2 hP2P3 hP3Ps
      hA1T_disj hA1T_prop hsigAT_pos hsigAT_pf hP1_sigA0 hQ1_pr hQ1_gt hQ1_le hQ1_notA1
      hQ1_notT hQ1_notAT hw1_pos hw1_le hw1_pf hQ2_pr hQ2_gt hQ2_le hQ2_notA1 hQ2_notT
      hQ2_notAT hQ2_neQ1 hQ2_notw1 hw2_pos hw2_le hw2_pf hL2_ge hme_Ps hKsig_le hsigAT_le hA1T_pow_le
  let Mexp := 4 * Le * me * 2 ^ me
  have hRe_4 : (K * De) ^ 4 ≤ 2 ^ Mexp := by
    calc (K * De) ^ 4 ≤ (2 ^ (Le * me * 2 ^ me)) ^ 4 := Nat.pow_le_pow_left hKDe_le 4
      _ = 2 ^ Mexp := by rw [← pow_mul]; congr 1; dsimp [Mexp]; ring
  have hXe_le : (K * De) ^ 16 ≤ 2 ^ (16 * Le * me * 2 ^ me) := by
    calc (K * De) ^ 16 ≤ (2 ^ (Le * me * 2 ^ me)) ^ 16 := Nat.pow_le_pow_left hKDe_le 16
      _ = 2 ^ (16 * Le * me * 2 ^ me) := by rw [← pow_mul]; congr 1; ring
  have hlogXe : Real.log (((K * De) ^ 16 : ℕ) : ℝ) ≤ 16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
    have h1 : Real.log (((K * De) ^ 16 : ℕ) : ℝ) ≤ Real.log ((2 ^ (16 * Le * me * 2 ^ me) : ℕ) : ℝ) := by
      apply Real.log_le_log
      · have : 1 ≤ (K * De) ^ 16 := one_le_pow₀ (Nat.mul_pos (by omega) hDe_pos)
        exact_mod_cast (show 0 < (K * De) ^ 16 by omega)
      · exact_mod_cast hXe_le
    have h2 := log_pow_two_le (16 * Le * me * 2 ^ me)
    have hcast : ((16 * Le * me * 2 ^ me : ℕ) : ℝ) =
        16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1, h2, hcast]
  have hlogXe_ratio : Real.log (((K * De) ^ 16 : ℕ) : ℝ) / Real.log (((2 ^ me : ℕ) : ℝ)) ≤
      16 * (Le : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2me : Real.log (((2 ^ me : ℕ) : ℝ)) = (me : ℝ) * Real.log 2 := by
      have : ((2 ^ me : ℕ) : ℝ) = (2 : ℝ) ^ me := by push_cast; rfl
      rw [this, Real.log_pow]
    have hlog2me_pos : 0 < Real.log (((2 ^ me : ℕ) : ℝ)) := by
      rw [hlog2me]
      have hmep : (0 : ℝ) < me := by exact_mod_cast hme_pos
      positivity
    rw [div_le_iff₀ hlog2me_pos]
    have h1 : Real.log (((K * De) ^ 16 : ℕ) : ℝ) ≤ Real.log ((2 ^ (16 * Le * me * 2 ^ me) : ℕ) : ℝ) := by
      apply Real.log_le_log
      · have : 1 ≤ (K * De) ^ 16 := one_le_pow₀ (Nat.mul_pos (by omega) hDe_pos)
        exact_mod_cast (show 0 < (K * De) ^ 16 by omega)
      · exact_mod_cast hXe_le
    have hcast : ((2 ^ (16 * Le * me * 2 ^ me) : ℕ) : ℝ) = (2 : ℝ) ^ (16 * Le * me * 2 ^ me) := by
      push_cast; rfl
    rw [hcast, Real.log_pow] at h1
    rw [hlog2me]
    have hre : ((16 * Le * me * 2 ^ me : ℕ) : ℝ) * Real.log 2 =
        16 * (Le : ℝ) * ((2 ^ me : ℕ) : ℝ) * ((me : ℝ) * Real.log 2) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    linarith only [h1, hre]
  have hYR4 : 2 ^ me ≤ (K * De) ^ 4 :=
    hDe_gt_2me.le.trans ((Nat.le_mul_of_pos_left De (by omega)).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  have hcube_small : 24 * Real.log (((K * De) ^ 16 : ℕ) : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlogXe (by norm_num : (0 : ℝ) ≤ 24)
    have h2 := mul_le_mul_of_nonneg_right hcubeE (show (0 : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) by positivity)
    have hre : 24 * (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ)) =
        (24 * (16 * ((100 * Pstar * (P2 * P3 + M0 * P1 + 1) * L2 : ℕ) : ℝ) * (me : ℝ))) *
          ((2 ^ me : ℕ) : ℝ) := by dsimp [Le, M2, M1]; ring
    have hsq : ((2 ^ me : ℕ) : ℝ) * ((2 ^ me : ℕ) : ℝ) = ((2 ^ me : ℕ) : ℝ) ^ 2 := by ring
    linarith only [h1, h2, hre, hsq]
  have hLe_pos : 1 ≤ Le :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hPstar.pos) (by omega)) hL2_ge
  have hme_le_Mexp : me ≤ Mexp := by
    dsimp [Mexp]
    have h1 : 1 ≤ 4 * Le := by omega
    have h2 : 1 ≤ 2 ^ me := Nat.one_le_pow me 2 (by decide)
    calc me = 1 * me * 1 := by ring
      _ ≤ 4 * Le * me * 2 ^ me := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  obtain ⟨e, he_pr, he_gt, _, he_mod, hu_cf, he_bound⟩ :=
    select_Euler_good (Qset := sigAT.primeFactors) (c0 := c0) (m := me) (M := Mexp)
      hC hG hK hKC hDe_pos hae_cop hc0_dvd_De hc0_dvd_ae1 hme_K hYR4
      hme_le_Mexp hRe_4 hcube_small hAvoid hQ_cond
  have hDe_lt_e : De < e := by
    rw [sqrt_pow_sixteen (K * De)] at he_gt
    have h1 : De ≤ (K * De) ^ 8 :=
      (Nat.le_mul_of_pos_left De (by omega)).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
    exact h1.trans_lt he_gt
  have he_ndDe : ¬ e ∣ De := fun hd => by have := Nat.le_of_dvd hDe_pos hd; omega
  let u := (e + 1) / c0
  have hc0e : c0 ∣ e + 1 := ((he_mod.of_dvd hc0_dvd_De).add_right 1).dvd_iff (dvd_refl c0) |>.mpr hc0_dvd_ae1
  have hcu : c0 * u = e + 1 := Nat.mul_div_cancel' hc0e
  have hu_ne0 : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hcu; omega
  obtain ⟨he4, he3, hePs, hnotdiv, hdivTQ2⟩ := hcongs e he_pr he_mod
  have hnot_of_ndDe : ∀ x : ℕ, ¬ x ∣ De →
      x ∉ A0 ∧ x ∉ A1 ∧ x ∉ T ∧ x ∉ sigA0.primeFactors ∧ x ∉ sigAT.primeFactors ∧
      x ≠ Q1 ∧ x ∉ w1.primeFactors ∧ x ≠ Q2 ∧ x ∉ w2.primeFactors := by
    intro x hx
    refine ⟨
      fun h => hx (hdivDe x (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))))))),
      fun h => hx (hdivDe x (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))))))),
      fun h => hx (hdivDe x (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_left _ (mem_union_right _ h))))))),
      fun h => hx (hdivDe x (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_right _ h)))))),
      fun h => hx (hdivDe x (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ h))))),
      fun h => hx (hdivDe x (mem_union_left _ (mem_union_left _ (mem_union_right _ (by rw [h]; simp))))),
      fun h => hx (hdivDe x (mem_union_left _ (mem_union_right _ h))),
      fun h => hx (hdivDe x (mem_union_left _ (mem_union_left _ (mem_union_right _ (by rw [h]; simp))))),
      fun h => hx (hdivDe x (mem_union_right _ h))⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hnot_of_ndDe e he_ndDe
  refine ⟨e, u, he_pr, hDe_gt_2me.trans hDe_lt_e, he4, he3, hePs,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hcu, hu_ne0, ?_, hnotdiv, hdivTQ2, ?_⟩
  · intro p hp
    obtain ⟨hpm, hpndDe⟩ := hAvoid e he_pr he_mod p hp
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hnot_of_ndDe p hpndDe
    have hpne : p ≠ e := fun heq => by
      have hdiv : p ∣ e + 1 := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hc0e)
      rw [heq] at hdiv
      exact he_pr.not_dvd_one ((Nat.dvd_add_right (dvd_refl e)).mp hdiv)
    exact ⟨hpm, p1, p2, p3, p4, p5, p6, p7, p8, p9, hpne, hu_cf p hp⟩
  · have hdiv : (Mexp : ℝ) / (me : ℝ) = (4 * (Le : ℝ)) * ((2 ^ me : ℕ) : ℝ) := by
      have hmepos_r : (0 : ℝ) < me := by exact_mod_cast hme_pos
      dsimp [Mexp]; push_cast; field_simp [hmepos_r.ne']
    have hlogM : Real.log ((Mexp : ℝ) / (me : ℝ)) + 1 ≤ (me : ℝ) := by
      rw [hdiv]
      exact log_const_mul_pow_two_le hLe_pos hlogE
    have hKphi_le : Real.exp (2 * (Real.log (((K * De) ^ 16 : ℕ) : ℝ) /
        Real.log (((2 ^ me : ℕ) : ℝ))) / ((2 ^ me : ℕ) : ℝ)) ≤ Real.exp (32 * (Le : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h2mepos : (0 : ℝ) < ((2 ^ me : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ h2mepos]
      have hmul := mul_le_mul_of_nonneg_left hlogXe_ratio (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hmul]
    have hbr_le : (sigAT.primeFactors.card : ℝ) / ((2 ^ me : ℕ) : ℝ) +
        (Real.log (((K * De) ^ 16 : ℕ) : ℝ) + 1) * ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ) ≤
        (sigAT.primeFactors.card : ℝ) / ((2 ^ me : ℕ) : ℝ) +
        (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1) * ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ) := by
      have hsnn : 0 ≤ ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ) := sum_nonneg fun _ _ => by positivity
      have hlog1 : Real.log (((K * De) ^ 16 : ℕ) : ℝ) + 1 ≤
          16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1 := by linarith only [hlogXe]
      have h1 := mul_le_mul_of_nonneg_right hlog1 hsnn
      linarith only [h1]
    have hbr_nn : 0 ≤ (sigAT.primeFactors.card : ℝ) / ((2 ^ me : ℕ) : ℝ) +
        (Real.log (((K * De) ^ 16 : ℕ) : ℝ) + 1) * ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ) := by
      have hsnn : 0 ≤ ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ) := sum_nonneg fun _ _ => by positivity
      have hlognn : 0 ≤ Real.log (((K * De) ^ 16 : ℕ) : ℝ) := by
        apply Real.log_nonneg
        have : 1 ≤ (K * De) ^ 16 := one_le_pow₀ (Nat.mul_pos (by omega) hDe_pos)
        exact_mod_cast this
      positivity
    have herr_le : 912 * Real.exp (2 * (Real.log (((K * De) ^ 16 : ℕ) : ℝ) /
        Real.log (((2 ^ me : ℕ) : ℝ))) / ((2 ^ me : ℕ) : ℝ)) *
        ((sigAT.primeFactors.card : ℝ) / ((2 ^ me : ℕ) : ℝ) +
          (Real.log (((K * De) ^ 16 : ℕ) : ℝ) + 1) * ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hKphi_le (by norm_num : (0 : ℝ) ≤ 912))
        hbr_le hbr_nn (by positivity)
      exact h1.trans hErrE
    change (u.primeFactors.card : ℝ) +
      ((sigAT.primeFactors.filter fun q => hasHit3 u q = true).card : ℝ) ≤
      12 + 144 * (Real.log ((Mexp : ℝ) / (me : ℝ)) + 1) +
      912 * Real.exp (2 * (Real.log (((K * De) ^ 16 : ℕ) : ℝ) /
        Real.log (((2 ^ me : ℕ) : ℝ))) / ((2 ^ me : ℕ) : ℝ)) *
        ((sigAT.primeFactors.card : ℝ) / ((2 ^ me : ℕ) : ℝ) +
          (Real.log (((K * De) ^ 16 : ℕ) : ℝ) + 1) * ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ)) at he_bound
    linarith only [he_bound, hlogM, herr_le, hCE]

end RepairShortBudget.Steps

namespace RepairShortBudget.Main

open Finset
open RepairShortBudget.Geom
open RepairShortBudget.Analytic
open RepairShortBudget.Selection
open RepairShortBudget.Euler
open RepairShortBudget.Helpers
open RepairShortBudget.Steps

private lemma cube_le_two_pow {n : ℕ} (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsq : 10 * k ≤ k * k := Nat.mul_le_mul_right k hk
    have hcube : 10 * k ^ 2 ≤ k ^ 3 := by
      calc 10 * k ^ 2 = (10 * k) * k := by ring
        _ ≤ (k * k) * k := Nat.mul_le_mul_right k hsq
        _ = k ^ 3 := by ring
    have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith only [hk, hsq, hcube]
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := h1
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma sq_le_two_pow {n : ℕ} (hn : 10 ≤ n) : n ^ 2 ≤ 2 ^ n :=
  (by nlinarith only [hn] : n ^ 2 ≤ n ^ 3).trans (cube_le_two_pow hn)

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < 1 - x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hle : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ hpos]; linarith
  have hinv : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ hpos]
    nlinarith only [hx0, hx1]
  exact hle.trans hinv

private lemma geom_div_pow_eq_factor {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ((geom p L : ℕ) : ℝ) / ((p ^ (L - 1) : ℕ) : ℝ) =
      Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor L p := by
  unfold geom Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [Nat.cast_sum, Finset.sum_div]
  rw [← Finset.sum_range_reflect (fun i => (1 : ℝ) / (p : ℝ) ^ i) L]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiL : i < L := mem_range.mp hi
  have hpow : (p : ℝ) ^ (L - 1 - i) * (p : ℝ) ^ i = (p : ℝ) ^ (L - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ L - 1)]
  rw [Nat.cast_pow, Nat.cast_pow, div_eq_div_iff (pow_pos hpR _).ne' (pow_pos hpR _).ne']
  linarith [hpow]

private lemma two_mul_add_ten_le_pow_two {s : ℕ} (hs : 5 ≤ s) : 2 * s + 10 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    rw [pow_succ]; omega

private lemma odd_prod_finset {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ S, Odd (f x)) :
    Odd (∏ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx]
    exact (hf x (mem_insert_self x S)).mul (ih fun y hy => hf y (mem_insert_of_mem hy))

private lemma one_le_prod_real {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, (1 : ℝ) ≤ f x) :
    (1 : ℝ) ≤ ∏ x ∈ S, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx]
    have h1 := hf x (mem_insert_self x S)
    have h2 := ih fun y hy => hf y (mem_insert_of_mem hy)
    nlinarith only [h1, h2]

private lemma sum_union_le_nonneg {S1 S2 : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S1 ∪ S2, f x ≤ (∑ x ∈ S1, f x) + ∑ x ∈ S2, f x := by
  have h := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := f)
  have hnn : 0 ≤ ∑ x ∈ S1 ∩ S2, f x := Finset.sum_nonneg fun x _ => hf x
  linarith only [h, hnn]

private lemma one_lt_geom_div_pow {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    (1 : ℝ) < ((geom p d : ℕ) : ℝ) / ((p ^ (d - 1) : ℕ) : ℝ) := by
  have hpow_pos : (0 : ℝ) < ((p ^ (d - 1) : ℕ) : ℝ) := by positivity
  rw [one_lt_div hpow_pos]
  have hlt : p ^ (d - 1) < geom p d := by
    unfold geom
    have hsplit : d = (d - 1) + 1 := by omega
    conv_rhs => rw [hsplit]
    rw [Finset.sum_range_succ]
    have h0 : 0 < ∑ i ∈ range (d - 1), p ^ i := by
      have h0mem : 0 ∈ range (d - 1) := mem_range.mpr (by omega)
      have hle : p ^ 0 ≤ ∑ i ∈ range (d - 1), p ^ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0mem
      simp only [pow_zero] at hle
      omega
    omega
  exact_mod_cast hlt

private lemma mul_prod_compl_eq_prod_pow {m P : ℕ} (hm : 0 < m)
    (hk : ∀ q ∈ m.primeFactors, m.factorization q ≤ P) :
    m * (∏ q ∈ m.primeFactors, q ^ (P - m.factorization q)) =
      ∏ q ∈ m.primeFactors, q ^ P := by
  have hself : ∏ q ∈ m.primeFactors, q ^ m.factorization q = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm.ne'
  conv_lhs => arg 1; rw [← hself]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [← pow_add, Nat.add_sub_of_le (hk q hq)]

private lemma exists_large_s {j K P1 P2 P3 Pstar M0 Rmul B0 L1 L1' L2 Le sigA0 prodA0 cardA0 : ℕ}
    (hj : 0 < j) (hP2 : 1 ≤ P2) (hPstar : 1 ≤ Pstar) (hB0 : 1 ≤ B0)
    (hL1 : 1 ≤ L1) (hL1' : L1' = 5 * L1) (hL2 : L2 = 40 * (M0 * P1 + Pstar + 1) * L1')
    (hLe : Le = 100 * Pstar * (P2 * P3 + M0 * P1 + 1) * L2)
    (hprodA0 : 1 ≤ prodA0) (hsigA0 : 1 ≤ sigA0) :
    ∃ s : ℕ, 5 ≤ s ∧
      let m0 := 2 ^ s
      let me := m0 + 2 * s + 10
      let C := B0 * me
      K ^ 6 ≤ 2 ^ m0 ∧
      Pstar < 2 ^ m0 ∧ M0 * P1 < 2 ^ me ∧ P2 * P3 < 2 ^ me ∧
      216 * ((P2 - 1 : ℕ) : ℝ) * ((5 * s : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) ∧
      2400 * (P2 : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ (2 ^ s) : ℕ) : ℝ) ∧
      (((Rmul + 1) * C : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2) ≤ ((2 ^ (m0 + 5 * s) : ℕ) : ℝ) ∧
      (((Rmul + 1) * C : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2) * (m0 : ℝ) ≤
        ((2 ^ (m0 + 5 * s) : ℕ) : ℝ) ∧
      K * prodA0 ≤ 2 ^ (me * 2 ^ me) ∧
      K ≤ 2 ^ (me * 2 ^ me) ∧
      K * 4 * sigA0 ^ Pstar ≤ 2 ^ (me * 2 ^ me) ∧
      12 * ((M0 * P1 : ℕ) : ℝ) * (16 * (L1' : ℝ) * (me : ℝ)) ≤ ((2 ^ me : ℕ) : ℝ) ∧
      12 * ((P2 * P3 : ℕ) : ℝ) * (16 * (L2 : ℝ) * (me : ℝ)) ≤ ((2 ^ me : ℕ) : ℝ) ∧
      24 * (16 * (Le : ℝ) * (me : ℝ)) ≤ ((2 ^ me : ℕ) : ℝ) ∧
      4 * (Real.log (4 * (L1' : ℝ)) + 1) ≤ (me : ℝ) ∧
      4 * (Real.log (4 * (L2 : ℝ)) + 1) ≤ (me : ℝ) ∧
      4 * (Real.log (4 * (Le : ℝ)) + 1) ≤ (me : ℝ) ∧
      912 * Real.exp (32 * (Le : ℝ)) *
        (((2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) * (m0 : ℝ) ^ 2) / ((2 ^ me : ℕ) : ℝ) +
          (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1) *
            ((400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
              (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)))) ≤ 1 ∧
      (cardA0 : ℝ) ≤ (C : ℝ) / 16 ∧
      (1000 * (j : ℝ)) *
        ((400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
            (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)) +
          3 * ((C : ℝ) / ((2 ^ me : ℕ) : ℝ))) ≤ 2 ∧
      (2 * (((Rmul + 1) * C + 3 : ℕ) : ℝ)) / ((2 ^ me : ℕ) : ℝ) ≤ 1 / (32 * (j : ℝ)) := by
  obtain ⟨s0, hs0⟩ := pow_two_ge_mul_sq (1080 * P2)
  let C_err := Nat.ceil (912 * Real.exp (32 * (Le : ℝ))) *
    (2000 + 34 * 409600 * Le) * P2 * (Rmul + 1) * B0 + 1
  let M1 := max (K ^ 6) (max (Pstar + 1) (max (M0 * P1 + 1) (P2 * P3 + 1)))
  let M2 := max (2400 * P2) (max (120000 * (Rmul + 1) * B0 * P2 ^ 2)
    (K * 4 * prodA0 * sigA0 ^ Pstar))
  let M3 := max (12 * (M0 * P1) * (16 * L1'))
    (max (12 * (P2 * P3) * (16 * L2)) (max (24 * (16 * Le)) (4 * (4 * Le + 1))))
  let M4 := max C_err (max (16 * cardA0)
    (max (1000 * j * (409600 * P2 * (Rmul + 1) * B0 + 6 * B0))
      (64 * j * ((Rmul + 1) * B0 + 3))))
  let Mbig := max (max M1 M2) (max M3 M4)
  let s := max (max 5 s0) Mbig
  refine ⟨s, (le_max_left 5 s0).trans (le_max_left _ _), ?_⟩
  dsimp only
  let m0 := 2 ^ s
  let me := m0 + 2 * s + 10
  let C := B0 * me
  have hs5 : 5 ≤ s := (le_max_left 5 s0).trans (le_max_left _ _)
  have hs_s0 : s0 ≤ s := (le_max_right 5 s0).trans (le_max_left _ _)
  have hMbig_le_s : Mbig ≤ s := le_max_right _ _
  have hs_lt_m0 : s < m0 := Nat.lt_two_pow_self
  have hMbig_lt_m0 : Mbig < m0 := hMbig_le_s.trans_lt hs_lt_m0
  have hMbig_le_m0 : Mbig ≤ m0 := hMbig_lt_m0.le
  have hm0_32 : 32 ≤ m0 := by
    have : 2 ^ 5 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs5
    simpa [m0] using this
  have hm0_le_me : m0 ≤ me := by dsimp [me]; omega
  have hme_le_2m0 : me ≤ 2 * m0 := by
    have h2s := two_mul_add_ten_le_pow_two hs5
    dsimp [me, m0]; omega
  have hm0_cube : m0 ^ 3 ≤ 2 ^ m0 := cube_le_two_pow (by omega)
  have hm0_sq : m0 ^ 2 ≤ 2 ^ m0 := sq_le_two_pow (by omega)
  have hme_sq : me ^ 2 ≤ 2 ^ me := sq_le_two_pow (by omega)
  have h2m0_le_2me : 2 ^ m0 ≤ 2 ^ me := Nat.pow_le_pow_right (by decide) hm0_le_me
  have hm0_le_2m0 : m0 ≤ 2 ^ m0 := Nat.lt_two_pow_self.le
  have hM1_le : M1 ≤ m0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hMbig_le_m0
  have hM2_le : M2 ≤ m0 := ((le_max_right _ _).trans (le_max_left _ _)).trans hMbig_le_m0
  have hM3_le : M3 ≤ m0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hMbig_le_m0
  have hM4_le : M4 ≤ m0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hMbig_le_m0
  have hL1'_pos : 1 ≤ L1' := by omega
  have hL2_pos : 1 ≤ L2 := by
    rw [hL2]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hL1'_pos
  have hLe_pos : 1 ≤ Le := by
    rw [hLe]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hPstar) (by omega)) hL2_pos
  have hL1'_le_L2 : L1' ≤ L2 := by
    rw [hL2]
    exact Nat.le_mul_of_pos_left L1' (Nat.mul_pos (by decide) (by omega))
  have hL2_le_Le : L2 ≤ Le := by
    rw [hLe]
    exact Nat.le_mul_of_pos_left L2 (Nat.mul_pos (Nat.mul_pos (by decide) hPstar) (by omega))
  have hm0_le_pow_me : m0 ≤ 2 ^ (me * 2 ^ me) := by
    have h1 : m0 ≤ me * 2 ^ me := hm0_le_me.trans (Nat.le_mul_of_pos_right me (pow_pos (by decide) me))
    exact h1.trans Nat.lt_two_pow_self.le
  have hN_bound : (((Rmul + 1) * C : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2) * (m0 : ℝ) ≤
      ((2 ^ (m0 + 5 * s) : ℕ) : ℝ) := by
    have hc : 120000 * (Rmul + 1) * B0 * P2 ^ 2 ≤ m0 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM2_le
    have hnat : (Rmul + 1) * C * (60000 * P2 ^ 2) * m0 ≤ 2 ^ (m0 + 5 * s) := by
      calc (Rmul + 1) * (B0 * me) * (60000 * P2 ^ 2) * m0
          ≤ (Rmul + 1) * (B0 * (2 * m0)) * (60000 * P2 ^ 2) * m0 := by
            refine Nat.mul_le_mul_right m0 (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hme_le_2m0)))
        _ = (120000 * (Rmul + 1) * B0 * P2 ^ 2) * m0 ^ 2 := by ring
        _ ≤ m0 * m0 ^ 2 := Nat.mul_le_mul_right _ hc
        _ = m0 ^ 3 := by ring
        _ ≤ 2 ^ m0 := hm0_cube
        _ ≤ 2 ^ (m0 + 5 * s) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have heq : ((((Rmul + 1) * C) * (60000 * P2 ^ 2) * m0 : ℕ) : ℝ) =
        (((Rmul + 1) * C : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2) * (m0 : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← heq]
    exact_mod_cast hnat
  have hlog_Le : 4 * (Real.log (4 * (Le : ℝ)) + 1) ≤ (me : ℝ) := by
    have h1 : 4 * (4 * Le + 1) ≤ m0 :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM3_le
    have hlog : Real.log (4 * (Le : ℝ)) ≤ 4 * (Le : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h1R : 4 * (4 * (Le : ℝ) + 1) ≤ (m0 : ℝ) := by exact_mod_cast h1
    have hmeR : (m0 : ℝ) ≤ (me : ℝ) := by exact_mod_cast hm0_le_me
    linarith only [hlog, h1R, hmeR]
  have hlog_mono : ∀ X : ℕ, 1 ≤ X → X ≤ Le → 4 * (Real.log (4 * (X : ℝ)) + 1) ≤ (me : ℝ) := by
    intro X hX hXLe
    have hlg : Real.log (4 * (X : ℝ)) ≤ Real.log (4 * (Le : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have : (X : ℝ) ≤ (Le : ℝ) := by exact_mod_cast hXLe
      linarith
    linarith only [hlg, hlog_Le]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hN_bound, ?_, ?_, ?_, ?_, ?_, ?_,
    hlog_mono L1' hL1'_pos (hL1'_le_L2.trans hL2_le_Le),
    hlog_mono L2 hL2_pos hL2_le_Le, hlog_Le, ?_, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans hM1_le).trans hm0_le_2m0
  · have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hM1_le
    exact (by omega : Pstar < m0).trans_le hm0_le_2m0
  · have h := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM1_le
    exact (by omega : M0 * P1 < m0).trans_le (hm0_le_2m0.trans h2m0_le_2me)
  · have h := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM1_le
    exact (by omega : P2 * P3 < m0).trans_le (hm0_le_2m0.trans h2m0_le_2me)
  · have hnat : 216 * (P2 - 1) * (5 * s) ≤ 2 ^ s := by
      have h1 : 216 * (P2 - 1) * (5 * s) ≤ 1080 * P2 * s ^ 2 := by
        have hP : P2 - 1 ≤ P2 := Nat.sub_le P2 1
        have hs1 : s ≤ s ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) s
        calc 216 * (P2 - 1) * (5 * s) = 1080 * (P2 - 1) * s := by ring
          _ ≤ 1080 * P2 * s ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 1080 hP) hs1
      exact h1.trans (hs0 s hs_s0)
    have hcast : ((216 * (P2 - 1) * (5 * s) : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  · have hnat : 2400 * P2 * m0 ≤ 2 ^ m0 := by
      have hc : 2400 * P2 ≤ m0 := (le_max_left _ _).trans hM2_le
      calc 2400 * P2 * m0 ≤ m0 * m0 := Nat.mul_le_mul_right m0 hc
        _ = m0 ^ 2 := by ring
        _ ≤ 2 ^ m0 := hm0_sq
    have hcast : ((2400 * P2 * 2 ^ s : ℕ) : ℝ) ≤ ((2 ^ (2 ^ s) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  · have hm01 : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (show 1 ≤ m0 by omega)
    have hnn : 0 ≤ (((Rmul + 1) * C : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2) := by positivity
    calc (((Rmul + 1) * C : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2)
        = (((Rmul + 1) * C : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2) * 1 := (mul_one _).symm
      _ ≤ (((Rmul + 1) * C : ℕ) : ℝ) * (60000 * (P2 : ℝ) ^ 2) * (m0 : ℝ) :=
          mul_le_mul_of_nonneg_left hm01 hnn
      _ ≤ ((2 ^ (m0 + 5 * s) : ℕ) : ℝ) := hN_bound
  · have hc : K * 4 * prodA0 * sigA0 ^ Pstar ≤ m0 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hM2_le
    have hle : K * prodA0 ≤ K * 4 * prodA0 * sigA0 ^ Pstar := by
      have h1 : 1 ≤ 4 * sigA0 ^ Pstar := Nat.mul_pos (by decide) (pow_pos hsigA0 _)
      calc K * prodA0 = (K * prodA0) * 1 := (mul_one _).symm
        _ ≤ (K * prodA0) * (4 * sigA0 ^ Pstar) := Nat.mul_le_mul_left _ h1
        _ = K * 4 * prodA0 * sigA0 ^ Pstar := by ring
    exact (hle.trans hc).trans hm0_le_pow_me
  · have hc : K * 4 * prodA0 * sigA0 ^ Pstar ≤ m0 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hM2_le
    have hle : K ≤ K * 4 * prodA0 * sigA0 ^ Pstar := by
      have h1 : 1 ≤ 4 * prodA0 * sigA0 ^ Pstar :=
        Nat.mul_pos (Nat.mul_pos (by decide) hprodA0) (pow_pos hsigA0 _)
      calc K = K * 1 := (mul_one _).symm
        _ ≤ K * (4 * prodA0 * sigA0 ^ Pstar) := Nat.mul_le_mul_left K h1
        _ = K * 4 * prodA0 * sigA0 ^ Pstar := by ring
    exact (hle.trans hc).trans hm0_le_pow_me
  · have hc : K * 4 * prodA0 * sigA0 ^ Pstar ≤ m0 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hM2_le
    have hle : K * 4 * sigA0 ^ Pstar ≤ K * 4 * prodA0 * sigA0 ^ Pstar := by
      calc K * 4 * sigA0 ^ Pstar = (K * 4 * sigA0 ^ Pstar) * 1 := (mul_one _).symm
        _ ≤ (K * 4 * sigA0 ^ Pstar) * prodA0 := Nat.mul_le_mul_left _ hprodA0
        _ = K * 4 * prodA0 * sigA0 ^ Pstar := by ring
    exact (hle.trans hc).trans hm0_le_pow_me
  · have hc : 12 * (M0 * P1) * (16 * L1') ≤ m0 := (le_max_left _ _).trans hM3_le
    have hnat : 12 * (M0 * P1) * (16 * L1' * me) ≤ 2 ^ me := by
      calc 12 * (M0 * P1) * (16 * L1' * me) = (12 * (M0 * P1) * (16 * L1')) * me := by ring
        _ ≤ m0 * me := Nat.mul_le_mul_right me hc
        _ ≤ me * me := Nat.mul_le_mul_right me hm0_le_me
        _ = me ^ 2 := by ring
        _ ≤ 2 ^ me := hme_sq
    have hcast : ((12 * (M0 * P1) * (16 * L1' * me) : ℕ) : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  · have hc : 12 * (P2 * P3) * (16 * L2) ≤ m0 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM3_le
    have hnat : 12 * (P2 * P3) * (16 * L2 * me) ≤ 2 ^ me := by
      calc 12 * (P2 * P3) * (16 * L2 * me) = (12 * (P2 * P3) * (16 * L2)) * me := by ring
        _ ≤ m0 * me := Nat.mul_le_mul_right me hc
        _ ≤ me * me := Nat.mul_le_mul_right me hm0_le_me
        _ = me ^ 2 := by ring
        _ ≤ 2 ^ me := hme_sq
    have hcast : ((12 * (P2 * P3) * (16 * L2 * me) : ℕ) : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  · have hc : 24 * (16 * Le) ≤ m0 :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM3_le
    have hnat : 24 * (16 * Le * me) ≤ 2 ^ me := by
      calc 24 * (16 * Le * me) = (24 * (16 * Le)) * me := by ring
        _ ≤ m0 * me := Nat.mul_le_mul_right me hc
        _ ≤ me * me := Nat.mul_le_mul_right me hm0_le_me
        _ = me ^ 2 := by ring
        _ ≤ 2 ^ me := hme_sq
    have hcast : ((24 * (16 * Le * me) : ℕ) : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  · have hc_err : C_err ≤ m0 := (le_max_left _ _).trans hM4_le
    have hm0pos : (0 : ℝ) < (m0 : ℝ) := by positivity
    have h2mepos : (0 : ℝ) < ((2 ^ me : ℕ) : ℝ) := by positivity
    have hm0cubeR : (m0 : ℝ) ^ 3 ≤ ((2 ^ me : ℕ) : ℝ) := by
      exact_mod_cast (hm0_cube.trans h2m0_le_2me)
    have hterm1 : ((2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) * (m0 : ℝ) ^ 2) /
        ((2 ^ me : ℕ) : ℝ) ≤
        (2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) / (m0 : ℝ) := by
      rw [div_le_div_iff₀ h2mepos hm0pos]
      have hnn : 0 ≤ 2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hm0cubeR hnn
      linarith only [hmul]
    have h16_le : 16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1 ≤
        34 * (Le : ℝ) * (m0 : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
      have hme2 : (me : ℝ) ≤ 2 * (m0 : ℝ) := by exact_mod_cast hme_le_2m0
      have hLe1 : (1 : ℝ) ≤ (Le : ℝ) := by exact_mod_cast hLe_pos
      have hm01 : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (show 1 ≤ m0 by omega)
      have h2me1 : (1 : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow me 2 (by decide)
      have hprod1 : (1 : ℝ) ≤ (Le : ℝ) * (m0 : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
        have h12 : (1 : ℝ) ≤ (Le : ℝ) * (m0 : ℝ) := by nlinarith only [hLe1, hm01]
        nlinarith only [h12, h2me1]
      have h16 : 16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) ≤
          32 * (Le : ℝ) * (m0 : ℝ) * ((2 ^ me : ℕ) : ℝ) := by
        have hnn : 0 ≤ 16 * (Le : ℝ) * ((2 ^ me : ℕ) : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hme2 hnn
        linarith only [this]
      linarith only [h16, hprod1]
    have hterm2 : (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1) *
        ((400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
          (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ))) ≤
        (34 * 409600 * (Le : ℝ) * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) / (m0 : ℝ) := by
      have hnn : 0 ≤ (400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
          (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)) := by positivity
      calc (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1) *
              ((400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
                (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)))
          ≤ (34 * (Le : ℝ) * (m0 : ℝ) * ((2 ^ me : ℕ) : ℝ)) *
              ((400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
                (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right h16_le hnn
        _ = (34 * 409600 * (Le : ℝ) * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) / (m0 : ℝ) := by
            field_simp [hm0pos.ne', h2mepos.ne']; ring
    have hsum : ((2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) * (m0 : ℝ) ^ 2) /
          ((2 ^ me : ℕ) : ℝ) +
        (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1) *
          ((400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
            (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ))) ≤
        ((2000 + 34 * 409600 * (Le : ℝ)) * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) / (m0 : ℝ) := by
      have hre : (2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) / (m0 : ℝ) +
          (34 * 409600 * (Le : ℝ) * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) / (m0 : ℝ) =
          ((2000 + 34 * 409600 * (Le : ℝ)) * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) / (m0 : ℝ) := by
        ring
      linarith only [hterm1, hterm2, hre]
    have hceil : 912 * Real.exp (32 * (Le : ℝ)) ≤
        ((Nat.ceil (912 * Real.exp (32 * (Le : ℝ))) : ℕ) : ℝ) := Nat.le_ceil _
    have hCerrR : ((Nat.ceil (912 * Real.exp (32 * (Le : ℝ))) : ℕ) : ℝ) *
        ((2000 + 34 * 409600 * (Le : ℝ)) * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) ≤ (m0 : ℝ) := by
      have hnat : Nat.ceil (912 * Real.exp (32 * (Le : ℝ))) *
          (2000 + 34 * 409600 * Le) * P2 * (Rmul + 1) * B0 ≤ m0 := by dsimp [C_err] at hc_err; omega
      have hcast : ((Nat.ceil (912 * Real.exp (32 * (Le : ℝ))) *
          (2000 + 34 * 409600 * Le) * P2 * (Rmul + 1) * B0 : ℕ) : ℝ) ≤ (m0 : ℝ) := by
        exact_mod_cast hnat
      have heq : ((Nat.ceil (912 * Real.exp (32 * (Le : ℝ))) *
          (2000 + 34 * 409600 * Le) * P2 * (Rmul + 1) * B0 : ℕ) : ℝ) =
          ((Nat.ceil (912 * Real.exp (32 * (Le : ℝ))) : ℕ) : ℝ) *
          ((2000 + 34 * 409600 * (Le : ℝ)) * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; ring
      linarith only [hcast, heq]
    calc 912 * Real.exp (32 * (Le : ℝ)) *
          (((2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) * (m0 : ℝ) ^ 2) / ((2 ^ me : ℕ) : ℝ) +
            (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1) *
              ((400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
                (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ))))
        ≤ ((Nat.ceil (912 * Real.exp (32 * (Le : ℝ))) : ℕ) : ℝ) *
            (((2000 + 34 * 409600 * (Le : ℝ)) * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
              (m0 : ℝ)) :=
          mul_le_mul hceil hsum (by positivity) (by positivity)
      _ = (((Nat.ceil (912 * Real.exp (32 * (Le : ℝ))) : ℕ) : ℝ) *
            ((2000 + 34 * 409600 * (Le : ℝ)) * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ))) /
            (m0 : ℝ) := by ring
      _ ≤ (m0 : ℝ) / (m0 : ℝ) := div_le_div_of_nonneg_right hCerrR hm0pos.le
      _ = 1 := div_self hm0pos.ne'
  · have hc : 16 * cardA0 ≤ m0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hM4_le
    have hnat : 16 * cardA0 ≤ C := by
      have : m0 ≤ B0 * me := hm0_le_me.trans (Nat.le_mul_of_pos_left me hB0)
      exact hc.trans this
    have hcast : (16 : ℝ) * (cardA0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hnat
    linarith only [hcast]
  · have hc : 1000 * j * (409600 * P2 * (Rmul + 1) * B0 + 6 * B0) ≤ m0 :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM4_le
    have hm0pos : (0 : ℝ) < (m0 : ℝ) := by positivity
    have h2mepos : (0 : ℝ) < ((2 ^ me : ℕ) : ℝ) := by positivity
    have h1 : (400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
        (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)) ≤
        (409600 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) / (m0 : ℝ) := by
      have hden : (m0 : ℝ) ≤ (m0 : ℝ) ^ 2 * ((2 ^ me : ℕ) : ℝ) := by
        have hm01 : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (show 1 ≤ m0 by omega)
        have h2me1 : (1 : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow me 2 (by decide)
        nlinarith only [hm01, h2me1]
      have hnum : 400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) =
          409600 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) := by ring
      rw [hnum]
      exact div_le_div_of_nonneg_left (by positivity) hm0pos hden
    have h2 : 3 * ((C : ℝ) / ((2 ^ me : ℕ) : ℝ)) ≤ (6 * (B0 : ℝ)) / (m0 : ℝ) := by
      have hC_le : (C : ℝ) ≤ 2 * (B0 : ℝ) * (m0 : ℝ) := by
        have hnat : B0 * me ≤ 2 * B0 * m0 := by
          calc B0 * me ≤ B0 * (2 * m0) := Nat.mul_le_mul_left B0 hme_le_2m0
            _ = 2 * B0 * m0 := by ring
        have hcast : ((B0 * me : ℕ) : ℝ) ≤ ((2 * B0 * m0 : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa only [C, Nat.cast_mul, Nat.cast_ofNat] using hcast
      have hm0sqR : (m0 : ℝ) ^ 2 ≤ ((2 ^ me : ℕ) : ℝ) := by
        exact_mod_cast (hm0_sq.trans h2m0_le_2me)
      rw [show 3 * ((C : ℝ) / ((2 ^ me : ℕ) : ℝ)) = (3 * (C : ℝ)) / ((2 ^ me : ℕ) : ℝ) by ring,
        div_le_div_iff₀ h2mepos hm0pos]
      have hBnn : 0 ≤ 6 * (B0 : ℝ) := by positivity
      have ha : 3 * (C : ℝ) * (m0 : ℝ) ≤ 6 * (B0 : ℝ) * (m0 : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num : (0 : ℝ) ≤ 3)) hm0pos.le
        linarith only [this]
      have hb := mul_le_mul_of_nonneg_left hm0sqR hBnn
      linarith only [ha, hb]
    have hcR : (1000 * (j : ℝ)) *
        (409600 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) + 6 * (B0 : ℝ)) ≤ (m0 : ℝ) := by
      have hcast : ((1000 * j * (409600 * P2 * (Rmul + 1) * B0 + 6 * B0) : ℕ) : ℝ) ≤ (m0 : ℝ) := by
        exact_mod_cast hc
      have heq : ((1000 * j * (409600 * P2 * (Rmul + 1) * B0 + 6 * B0) : ℕ) : ℝ) =
          (1000 * (j : ℝ)) *
          (409600 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) + 6 * (B0 : ℝ)) := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      linarith only [hcast, heq]
    calc (1000 * (j : ℝ)) *
          ((400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
              (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)) +
            3 * ((C : ℝ) / ((2 ^ me : ℕ) : ℝ)))
        ≤ (1000 * (j : ℝ)) *
            ((409600 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) / (m0 : ℝ) +
              (6 * (B0 : ℝ)) / (m0 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = ((1000 * (j : ℝ)) *
            (409600 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ) + 6 * (B0 : ℝ))) / (m0 : ℝ) := by
          ring
      _ ≤ (m0 : ℝ) / (m0 : ℝ) := div_le_div_of_nonneg_right hcR hm0pos.le
      _ = 1 := div_self hm0pos.ne'
      _ ≤ 2 := by norm_num
  · have hc : 64 * j * ((Rmul + 1) * B0 + 3) ≤ m0 :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM4_le
    have hnat : 2 * ((Rmul + 1) * C + 3) * (32 * j) ≤ 2 ^ me := by
      have h1 : (Rmul + 1) * C + 3 ≤ ((Rmul + 1) * B0 + 3) * me := by
        have hme1 : 1 ≤ me := by omega
        dsimp [C]
        calc (Rmul + 1) * (B0 * me) + 3 ≤ (Rmul + 1) * (B0 * me) + 3 * me := by omega
          _ = ((Rmul + 1) * B0 + 3) * me := by ring
      calc 2 * ((Rmul + 1) * C + 3) * (32 * j)
          ≤ 2 * (((Rmul + 1) * B0 + 3) * me) * (32 * j) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
        _ = (64 * j * ((Rmul + 1) * B0 + 3)) * me := by ring
        _ ≤ m0 * me := Nat.mul_le_mul_right me hc
        _ ≤ me * me := Nat.mul_le_mul_right me hm0_le_me
        _ = me ^ 2 := by ring
        _ ≤ 2 ^ me := hme_sq
    have h2mepos : (0 : ℝ) < ((2 ^ me : ℕ) : ℝ) := by positivity
    have hjpos : (0 : ℝ) < 32 * (j : ℝ) := by positivity
    rw [div_le_div_iff₀ h2mepos hjpos, one_mul]
    have hcast : ((2 * ((Rmul + 1) * C + 3) * (32 * j) : ℕ) : ℝ) ≤ ((2 ^ me : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast

private structure SeedData (j : ℕ) where
  A0 : Finset ℕ
  A1 : Finset ℕ
  T : Finset ℕ
  Q0 : ℕ
  L0 : ℕ
  M0 : ℕ
  P1 : ℕ
  P2 : ℕ
  P3 : ℕ
  Pstar : ℕ
  me : ℕ
  C : ℕ
  Rmul : ℕ
  B0 : ℕ
  Q1 : ℕ
  Q2 : ℕ
  w1 : ℕ
  w2 : ℕ
  e : ℕ
  u : ℕ
  hj : 0 < j
  hme_pos : 0 < me
  hC_eq : C = B0 * me
  hRmul_eq : Rmul = 2 * j + 4
  hB0_pos : 1 ≤ B0
  hA0 : ∀ p ∈ A0, p.Prime ∧ 2 * j + 2 < p ∧ p < Q0 ∧ Nat.mod p 3 = 2
  hA0_card : 4 * j + 2 ≤ A0.card
  hQ0_gt : 16 * j + 2 < Q0
  hQ0L0 : Q0 < L0
  hL0 : L0.Prime
  hL0_5 : 5 ≤ L0
  hM0_odd : Odd M0
  hM0_2 : 2 ≤ M0
  hP1 : P1.Prime
  hP2 : P2.Prime
  hP3 : P3.Prime
  hPstar : Pstar.Prime
  hL0P1 : L0 < P1
  hM0P1 : M0 < P1
  hP1P2 : P1 < P2
  hP2P3 : P2 < P3
  hP3Ps : P3 < Pstar
  h5P1 : 5 < P1
  hPlo : 2 - 1 / (j : ℝ) < ∏ p ∈ A0, Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor L0 p
  hPhi : (∏ p ∈ A0, Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor L0 p) <
    2 - 1 / (2 * (j : ℝ))
  hmassA0 : ((1000 * j : ℕ) : ℝ) * Conjectures.OddPerfect.SizeBounds.mass (∏ p ∈ A0, geom p L0) ≤ 1
  hP1_sigA0 : (∏ p ∈ A0, geom p L0) < P1
  hA1T_disj : Disjoint A1 T
  hA1_card : A1.card = Rmul * C
  hT_card : T.card = C
  hA1T_prop : ∀ p ∈ A1 ∪ T, p.Prime ∧ 2 ^ me < p ∧ Nat.mod p 3 = 2 ∧
    p ≡ 1 [MOD P1] ∧ p ≡ P2 - 1 [MOD P2] ∧ p ≡ Pstar - 1 [MOD Pstar]
  hsigAT_pf : ∀ q ∈ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors, 2 ^ me < q ∧ P2 ∣ q - 1 ∧
    (∏ p ∈ A1 ∪ T, geom p P2).factorization q < Pstar - 1
  hQ1_pr : Q1.Prime
  hQ1_gt : 2 ^ me < Q1
  hQ1_mod3 : Nat.mod Q1 3 = 2
  hQ1_Ps : Q1 ≡ Pstar - 1 [MOD Pstar]
  hQ1_not : Q1 ∉ A0 ∧ Q1 ∉ A1 ∧ Q1 ∉ T ∧
    Q1 ∉ (∏ p ∈ A0, geom p L0).primeFactors ∧
    Q1 ∉ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors
  hQ1_A0 : ∀ p ∈ A0, ∀ h, 1 ≤ h → h ≤ j → Nat.mod (Q1 ^ h) p ≠ 1
  hQ1_A1 : ∀ p ∈ A1, ∀ h, 1 ≤ h → h < P1 → Nat.mod (Q1 ^ h) p ≠ 1
  hQ1_sigA0 : ∀ q ∈ (∏ p ∈ A0, geom p L0).primeFactors, ¬ q ∣ geom Q1 (M0 * P1)
  hQ1_sigAT : ∀ q ∈ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors, ¬ q ∣ geom Q1 (M0 * P1)
  hQ1_eq : (∏ p ∈ A0, p ^ (L0 - 1)) * (∏ p ∈ A1, p ^ (P2 - 1)) * w1 = geom Q1 (M0 * P1)
  hw1_ne : w1 ≠ 0
  hw1_pf : ∀ q ∈ w1.primeFactors, 2 ^ me < q ∧ q ∉ A0 ∧ q ∉ A1 ∧ q ∉ T ∧
    q ∉ (∏ p ∈ A0, geom p L0).primeFactors ∧
    q ∉ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors ∧ q ≠ Q1 ∧ w1.factorization q < Pstar - 1
  hw1_card : (w1.primeFactors.card : ℝ) ≤ (C : ℝ) / 8
  hQ2_pr : Q2.Prime
  hQ2_gt : 2 ^ me < Q2
  hQ2_mod3 : Nat.mod Q2 3 = 2
  hQ2_Ps : Q2 ≡ Pstar - 1 [MOD Pstar]
  hQ2_not : Q2 ∉ A0 ∧ Q2 ∉ A1 ∧ Q2 ∉ T ∧
    Q2 ∉ (∏ p ∈ A0, geom p L0).primeFactors ∧
    Q2 ∉ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors ∧ Q2 ≠ Q1 ∧ Q2 ∉ w1.primeFactors
  hQ2_Q1_ord : ∀ h, 1 ≤ h → h < P3 → Nat.mod (Q2 ^ h) Q1 ≠ 1
  hQ2_AT_ord : ∀ q ∈ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors,
    ∀ h, 1 ≤ h → h < P2 → Nat.mod (Q2 ^ h) q ≠ 1
  hQ2_eq : Q1 ^ (M0 * P1 - 1) *
    (∏ q ∈ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors,
      q ^ (Pstar - 1 - (∏ p ∈ A1 ∪ T, geom p P2).factorization q)) * w2 = geom Q2 (P2 * P3)
  hw2_ne : w2 ≠ 0
  hw2_pf : ∀ q ∈ w2.primeFactors, 2 ^ me < q ∧ q ∉ A0 ∧ q ∉ A1 ∧ q ∉ T ∧
    q ∉ (∏ p ∈ A0, geom p L0).primeFactors ∧
    q ∉ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors ∧ q ≠ Q1 ∧ q ∉ w1.primeFactors ∧
    q ≠ Q2 ∧ w2.factorization q < Pstar - 1
  hw2_card : (w2.primeFactors.card : ℝ) ≤ (C : ℝ) / 8
  he_pr : e.Prime
  he_gt : 2 ^ me < e
  he4 : Nat.mod e 4 = 1
  he3 : Nat.mod e 3 = 1
  hePs : Nat.mod e Pstar = 2
  he_not : e ∉ A0 ∧ e ∉ A1 ∧ e ∉ T ∧
    e ∉ (∏ p ∈ A0, geom p L0).primeFactors ∧
    e ∉ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors ∧ e ≠ Q1 ∧ e ∉ w1.primeFactors ∧
    e ≠ Q2 ∧ e ∉ w2.primeFactors
  he_eq : (2 * Q2 ^ (P2 * P3 - 1) * (∏ t' ∈ T, t' ^ (P2 - 1)) *
    (∏ q ∈ ((∏ p ∈ A0, geom p L0) * w1 * w2).primeFactors,
      q ^ (Pstar - 1 - ((∏ p ∈ A0, geom p L0) * w1 * w2).factorization q))) * u = e + 1
  hu_ne : u ≠ 0
  hu_pf : ∀ p ∈ u.primeFactors, 2 ^ me < p ∧ p ∉ A0 ∧ p ∉ A1 ∧ p ∉ T ∧
    p ∉ (∏ p ∈ A0, geom p L0).primeFactors ∧
    p ∉ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors ∧ p ≠ Q1 ∧ p ∉ w1.primeFactors ∧
    p ≠ Q2 ∧ p ∉ w2.primeFactors ∧ p ≠ e ∧ u.factorization p < 3
  he_ndiv : ∀ q ∈ A0 ∪ A1 ∪ {Q1} ∪ (∏ p ∈ A1 ∪ T, geom p P2).primeFactors, ¬ q ∣ e + 1
  he_divTQ2 : ∀ q ∈ T ∪ {Q2}, q ∣ e + 1 ∧ Nat.mod (e ^ 2) q = 1
  hu_hit_card : (u.primeFactors.card : ℝ) +
    (((∏ p ∈ A1 ∪ T, geom p P2).primeFactors.filter fun q => hasHit3 u q = true).card : ℝ) ≤
    (C : ℝ) / 2
  hme_Ps : Pstar < 2 ^ me
  hme_M1 : M0 * P1 < 2 ^ me
  hsigA0_card : ((∏ p ∈ A0, geom p L0).primeFactors.card : ℝ) ≤ (C : ℝ) / 16
  hmass_extra : (1000 * (j : ℝ)) *
    (Conjectures.OddPerfect.SizeBounds.mass (∏ p ∈ A1 ∪ T, geom p P2) +
      Conjectures.OddPerfect.SizeBounds.mass w1 +
      Conjectures.OddPerfect.SizeBounds.mass w2 +
      Conjectures.OddPerfect.SizeBounds.mass u) ≤ 2
  hextra_ratio : (2 * (((Rmul + 1) * C + 3 : ℕ) : ℝ)) / ((2 ^ me : ℕ) : ℝ) ≤ 1 / (32 * (j : ℝ))

private def SeedData.sigA0 {j : ℕ} (d : SeedData j) : ℕ := ∏ p ∈ d.A0, geom p d.L0
private def SeedData.sigAT {j : ℕ} (d : SeedData j) : ℕ := ∏ p ∈ d.A1 ∪ d.T, geom p d.P2
private def SeedData.Fprod {j : ℕ} (d : SeedData j) : ℕ := d.sigA0 * d.w1 * d.w2
private def SeedData.nRest {j : ℕ} (d : SeedData j) : ℕ :=
  d.Q1 ^ (d.M0 * d.P1 - 1) * d.Q2 ^ (d.P2 * d.P3 - 1) *
    (∏ p ∈ d.A0, p ^ (d.L0 - 1)) * (∏ p ∈ d.A1 ∪ d.T, p ^ (d.P2 - 1))
private def SeedData.n {j : ℕ} (d : SeedData j) : ℕ := d.e * d.nRest
private def SeedData.sSeed {j : ℕ} (d : SeedData j) : ℕ :=
  (∏ q ∈ d.Fprod.primeFactors, q ^ (d.Pstar - 1)) *
    (∏ q ∈ d.sigAT.primeFactors, q ^ (d.Pstar - 1)) * d.u

private lemma build_seed_data {C_grh : ℝ} (hC : 0 < C_grh) (hG : GrhBound C_grh)
    {j : ℕ} (hj : 0 < j) : Nonempty (SeedData j) := by
  let K : ℕ := max 10000 (Nat.ceil ((10 ^ 10 : ℝ) * (C_grh + 1) ^ 2))
  have hK : 10000 ≤ K := le_max_left _ _
  have hKC : (10 ^ 10 : ℝ) * (C_grh + 1) ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 10000 _))
  obtain ⟨A0, Q0, L0, M0, hA0_set, hA0_card, hQ0_pr, hQ0_gt, hL0_pr, hQ0L0, hM0_odd, hM0_2,
    hQ0_val, hQ0_ord, _, hPlo, hPhi, hmassA0, hA0_mod3⟩ := FirstRepairNetworkGlue.network j hj
  let sigA0 := ∏ p ∈ A0, geom p L0
  have hL0_5 : 5 ≤ L0 := by omega
  have hsigA0_pos : 0 < sigA0 := prod_pos fun p _ => geom_pos hL0_pr.pos
  have hprodA0_pos : 0 < ∏ p ∈ A0, p ^ L0 := prod_pos fun p hp => pow_pos (hA0_set p hp).1.pos _
  obtain ⟨P1, hP1_ge, hP1_pr⟩ := Nat.exists_infinite_primes (max (max (max 5 L0) M0) sigA0 + 1)
  have h5P1 : 5 < P1 := by omega
  have hL0P1 : L0 < P1 := by omega
  have hM0P1 : M0 < P1 := by omega
  have hP1_sigA0 : sigA0 < P1 := by omega
  obtain ⟨P2, hP2_ge, hP2_pr⟩ := Nat.exists_infinite_primes (P1 + 1)
  have hP1P2 : P1 < P2 := by omega
  obtain ⟨P3, hP3_ge, hP3_pr⟩ := Nat.exists_infinite_primes (P2 + 1)
  have hP2P3 : P2 < P3 := by omega
  let Ps_lo := max (max (max P3 (4 * (P2 + 1) + 1)) (4 * (M0 * P1 + 1) + 1))
    (4 * (P2 * P3 + 1) + 1) + 1
  obtain ⟨Pstar, hPs_ge, hPstar_pr⟩ := Nat.exists_infinite_primes Ps_lo
  have hP3Ps : P3 < Pstar := by omega
  have hE_P2 : 4 * (P2 + 1) ≤ Pstar - 1 := by omega
  have hE_M1 : 4 * (M0 * P1 + 1) ≤ Pstar - 1 := by omega
  have hE_M2 : 4 * (P2 * P3 + 1) ≤ Pstar - 1 := by omega
  let Rmul := 2 * j + 4
  let B0 := 1200 * (M0 * P1 + P2 * P3 + 2)
  have hB0_pos : 1 ≤ B0 := by dsimp [B0]; omega
  let L1 := max 3 (P2 * (Rmul + 1) * B0)
  have hL1_ge : 3 ≤ L1 := le_max_left _ _
  have hL1_P2 : P2 * (Rmul + 1) * B0 ≤ L1 := le_max_right _ _
  let L1' := 5 * L1
  let L2 := 40 * (M0 * P1 + Pstar + 1) * L1'
  let Le := 100 * Pstar * (P2 * P3 + M0 * P1 + 1) * L2
  obtain ⟨s, hs5, hs_K, hs_P, hme_M1, hme_M2, hs_win, hs_cube, hs_Z, hs_N,
    hKA0_le, hK_le, hKsig_le, hcube1, hcube2, hcubeE, hlog1, hlog2, hlogE,
    hErr_model, hsigA0_card, hmass_model, hextra_ratio⟩ :=
    exists_large_s (j := j) (K := K) (P1 := P1) (P2 := P2) (P3 := P3) (Pstar := Pstar)
      (M0 := M0) (Rmul := Rmul) (B0 := B0) (L1 := L1) (L1' := L1') (L2 := L2) (Le := Le)
      (sigA0 := sigA0) (prodA0 := ∏ p ∈ A0, p ^ L0) (cardA0 := sigA0.primeFactors.card)
      hj hP2_pr.pos hPstar_pr.pos hB0_pos (by omega) rfl rfl rfl hprodA0_pos hsigA0_pos
  let m0 := 2 ^ s
  let me := m0 + 2 * s + 10
  let t := 5 * s
  let C := B0 * me
  have hme_pos : 0 < me := Nat.add_pos_right _ (by decide)
  have hme_le_m0t : me ≤ m0 + t := by dsimp [me, t]; omega
  have h2me_le_2m0t : 2 ^ me ≤ 2 ^ (m0 + t) := Nat.pow_le_pow_right (by decide) hme_le_m0t
  have hm0_le_me : m0 ≤ me := by dsimp [me]; omega
  have hme_K : K ^ 6 ≤ 2 ^ me := hs_K.trans (Nat.pow_le_pow_right (by decide) hm0_le_me)
  have hme_Ps : Pstar < 2 ^ me := hs_P.trans_le (Nat.pow_le_pow_right (by decide) hm0_le_me)
  obtain ⟨A1, T, hA1T_disj, hA1_card, hT_card, hA1T_prop_raw, _,
    hsigAT_pf_raw, hsigAT_le_raw, hA1T_pow_raw, hsigAT_mass, hsigAT_card⟩ :=
    step2_build_A1_T hC hG hK hKC hP1_pr hP2_pr hPstar_pr h5P1 hP1P2 (hP2P3.trans hP3Ps)
      hE_P2 hB0_pos hs5 hs_K hs_P hs_win hs_cube hs_Z hs_N
  let sigAT := ∏ p ∈ A1 ∪ T, geom p P2
  have hsigAT_pos : 0 < sigAT := prod_pos fun _ _ => geom_pos hP2_pr.pos
  have hA1T_prop : ∀ p ∈ A1 ∪ T, p.Prime ∧ 2 ^ me < p ∧ Nat.mod p 3 = 2 ∧
      p ≡ 1 [MOD P1] ∧ p ≡ P2 - 1 [MOD P2] ∧ p ≡ Pstar - 1 [MOD Pstar] := fun p hp => by
    obtain ⟨h1, h2, _, h3, h4, h5, h6⟩ := hA1T_prop_raw p hp
    exact ⟨h1, h2me_le_2m0t.trans_lt h2, h3, h4, h5, h6⟩
  have hsigAT_pf : ∀ q ∈ sigAT.primeFactors, 2 ^ me < q ∧ P2 ∣ q - 1 ∧
      sigAT.factorization q < Pstar - 1 := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hsigAT_pf_raw q hq
    exact ⟨h2me_le_2m0t.trans_lt h1, h2, h3⟩
  have hsigAT_le_L1 : sigAT ≤ 2 ^ (L1 * me * 2 ^ me) := by
    refine hsigAT_le_raw.trans (Nat.pow_le_pow_right (by decide) ?_)
    have h1 : P2 * (Rmul + 1) * B0 ≤ L1 * me :=
      hL1_P2.trans (Nat.le_mul_of_pos_right L1 hme_pos)
    exact Nat.mul_le_mul_right _ h1
  have hA1T_pow_L1 : (∏ p ∈ A1 ∪ T, p ^ P2) ≤ 2 ^ (L1 * me * 2 ^ me) := by
    refine hA1T_pow_raw.trans (Nat.pow_le_pow_right (by decide) ?_)
    have h1 : P2 * (Rmul + 1) * B0 ≤ L1 * me :=
      hL1_P2.trans (Nat.le_mul_of_pos_right L1 hme_pos)
    exact Nat.mul_le_mul_right _ h1
  have hC1 : 4 * ((M0 * P1 + 1 : ℕ) : ℝ) + 144 * ((M0 * P1 - 1 : ℕ) : ℝ) * (me : ℝ) ≤ (C : ℝ) / 8 := by
    have hnat : 8 * (4 * (M0 * P1 + 1) + 144 * (M0 * P1 - 1) * me) ≤ B0 * me := by
      have h1 : 4 * (M0 * P1 + 1) ≤ 4 * (M0 * P1 + 1) * me := Nat.le_mul_of_pos_right _ hme_pos
      have h2 : M0 * P1 - 1 ≤ M0 * P1 + 1 := by omega
      have h3 : 144 * (M0 * P1 - 1) * me ≤ 144 * (M0 * P1 + 1) * me :=
        Nat.mul_le_mul_right me (Nat.mul_le_mul_left 144 h2)
      have h4 : 8 * (4 * (M0 * P1 + 1) + 144 * (M0 * P1 - 1) * me) ≤
          1184 * (M0 * P1 + 1) * me := by
        calc 8 * (4 * (M0 * P1 + 1) + 144 * (M0 * P1 - 1) * me)
            ≤ 8 * (4 * (M0 * P1 + 1) * me + 144 * (M0 * P1 + 1) * me) :=
              Nat.mul_le_mul_left 8 (Nat.add_le_add h1 h3)
          _ = 1184 * (M0 * P1 + 1) * me := by ring
      have h5 : 1184 * (M0 * P1 + 1) ≤ B0 := by dsimp [B0]; omega
      exact h4.trans (Nat.mul_le_mul_right me h5)
    have hcast : ((8 * (4 * (M0 * P1 + 1) + 144 * (M0 * P1 - 1) * me) : ℕ) : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast hnat
    have heq : ((8 * (4 * (M0 * P1 + 1) + 144 * (M0 * P1 - 1) * me) : ℕ) : ℝ) =
        8 * (4 * ((M0 * P1 + 1 : ℕ) : ℝ) + 144 * ((M0 * P1 - 1 : ℕ) : ℝ) * (me : ℝ)) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith only [hcast, heq]
  have hT_ne : T.Nonempty := card_pos.mp (by rw [hT_card]; exact Nat.mul_pos hB0_pos hme_pos)
  obtain ⟨Q1, w1, hQ1_pr, hQ1_gt, hQ1_le, hQ1_nA0, hQ1_nA1, hQ1_nT, hQ1_nA0s, hQ1_nAT,
    hQ1_mod3, hQ1_P3, hQ1_Ps, hQ1_A0_full, hQ1_A1_full, _, hQ1_sigA0_full, hQ1_sigAT,
    hQ1_eq, hw1_ne, hw1_pf, hw1_card, hw1_le⟩ :=
    step3_build_Q1 hC hG hK hKC hj (by omega) hA0_set hQ0_pr hL0_pr hQ0L0 hM0_odd hM0_2
      hQ0_val hQ0_ord hP1_pr hP2_pr hP3_pr hPstar_pr hL0P1 hM0P1 hP1P2 hP2P3 hP3Ps h5P1 hE_M1
      hA1T_disj (fun p hp => by
        obtain ⟨a, b, _, c, d, _⟩ := hA1T_prop p hp
        exact ⟨a, b, c, d⟩)
      hsigAT_pos (fun q hq => ⟨(hsigAT_pf q hq).1, (hsigAT_pf q hq).2.1⟩)
      hP1_sigA0 hL1_ge hme_K hme_M1 hme_Ps hsigAT_le_L1 hA1T_pow_L1 hKA0_le hcube1 hlog1 hC1 hT_ne
  have hsigAT_le_L1' : sigAT ≤ 2 ^ (L1' * me * 2 ^ me) :=
    hsigAT_le_L1.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [L1']; omega))))
  have hA1T_le_L1' : (∏ p ∈ A1 ∪ T, p) ≤ 2 ^ (L1' * me * 2 ^ me) := by
    have h1 : (∏ p ∈ A1 ∪ T, p) ≤ ∏ p ∈ A1 ∪ T, p ^ P2 :=
      prod_le_prod fun p _ => Nat.le_self_pow hP2_pr.ne_zero p
    exact (h1.trans hA1T_pow_L1).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [L1']; omega))))
  have hC2 : 4 * ((P2 * P3 + 1 : ℕ) : ℝ) + 144 * ((P2 * P3 - 1 : ℕ) : ℝ) * (me : ℝ) ≤ (C : ℝ) / 8 := by
    have hnat : 8 * (4 * (P2 * P3 + 1) + 144 * (P2 * P3 - 1) * me) ≤ B0 * me := by
      have h1 : 4 * (P2 * P3 + 1) ≤ 4 * (P2 * P3 + 1) * me := Nat.le_mul_of_pos_right _ hme_pos
      have h2 : P2 * P3 - 1 ≤ P2 * P3 + 1 := by omega
      have h3 : 144 * (P2 * P3 - 1) * me ≤ 144 * (P2 * P3 + 1) * me :=
        Nat.mul_le_mul_right me (Nat.mul_le_mul_left 144 h2)
      have h4 : 8 * (4 * (P2 * P3 + 1) + 144 * (P2 * P3 - 1) * me) ≤
          1184 * (P2 * P3 + 1) * me := by
        calc 8 * (4 * (P2 * P3 + 1) + 144 * (P2 * P3 - 1) * me)
            ≤ 8 * (4 * (P2 * P3 + 1) * me + 144 * (P2 * P3 + 1) * me) :=
              Nat.mul_le_mul_left 8 (Nat.add_le_add h1 h3)
          _ = 1184 * (P2 * P3 + 1) * me := by ring
      have h5 : 1184 * (P2 * P3 + 1) ≤ B0 := by dsimp [B0]; omega
      exact h4.trans (Nat.mul_le_mul_right me h5)
    have hcast : ((8 * (4 * (P2 * P3 + 1) + 144 * (P2 * P3 - 1) * me) : ℕ) : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast hnat
    have heq : ((8 * (4 * (P2 * P3 + 1) + 144 * (P2 * P3 - 1) * me) : ℕ) : ℝ) =
        8 * (4 * ((P2 * P3 + 1 : ℕ) : ℝ) + 144 * ((P2 * P3 - 1 : ℕ) : ℝ) * (me : ℝ)) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith only [hcast, heq]
  have hL1'_pos : 1 ≤ L1' := Nat.mul_pos (by decide) (by omega)
  obtain ⟨Q2, w2, hQ2_pr, hQ2_gt, hQ2_le, hQ2_nA0, hQ2_nA1, hQ2_nT, hQ2_nA0s, hQ2_nAT,
    hQ2_neQ1, hQ2_nw1, hQ2_mod3, hQ2_Ps, hQ2_Q1_full, hQ2_AT_full, _, hQ2_eq, hw2_ne, hw2_pf,
    hw2_card, hw2_le⟩ :=
    step4_build_Q2 hC hG hK hKC hA0_set hQ0L0 hL0P1 hP1_pr hP2_pr hP3_pr hPstar_pr
      h5P1 hP1P2 hP2P3 hP3Ps hM0_2 hE_M2
      (fun p hp => by
        obtain ⟨a, b, _, _, d, _⟩ := hA1T_prop p hp
        exact ⟨a, b, d⟩)
      hsigAT_pos hsigAT_pf hP1_sigA0 hQ1_pr hQ1_gt hQ1_le hQ1_P3 hQ1_nA1 hQ1_nT hQ1_nAT
      (Nat.pos_of_ne_zero hw1_ne) hw1_le
      (fun q hq => by
        obtain ⟨a, _, b, c, _, d, e', _⟩ := hw1_pf q hq
        exact ⟨a, b, c, d, e'⟩)
      hL1'_pos hme_K hme_M2 hme_Ps hK_le hsigAT_le_L1' hA1T_le_L1' hcube2 hlog2 hC2
  have hL1'_le_L2 : L1' ≤ L2 := by
    dsimp [L2]; exact Nat.le_mul_of_pos_left L1' (Nat.mul_pos (by decide) (by omega))
  have hL1_le_L2 : L1 ≤ L2 := (by dsimp [L1']; omega : L1 ≤ L1').trans hL1'_le_L2
  have hQ1_le_L2 : Q1 ≤ 2 ^ (16 * L2 * me * 2 ^ me) :=
    hQ1_le.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hL1'_le_L2))))
  have hw1_le_L2 : w1 ≤ 2 ^ (17 * (M0 * P1) * L2 * me * 2 ^ me) :=
    hw1_le.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL1'_le_L2))))
  have hsigAT_le_L2 : sigAT ≤ 2 ^ (L2 * me * 2 ^ me) :=
    hsigAT_le_L1.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL1_le_L2)))
  have hA1T_pow_L2 : (∏ p ∈ A1 ∪ T, p ^ P2) ≤ 2 ^ (L2 * me * 2 ^ me) :=
    hA1T_pow_L1.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL1_le_L2)))
  have hErrE : 912 * Real.exp (32 * (Le : ℝ)) *
      ((sigAT.primeFactors.card : ℝ) / ((2 ^ me : ℕ) : ℝ) +
        (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1) *
          ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ 1 := by
    have h1 : (sigAT.primeFactors.card : ℝ) / ((2 ^ me : ℕ) : ℝ) ≤
        ((2000 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) * (m0 : ℝ) ^ 2) / ((2 ^ me : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hsigAT_card (by positivity)
    have h2 : (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1) *
        ∑ q ∈ sigAT.primeFactors, (1 : ℝ) / (q : ℝ) ≤
        (16 * (Le : ℝ) * (me : ℝ) * ((2 ^ me : ℕ) : ℝ) + 1) *
          ((400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
            (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hsigAT_mass (by positivity)
    have hsum := add_le_add h1 h2
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hErr_model
  have hCE : 13 + 144 * (me : ℝ) ≤ (C : ℝ) / 2 := by
    have hnat : 2 * (13 + 144 * me) ≤ B0 * me := by
      have h1 : 13 ≤ 13 * me := Nat.le_mul_of_pos_right 13 hme_pos
      have h2 : 2 * (13 + 144 * me) ≤ 314 * me := by
        calc 2 * (13 + 144 * me) ≤ 2 * (13 * me + 144 * me) :=
              Nat.mul_le_mul_left 2 (Nat.add_le_add_right h1 _)
          _ = 314 * me := by ring
      have h3 : 314 ≤ B0 := by dsimp [B0]; omega
      exact h2.trans (Nat.mul_le_mul_right me h3)
    have hcast : ((2 * (13 + 144 * me) : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast hnat
    have heq : ((2 * (13 + 144 * me) : ℕ) : ℝ) = 2 * (13 + 144 * (me : ℝ)) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith only [hcast, heq]
  have hL2_pos : 1 ≤ L2 := hL1'_pos.trans hL1'_le_L2
  obtain ⟨e, u, he_pr, he_gt, he4, he3, hePs, he_nA0, he_nA1, he_nT, he_nA0s, he_nAT,
    he_neQ1, he_nw1, he_neQ2, he_nw2, he_eq, hu_ne, hu_pf, he_ndiv, he_divTQ2, hu_hit_card⟩ :=
    step5_build_e hC hG hK hKC hA0_set hL0_pr hL0_5 hQ0L0 hL0P1 hP2_pr hP3_pr hPstar_pr
      h5P1 hP1P2 hP2P3 hP3Ps hA1T_disj
      (fun p hp => by
        obtain ⟨a, b, _, _, d, _⟩ := hA1T_prop p hp
        exact ⟨a, b, d⟩)
      hsigAT_pos (fun q hq => ⟨(hsigAT_pf q hq).1, (hsigAT_pf q hq).2.1⟩)
      hP1_sigA0 hQ1_pr hQ1_gt hQ1_le_L2 hQ1_nA1 hQ1_nT hQ1_nAT
      (Nat.pos_of_ne_zero hw1_ne) hw1_le_L2
      (fun q hq => by
        obtain ⟨a, _, b, c, _, d, e', f⟩ := hw1_pf q hq
        exact ⟨a, b, c, d, e', f⟩)
      hQ2_pr hQ2_gt hQ2_le hQ2_nA1 hQ2_nT hQ2_nAT hQ2_neQ1 hQ2_nw1
      (Nat.pos_of_ne_zero hw2_ne) hw2_le
      (fun q hq => by
        obtain ⟨a, _, b, c, _, d, e', f, g, h⟩ := hw2_pf q hq
        exact ⟨a, b, c, d, e', f, g, h⟩)
      hL2_pos hme_K hme_Ps hKsig_le hsigAT_le_L2 hA1T_pow_L2
      hcubeE hlogE hErrE hCE
  have hmass_of_gt : ∀ v : ℕ, (∀ q ∈ v.primeFactors, 2 ^ me < q) → (v.primeFactors.card : ℝ) ≤ (C : ℝ) →
      Conjectures.OddPerfect.SizeBounds.mass v ≤ (C : ℝ) / ((2 ^ me : ℕ) : ℝ) := by
    intro v hgt hcard
    unfold Conjectures.OddPerfect.SizeBounds.mass
    have h1 : (∑ q ∈ v.primeFactors, (1 : ℝ) / (q : ℝ)) ≤
        ∑ _q ∈ v.primeFactors, (1 : ℝ) / ((2 ^ me : ℕ) : ℝ) :=
      sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hgt q hq).le)
    rw [sum_const, nsmul_eq_mul, mul_one_div] at h1
    exact h1.trans (div_le_div_of_nonneg_right hcard (by positivity))
  have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hw1_mass : Conjectures.OddPerfect.SizeBounds.mass w1 ≤ (C : ℝ) / ((2 ^ me : ℕ) : ℝ) :=
    hmass_of_gt w1 (fun q hq => (hw1_pf q hq).1) (hw1_card.trans (by linarith only [hCnn]))
  have hw2_mass : Conjectures.OddPerfect.SizeBounds.mass w2 ≤ (C : ℝ) / ((2 ^ me : ℕ) : ℝ) :=
    hmass_of_gt w2 (fun q hq => (hw2_pf q hq).1) (hw2_card.trans (by linarith only [hCnn]))
  have hu_mass : Conjectures.OddPerfect.SizeBounds.mass u ≤ (C : ℝ) / ((2 ^ me : ℕ) : ℝ) := by
    have hucard : (u.primeFactors.card : ℝ) ≤ (C : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((sigAT.primeFactors.filter fun q => hasHit3 u q = true).card : ℝ) :=
        Nat.cast_nonneg _
      linarith only [hu_hit_card, hnn, hCnn]
    exact hmass_of_gt u (fun q hq => (hu_pf q hq).1) hucard
  have hmass_extra : (1000 * (j : ℝ)) *
      (Conjectures.OddPerfect.SizeBounds.mass sigAT +
        Conjectures.OddPerfect.SizeBounds.mass w1 +
        Conjectures.OddPerfect.SizeBounds.mass w2 +
        Conjectures.OddPerfect.SizeBounds.mass u) ≤ 2 := by
    have hsum : Conjectures.OddPerfect.SizeBounds.mass sigAT +
        Conjectures.OddPerfect.SizeBounds.mass w1 +
        Conjectures.OddPerfect.SizeBounds.mass w2 +
        Conjectures.OddPerfect.SizeBounds.mass u ≤
        (400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
          (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)) +
        3 * ((C : ℝ) / ((2 ^ me : ℕ) : ℝ)) := by
      have hAT : Conjectures.OddPerfect.SizeBounds.mass sigAT ≤
          (400 * 1024 * (P2 : ℝ) * ((Rmul + 1 : ℕ) : ℝ) * (B0 : ℝ)) /
            (((m0 : ℝ) ^ 2) * ((2 ^ me : ℕ) : ℝ)) := hsigAT_mass
      linarith only [hAT, hw1_mass, hw2_mass, hu_mass]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hmass_model
  refine ⟨⟨A0, A1, T, Q0, L0, M0, P1, P2, P3, Pstar, me, C, Rmul, B0, Q1, Q2, w1, w2, e, u,
    hj, hme_pos, rfl, rfl, hB0_pos,
    fun p hp => ⟨(hA0_set p hp).1, (hA0_set p hp).2.1, (hA0_set p hp).2.2, hA0_mod3 p hp⟩,
    hA0_card, hQ0_gt, hQ0L0, hL0_pr, hL0_5, hM0_odd, hM0_2,
    hP1_pr, hP2_pr, hP3_pr, hPstar_pr, hL0P1, hM0P1, hP1P2, hP2P3, hP3Ps, h5P1,
    hPlo, hPhi, hmassA0, hP1_sigA0, hA1T_disj, hA1_card, hT_card, hA1T_prop, hsigAT_pf,
    hQ1_pr, hQ1_gt, hQ1_mod3, hQ1_Ps, ⟨hQ1_nA0, hQ1_nA1, hQ1_nT, hQ1_nA0s, hQ1_nAT⟩,
    fun p hp => (hQ1_A0_full p hp).2, fun p hp => (hQ1_A1_full p hp).2,
    fun q hq => (hQ1_sigA0_full q hq).2, hQ1_sigAT, hQ1_eq, hw1_ne, hw1_pf, hw1_card,
    hQ2_pr, hQ2_gt, hQ2_mod3, hQ2_Ps, ⟨hQ2_nA0, hQ2_nA1, hQ2_nT, hQ2_nA0s, hQ2_nAT, hQ2_neQ1, hQ2_nw1⟩,
    hQ2_Q1_full.2, fun q hq => (hQ2_AT_full q hq).2, hQ2_eq, hw2_ne, hw2_pf, hw2_card,
    he_pr, he_gt, he4, he3, hePs,
    ⟨he_nA0, he_nA1, he_nT, he_nA0s, he_nAT, he_neQ1, he_nw1, he_neQ2, he_nw2⟩,
    he_eq, hu_ne, hu_pf, he_ndiv, he_divTQ2, hu_hit_card,
    hme_Ps, hme_M1, hsigA0_card, hmass_extra, hextra_ratio⟩⟩

private lemma seed_basic_props {j : ℕ} (d : SeedData j) :
    d.n ≠ 0 ∧ d.sSeed ≠ 0 ∧ Odd d.n ∧ j < d.n ∧ j < d.e ∧ d.e ∣ d.n ∧
    (∃ s0 : ℕ, d.e.Coprime s0 ∧ d.n = d.e ^ (4 * 0 + 1) * s0 ^ 2) ∧
    d.n.primeFactors = insert d.e (insert d.Q1 (insert d.Q2 (d.A0 ∪ (d.A1 ∪ d.T)))) ∧
    d.n.primeFactors.card = d.A0.card + d.A1.card + d.T.card + 3 ∧
    (d.n.factorization d.e = 1 ∧ d.n.factorization d.Q1 = d.M0 * d.P1 - 1 ∧
      d.n.factorization d.Q2 = d.P2 * d.P3 - 1 ∧
      (∀ p ∈ d.A0, d.n.factorization p = d.L0 - 1) ∧
      (∀ p ∈ d.A1 ∪ d.T, d.n.factorization p = d.P2 - 1)) ∧
    d.sSeed.Coprime d.n ∧
    (∀ q ∈ d.sSeed.primeFactors, j < q) ∧
    d.sSeed.primeFactors =
      d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors ∪ d.sigAT.primeFactors ∪ d.u.primeFactors ∧
    (∀ q ∈ d.Fprod.primeFactors ∪ d.sigAT.primeFactors, d.sSeed.factorization q = d.Pstar - 1) ∧
    (∀ p ∈ d.u.primeFactors, d.sSeed.factorization p = d.u.factorization p) ∧
    sigmaFn d.n = 2 * (d.n / d.e) * d.sSeed := by
  have hM1_odd : Odd (d.M0 * d.P1) := d.hM0_odd.mul (d.hP1.odd_of_ne_two (by have := d.h5P1; omega))
  have hM2_odd : Odd (d.P2 * d.P3) :=
    (d.hP2.odd_of_ne_two (by have := d.h5P1; have := d.hP1P2; omega)).mul
      (d.hP3.odd_of_ne_two (by have := d.h5P1; have := d.hP1P2; have := d.hP2P3; omega))
  have hL0_odd : Odd d.L0 := d.hL0.odd_of_ne_two (by have := d.hL0_5; omega)
  have hP2_odd : Odd d.P2 := d.hP2.odd_of_ne_two (by have := d.h5P1; have := d.hP1P2; omega)
  have hPs_odd : Odd d.Pstar :=
    d.hPstar.odd_of_ne_two (by have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega)
  have hM1_pos : 1 ≤ d.M0 * d.P1 - 1 := by
    have h1 := d.hM0_2; have h2 := d.hP1.two_le
    have : 4 ≤ d.M0 * d.P1 := by nlinarith only [h1, h2]
    omega
  have hM2_pos : 1 ≤ d.P2 * d.P3 - 1 := by
    have h1 := d.hP2.two_le; have h2 := d.hP3.two_le
    have : 4 ≤ d.P2 * d.P3 := by nlinarith only [h1, h2]
    omega
  have hL0_sub1 : 1 ≤ d.L0 - 1 := by have := d.hL0_5; omega
  have hP2_sub1 : 1 ≤ d.P2 - 1 := by have := d.h5P1; have := d.hP1P2; omega
  have hPs_sub1 : 1 ≤ d.Pstar - 1 := by
    have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega
  have hsigA0_pos : 0 < d.sigA0 := prod_pos fun _ _ => geom_pos d.hL0.pos
  have hsigAT_pos : 0 < d.sigAT := prod_pos fun _ _ => geom_pos d.hP2.pos
  have hw1_pos : 0 < d.w1 := Nat.pos_of_ne_zero d.hw1_ne
  have hw2_pos : 0 < d.w2 := Nat.pos_of_ne_zero d.hw2_ne
  have hu_pos : 0 < d.u := Nat.pos_of_ne_zero d.hu_ne
  have hFprod_pos : 0 < d.Fprod := Nat.mul_pos (Nat.mul_pos hsigA0_pos hw1_pos) hw2_pos
  have hsigA0_lt : ∀ q ∈ d.sigA0.primeFactors, q < d.P1 := fun q hq =>
    (Nat.le_of_dvd hsigA0_pos (Nat.dvd_of_mem_primeFactors hq)).trans_lt d.hP1_sigA0
  have hsigA0_geL0 : ∀ q ∈ d.sigA0.primeFactors, d.L0 ≤ q := fun q hq => by
    have hqpr := Nat.prime_of_mem_primeFactors hq
    obtain ⟨p, hp0, hqp⟩ := (hqpr.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hq)
    rcases geom_prime_dvd_cases d.hL0 hqpr (d.hA0 p hp0).1.pos hqp with rfl | hdvd
    · exact le_rfl
    · have hq2 := hqpr.two_le
      have := Nat.le_of_dvd (by omega) hdvd.2.1; omega
  have hFprod_pf : d.Fprod.primeFactors = d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors := by
    dsimp [SeedData.Fprod]
    rw [Nat.primeFactors_mul (Nat.mul_pos hsigA0_pos hw1_pos).ne' hw2_pos.ne',
      Nat.primeFactors_mul hsigA0_pos.ne' hw1_pos.ne']
  have hA0_disj_A1T : Disjoint d.A0 (d.A1 ∪ d.T) := disjoint_left.mpr fun p hp0 hp1 => by
    have h1 := (d.hA0 p hp0).2.2.1
    have h2 := (d.hA1T_prop p hp1).2.1
    have := d.hQ0L0; have := d.hL0P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps
    omega
  let Sn := insert d.e (insert d.Q1 (insert d.Q2 (d.A0 ∪ (d.A1 ∪ d.T))))
  let expN (p : ℕ) : ℕ :=
    if p = d.e then 1
    else if p = d.Q1 then d.M0 * d.P1 - 1
    else if p = d.Q2 then d.P2 * d.P3 - 1
    else if p ∈ d.A0 then d.L0 - 1
    else d.P2 - 1
  have hSn_pr : ∀ p ∈ Sn, p.Prime := fun p hp => by
    simp only [Sn, mem_insert, mem_union] at hp
    rcases hp with rfl | rfl | rfl | hp | hp
    · exact d.he_pr
    · exact d.hQ1_pr
    · exact d.hQ2_pr
    · exact (d.hA0 p hp).1
    · exact (d.hA1T_prop p (by simp [hp])).1
  have he_nrest : d.e ∉ insert d.Q1 (insert d.Q2 (d.A0 ∪ (d.A1 ∪ d.T))) := by
    simp only [mem_insert, mem_union]
    rintro (h | h | h | h | h)
    · exact d.he_not.2.2.2.2.2.1 h
    · exact d.he_not.2.2.2.2.2.2.2.1 h
    · exact d.he_not.1 h
    · exact d.he_not.2.1 h
    · exact d.he_not.2.2.1 h
  have hQ1_nrest : d.Q1 ∉ insert d.Q2 (d.A0 ∪ (d.A1 ∪ d.T)) := by
    simp only [mem_insert, mem_union]
    rintro (h | h | h | h)
    · exact d.hQ2_not.2.2.2.2.2.1 h.symm
    · exact d.hQ1_not.1 h
    · exact d.hQ1_not.2.1 h
    · exact d.hQ1_not.2.2.1 h
  have hQ2_nrest : d.Q2 ∉ d.A0 ∪ (d.A1 ∪ d.T) := by
    simp only [mem_union]
    rintro (h | h | h)
    · exact d.hQ2_not.1 h
    · exact d.hQ2_not.2.1 h
    · exact d.hQ2_not.2.2.1 h
  have hn_eq_prod : d.n = ∏ p ∈ Sn, p ^ expN p := by
    dsimp [Sn]
    rw [prod_insert he_nrest, prod_insert hQ1_nrest, prod_insert hQ2_nrest, prod_union hA0_disj_A1T]
    have h1 : d.e ^ expN d.e = d.e := by simp only [expN, ↓reduceIte, pow_one]
    have h2 : d.Q1 ^ expN d.Q1 = d.Q1 ^ (d.M0 * d.P1 - 1) := by
      have hne : d.Q1 ≠ d.e := d.he_not.2.2.2.2.2.1.symm
      simp only [expN, hne, ↓reduceIte]
    have h3 : d.Q2 ^ expN d.Q2 = d.Q2 ^ (d.P2 * d.P3 - 1) := by
      have hne1 : d.Q2 ≠ d.e := d.he_not.2.2.2.2.2.2.2.1.symm
      have hne2 : d.Q2 ≠ d.Q1 := d.hQ2_not.2.2.2.2.2.1
      simp only [expN, hne1, hne2, ↓reduceIte]
    have h4 : (∏ p ∈ d.A0, p ^ expN p) = ∏ p ∈ d.A0, p ^ (d.L0 - 1) :=
      prod_congr rfl fun p hp => by
        have h1' : p ≠ d.e := fun h => d.he_not.1 (h ▸ hp)
        have h2' : p ≠ d.Q1 := fun h => d.hQ1_not.1 (h ▸ hp)
        have h3' : p ≠ d.Q2 := fun h => d.hQ2_not.1 (h ▸ hp)
        simp only [expN, h1', h2', h3', hp, ↓reduceIte]
    have h5 : (∏ p ∈ d.A1 ∪ d.T, p ^ expN p) = ∏ p ∈ d.A1 ∪ d.T, p ^ (d.P2 - 1) :=
      prod_congr rfl fun p hp => by
        have h1' : p ≠ d.e := fun h => by
          rw [h] at hp; rcases mem_union.mp hp with h' | h'
          · exact d.he_not.2.1 h'
          · exact d.he_not.2.2.1 h'
        have h2' : p ≠ d.Q1 := fun h => by
          rw [h] at hp; rcases mem_union.mp hp with h' | h'
          · exact d.hQ1_not.2.1 h'
          · exact d.hQ1_not.2.2.1 h'
        have h3' : p ≠ d.Q2 := fun h => by
          rw [h] at hp; rcases mem_union.mp hp with h' | h'
          · exact d.hQ2_not.2.1 h'
          · exact d.hQ2_not.2.2.1 h'
        have h4' : p ∉ d.A0 := disjoint_right.mp hA0_disj_A1T hp
        simp only [expN, h1', h2', h3', h4', ↓reduceIte]
    rw [h1, h2, h3, h4, h5]
    dsimp [SeedData.n, SeedData.nRest]; ring
  have hexpN_pos : ∀ p ∈ Sn, 1 ≤ expN p := fun p _ => by
    dsimp [expN]
    split_ifs <;> omega
  have hn_pos : 0 < d.n := by rw [hn_eq_prod]; exact prod_prime_pow_pos hSn_pr
  have hn_pf : d.n.primeFactors = Sn := by
    ext p
    rw [Nat.mem_primeFactors, hn_eq_prod]
    constructor
    · rintro ⟨hp, hd, _⟩
      exact (prime_dvd_prod_prime_pow_iff hSn_pr hexpN_pos hp).mp hd
    · intro hp
      exact ⟨hSn_pr p hp, (prime_dvd_prod_prime_pow_iff hSn_pr hexpN_pos (hSn_pr p hp)).mpr hp,
        by rw [← hn_eq_prod]; exact hn_pos.ne'⟩
  have hn_card : d.n.primeFactors.card = d.A0.card + d.A1.card + d.T.card + 3 := by
    rw [hn_pf]
    dsimp [Sn]
    rw [card_insert_of_notMem he_nrest, card_insert_of_notMem hQ1_nrest,
      card_insert_of_notMem hQ2_nrest, card_union_of_disjoint hA0_disj_A1T,
      card_union_of_disjoint d.hA1T_disj]
    ring
  have hn_fact : ∀ p ∈ Sn, d.n.factorization p = expN p := fun p hp => by
    rw [hn_eq_prod, Nat.factorization_prod (fun q hq => pow_ne_zero _ (hSn_pr q hq).ne_zero),
      Finset.sum_apply']
    rw [Finset.sum_eq_single p]
    · rw [(hSn_pr p hp).factorization_pow, Finsupp.single_eq_same]
    · intro q hq hne
      rw [(hSn_pr q hq).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
    · intro h; exact absurd hp h
  have hfact_e : d.n.factorization d.e = 1 := by
    rw [hn_fact d.e (mem_insert_self _ _)]; simp only [expN, ↓reduceIte]
  have hfact_Q1 : d.n.factorization d.Q1 = d.M0 * d.P1 - 1 := by
    rw [hn_fact d.Q1 (mem_insert_of_mem (mem_insert_self _ _))]
    have hne : d.Q1 ≠ d.e := d.he_not.2.2.2.2.2.1.symm
    simp only [expN, hne, ↓reduceIte]
  have hfact_Q2 : d.n.factorization d.Q2 = d.P2 * d.P3 - 1 := by
    rw [hn_fact d.Q2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))]
    have hne1 : d.Q2 ≠ d.e := d.he_not.2.2.2.2.2.2.2.1.symm
    have hne2 : d.Q2 ≠ d.Q1 := d.hQ2_not.2.2.2.2.2.1
    simp only [expN, hne1, hne2, ↓reduceIte]
  have hfact_A0 : ∀ p ∈ d.A0, d.n.factorization p = d.L0 - 1 := fun p hp => by
    rw [hn_fact p (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hp))))]
    have h1' : p ≠ d.e := fun h => d.he_not.1 (h ▸ hp)
    have h2' : p ≠ d.Q1 := fun h => d.hQ1_not.1 (h ▸ hp)
    have h3' : p ≠ d.Q2 := fun h => d.hQ2_not.1 (h ▸ hp)
    simp only [expN, h1', h2', h3', hp, ↓reduceIte]
  have hfact_A1T : ∀ p ∈ d.A1 ∪ d.T, d.n.factorization p = d.P2 - 1 := fun p hp => by
    rw [hn_fact p (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hp))))]
    have h1' : p ≠ d.e := fun h => by
      rw [h] at hp; rcases mem_union.mp hp with h' | h'
      · exact d.he_not.2.1 h'
      · exact d.he_not.2.2.1 h'
    have h2' : p ≠ d.Q1 := fun h => by
      rw [h] at hp; rcases mem_union.mp hp with h' | h'
      · exact d.hQ1_not.2.1 h'
      · exact d.hQ1_not.2.2.1 h'
    have h3' : p ≠ d.Q2 := fun h => by
      rw [h] at hp; rcases mem_union.mp hp with h' | h'
      · exact d.hQ2_not.2.1 h'
      · exact d.hQ2_not.2.2.1 h'
    have h4' : p ∉ d.A0 := disjoint_right.mp hA0_disj_A1T hp
    simp only [expN, h1', h2', h3', h4', ↓reduceIte]
  have hSn_odd : ∀ p ∈ Sn, Odd p := fun p hp => by
    have hpr := hSn_pr p hp
    apply hpr.odd_of_ne_two
    simp only [Sn, mem_insert, mem_union] at hp
    rcases hp with rfl | rfl | rfl | hp | hp
    · have := d.he_gt; have := d.hme_Ps; have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega
    · have := d.hQ1_gt; have := d.hme_Ps; have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega
    · have := d.hQ2_gt; have := d.hme_Ps; have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega
    · have := (d.hA0 p hp).2.1; omega
    · have := (d.hA1T_prop p (by simp [hp])).2.1
      have := d.hme_Ps; have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega
  have hn_odd : Odd d.n := by
    rw [hn_eq_prod]
    exact odd_prod_finset fun p hp => (hSn_odd p hp).pow
  have hj_lt_e : j < d.e := by
    have := d.hQ0_gt; have := d.hQ0L0; have := d.hL0P1; have := d.hP1P2
    have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; have := d.he_gt; omega
  have he_dvd_n : d.e ∣ d.n := dvd_mul_right d.e d.nRest
  have hj_lt_n : j < d.n := hj_lt_e.trans_le (Nat.le_of_dvd hn_pos he_dvd_n)
  have hsq_form : ∃ s0 : ℕ, d.e.Coprime s0 ∧ d.n = d.e ^ (4 * 0 + 1) * s0 ^ 2 := by
    let s0 := d.Q1 ^ ((d.M0 * d.P1 - 1) / 2) * d.Q2 ^ ((d.P2 * d.P3 - 1) / 2) *
      (∏ p ∈ d.A0, p ^ ((d.L0 - 1) / 2)) * (∏ p ∈ d.A1 ∪ d.T, p ^ ((d.P2 - 1) / 2))
    refine ⟨s0, ?_, ?_⟩
    · have hcop_p : ∀ p ∈ insert d.Q1 (insert d.Q2 (d.A0 ∪ (d.A1 ∪ d.T))), d.e.Coprime p := fun p hp =>
        (Nat.coprime_primes d.he_pr (hSn_pr p (mem_insert_of_mem hp))).mpr
          (fun h => he_nrest (h ▸ hp))
      have c1 := (hcop_p d.Q1 (mem_insert_self _ _)).pow_right ((d.M0 * d.P1 - 1) / 2)
      have c2 := (hcop_p d.Q2 (mem_insert_of_mem (mem_insert_self _ _))).pow_right ((d.P2 * d.P3 - 1) / 2)
      have c3 : d.e.Coprime (∏ p ∈ d.A0, p ^ ((d.L0 - 1) / 2)) :=
        Nat.Coprime.prod_right fun p hp =>
          (hcop_p p (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hp)))).pow_right _
      have c4 : d.e.Coprime (∏ p ∈ d.A1 ∪ d.T, p ^ ((d.P2 - 1) / 2)) :=
        Nat.Coprime.prod_right fun p hp =>
          (hcop_p p (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hp)))).pow_right _
      exact ((c1.mul_right c2).mul_right c3).mul_right c4
    · have hev1 : (d.M0 * d.P1 - 1) / 2 * 2 = d.M0 * d.P1 - 1 := by
        obtain ⟨k, hk⟩ := hM1_odd; omega
      have hev2 : (d.P2 * d.P3 - 1) / 2 * 2 = d.P2 * d.P3 - 1 := by
        obtain ⟨k, hk⟩ := hM2_odd; omega
      have hev3 : (d.L0 - 1) / 2 * 2 = d.L0 - 1 := by obtain ⟨k, hk⟩ := hL0_odd; omega
      have hev4 : (d.P2 - 1) / 2 * 2 = d.P2 - 1 := by obtain ⟨k, hk⟩ := hP2_odd; omega
      have hs0_sq : s0 ^ 2 = d.nRest := by
        dsimp [s0, SeedData.nRest]
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
        simp only [← pow_mul, hev1, hev2, hev3, hev4]
      rw [hs0_sq]; simp [SeedData.n]
  have hF_disj_AT : Disjoint d.Fprod.primeFactors d.sigAT.primeFactors := by
    rw [hFprod_pf]; refine disjoint_left.mpr fun q hq hqAT => ?_
    simp only [mem_union] at hq
    rcases hq with (hq | hq) | hq
    · have h1 := hsigA0_lt q hq; have h2 := (d.hsigAT_pf q hqAT).1
      have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
    · exact (d.hw1_pf q hq).2.2.2.2.2.1 hqAT
    · exact (d.hw2_pf q hq).2.2.2.2.2.1 hqAT
  have hFu_disj : Disjoint (d.Fprod.primeFactors ∪ d.sigAT.primeFactors) d.u.primeFactors := by
    rw [hFprod_pf]; refine disjoint_right.mpr fun p hp hmem => ?_
    simp only [mem_union] at hmem
    rcases hmem with ((h | h) | h) | h
    · exact (d.hu_pf p hp).2.2.2.2.1 h
    · exact (d.hu_pf p hp).2.2.2.2.2.2.2.1 h
    · exact (d.hu_pf p hp).2.2.2.2.2.2.2.2.2.1 h
    · exact (d.hu_pf p hp).2.2.2.2.2.1 h
  let P_F := ∏ q ∈ d.Fprod.primeFactors, q ^ (d.Pstar - 1)
  let P_AT := ∏ q ∈ d.sigAT.primeFactors, q ^ (d.Pstar - 1)
  have hPF_pos : 0 < P_F := prod_prime_pow_pos fun q hq => Nat.prime_of_mem_primeFactors hq
  have hPAT_pos : 0 < P_AT := prod_prime_pow_pos fun q hq => Nat.prime_of_mem_primeFactors hq
  have hs_pos : 0 < d.sSeed := Nat.mul_pos (Nat.mul_pos hPF_pos hPAT_pos) hu_pos
  have hPF_pf : P_F.primeFactors = d.Fprod.primeFactors := by
    ext q; rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hd, _⟩
      exact (prime_dvd_prod_prime_pow_iff (fun r hr => Nat.prime_of_mem_primeFactors hr)
        (fun _ _ => hPs_sub1) hq).mp hd
    · intro hq
      have hqpr := Nat.prime_of_mem_primeFactors hq
      exact ⟨hqpr, (prime_dvd_prod_prime_pow_iff (fun r hr => Nat.prime_of_mem_primeFactors hr)
        (fun _ _ => hPs_sub1) hqpr).mpr hq, hPF_pos.ne'⟩
  have hPAT_pf : P_AT.primeFactors = d.sigAT.primeFactors := by
    ext q; rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hd, _⟩
      exact (prime_dvd_prod_prime_pow_iff (fun r hr => Nat.prime_of_mem_primeFactors hr)
        (fun _ _ => hPs_sub1) hq).mp hd
    · intro hq
      have hqpr := Nat.prime_of_mem_primeFactors hq
      exact ⟨hqpr, (prime_dvd_prod_prime_pow_iff (fun r hr => Nat.prime_of_mem_primeFactors hr)
        (fun _ _ => hPs_sub1) hqpr).mpr hq, hPAT_pos.ne'⟩
  have hs_pf : d.sSeed.primeFactors =
      d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors ∪ d.sigAT.primeFactors ∪ d.u.primeFactors := by
    dsimp [SeedData.sSeed]
    rw [Nat.primeFactors_mul (Nat.mul_pos hPF_pos hPAT_pos).ne' hu_pos.ne',
      Nat.primeFactors_mul hPF_pos.ne' hPAT_pos.ne', hPF_pf, hPAT_pf, hFprod_pf]
  have hs_gt_j : ∀ q ∈ d.sSeed.primeFactors, j < q := fun q hq => by
    rw [hs_pf] at hq; simp only [mem_union] at hq
    have h2me_gt_j : j < 2 ^ d.me := by
      have := d.hQ0_gt; have := d.hQ0L0; have := d.hL0P1; have := d.hP1P2
      have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · have := hsigA0_geL0 q hq; have := d.hQ0_gt; have := d.hQ0L0; omega
    · exact h2me_gt_j.trans (d.hw1_pf q hq).1
    · exact h2me_gt_j.trans (d.hw2_pf q hq).1
    · exact h2me_gt_j.trans (d.hsigAT_pf q hq).1
    · exact h2me_gt_j.trans (d.hu_pf q hq).1
  have hs_cop_n : d.sSeed.Coprime d.n := by
    apply Nat.coprime_of_dvd
    intro q hqpr hqs hqn
    have hqs' : q ∈ d.sSeed.primeFactors := Nat.mem_primeFactors.mpr ⟨hqpr, hqs, hs_pos.ne'⟩
    have hqn' : q ∈ Sn := hn_pf ▸ Nat.mem_primeFactors.mpr ⟨hqpr, hqn, hn_pos.ne'⟩
    rw [hs_pf] at hqs'; simp only [mem_union] at hqs'
    simp only [Sn, mem_insert, mem_union] at hqn'
    rcases hqs' with (((hq | hq) | hq) | hq) | hq
    · rcases hqn' with rfl | rfl | rfl | hqn' | hqn'
      · exact d.he_not.2.2.2.1 hq
      · exact d.hQ1_not.2.2.2.1 hq
      · exact d.hQ2_not.2.2.2.1 hq
      · have := hsigA0_geL0 q hq; have := (d.hA0 q hqn').2.2.1; have := d.hQ0L0; omega
      · have := hsigA0_lt q hq; have := (d.hA1T_prop q (by simp [hqn'])).2.1
        have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
    · rcases hqn' with rfl | rfl | rfl | hqn' | (hqn' | hqn')
      · exact d.he_not.2.2.2.2.2.2.1 hq
      · exact (d.hw1_pf d.Q1 hq).2.2.2.2.2.2.1 rfl
      · exact d.hQ2_not.2.2.2.2.2.2 hq
      · exact (d.hw1_pf q hq).2.1 hqn'
      · exact (d.hw1_pf q hq).2.2.1 hqn'
      · exact (d.hw1_pf q hq).2.2.2.1 hqn'
    · rcases hqn' with rfl | rfl | rfl | hqn' | (hqn' | hqn')
      · exact d.he_not.2.2.2.2.2.2.2.2 hq
      · exact (d.hw2_pf d.Q1 hq).2.2.2.2.2.2.1 rfl
      · exact (d.hw2_pf d.Q2 hq).2.2.2.2.2.2.2.2.1 rfl
      · exact (d.hw2_pf q hq).2.1 hqn'
      · exact (d.hw2_pf q hq).2.2.1 hqn'
      · exact (d.hw2_pf q hq).2.2.2.1 hqn'
    · rcases hqn' with rfl | rfl | rfl | hqn' | hqn'
      · exact d.he_not.2.2.2.2.1 hq
      · exact d.hQ1_not.2.2.2.2 hq
      · exact d.hQ2_not.2.2.2.2.1 hq
      · have := (d.hsigAT_pf q hq).1; have := (d.hA0 q hqn').2.2.1
        have := d.hQ0L0; have := d.hL0P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
      · have hp_pr := (d.hA1T_prop q (by simp [hqn'])).1
        have hneg := (d.hA1T_prop q (by simp [hqn'])).2.2.2.2.1
        have hpos : q ≡ 1 [MOD d.P2] := ((Nat.modEq_iff_dvd' hp_pr.one_lt.le).mpr (d.hsigAT_pf q hq).2.1).symm
        have h2 : d.P2 - 1 ≡ 1 [MOD d.P2] := hneg.symm.trans hpos
        have hadd := h2.add_right 1
        rw [Nat.sub_add_cancel d.hP2.one_lt.le] at hadd
        have hdiv2 : d.P2 ∣ 2 := (hadd.dvd_iff (dvd_refl d.P2)).mp (dvd_refl d.P2)
        have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
        have := d.h5P1; have := d.hP1P2; omega
    · rcases hqn' with rfl | rfl | rfl | hqn' | (hqn' | hqn')
      · exact (d.hu_pf d.e hq).2.2.2.2.2.2.2.2.2.2.1 rfl
      · exact (d.hu_pf d.Q1 hq).2.2.2.2.2.2.1 rfl
      · exact (d.hu_pf d.Q2 hq).2.2.2.2.2.2.2.2.1 rfl
      · exact (d.hu_pf q hq).2.1 hqn'
      · exact (d.hu_pf q hq).2.2.1 hqn'
      · exact (d.hu_pf q hq).2.2.2.1 hqn'
  have hPF_PAT_cop : P_F.Coprime P_AT := by
    apply Nat.coprime_of_dvd
    intro q hqpr hq1 hq2
    have h1 : q ∈ d.Fprod.primeFactors := hPF_pf ▸ Nat.mem_primeFactors.mpr ⟨hqpr, hq1, hPF_pos.ne'⟩
    have h2 : q ∈ d.sigAT.primeFactors := hPAT_pf ▸ Nat.mem_primeFactors.mpr ⟨hqpr, hq2, hPAT_pos.ne'⟩
    exact disjoint_left.mp hF_disj_AT h1 h2
  have hPFAT_u_cop : (P_F * P_AT).Coprime d.u := by
    apply Nat.coprime_of_dvd
    intro q hqpr hq1 hq2
    have h1 : q ∈ d.Fprod.primeFactors ∪ d.sigAT.primeFactors := by
      have hmem := Nat.mem_primeFactors.mpr ⟨hqpr, hq1, (Nat.mul_pos hPF_pos hPAT_pos).ne'⟩
      rw [Nat.primeFactors_mul hPF_pos.ne' hPAT_pos.ne', hPF_pf, hPAT_pf] at hmem
      exact hmem
    have h2 : q ∈ d.u.primeFactors := Nat.mem_primeFactors.mpr ⟨hqpr, hq2, hu_pos.ne'⟩
    exact disjoint_left.mp hFu_disj h1 h2
  have hs_fact_FAT : ∀ q ∈ d.Fprod.primeFactors ∪ d.sigAT.primeFactors,
      d.sSeed.factorization q = d.Pstar - 1 := fun q hq => by
    have hPFAT_eq : P_F * P_AT = ∏ r ∈ d.Fprod.primeFactors ∪ d.sigAT.primeFactors, r ^ (d.Pstar - 1) :=
      (prod_union hF_disj_AT).symm
    have hq_mem : q ∈ (P_F * P_AT).primeFactors := by
      rw [Nat.primeFactors_mul hPF_pos.ne' hPAT_pos.ne', hPF_pf, hPAT_pf]; exact hq
    dsimp [SeedData.sSeed]
    rw [factorization_mul_coprime_left (Nat.mul_pos hPF_pos hPAT_pos).ne' hu_pos.ne' hPFAT_u_cop hq_mem,
      hPFAT_eq, Nat.factorization_prod (fun r hr => pow_ne_zero _
        (by rcases mem_union.mp hr with h | h <;> exact (Nat.prime_of_mem_primeFactors h).ne_zero)),
      Finset.sum_apply', Finset.sum_eq_single q]
    · have hqpr : q.Prime := by rcases mem_union.mp hq with h | h <;> exact Nat.prime_of_mem_primeFactors h
      rw [hqpr.factorization_pow, Finsupp.single_eq_same]
    · intro r hr hne
      have hrpr : r.Prime := by rcases mem_union.mp hr with h | h <;> exact Nat.prime_of_mem_primeFactors h
      rw [hrpr.factorization_pow, Finsupp.single_eq_of_ne hne.symm]
    · intro h; exact absurd hq h
  have hs_fact_u : ∀ p ∈ d.u.primeFactors, d.sSeed.factorization p = d.u.factorization p := fun p hp => by
    dsimp [SeedData.sSeed]
    rw [Nat.mul_comm (P_F * P_AT) d.u,
      factorization_mul_coprime_left hu_pos.ne' (Nat.mul_pos hPF_pos hPAT_pos).ne' hPFAT_u_cop.symm hp]
  have hsigma_n : sigmaFn d.n = 2 * (d.n / d.e) * d.sSeed := by
    have hdiv : d.n / d.e = d.nRest := Nat.mul_div_cancel_left d.nRest d.he_pr.pos
    rw [hdiv, hn_eq_prod, sigmaFn_prod_coprime]
    · dsimp [Sn]
      rw [prod_insert he_nrest, prod_insert hQ1_nrest, prod_insert hQ2_nrest, prod_union hA0_disj_A1T]
      have hs1 : sigmaFn (d.e ^ expN d.e) = d.e + 1 := by
        simp only [expN, ↓reduceIte, pow_one]
        rw [← pow_one d.e, sigmaFn_prime_pow d.he_pr]; simp [geom, Finset.sum_range_succ]; ring
      have hs2 : sigmaFn (d.Q1 ^ expN d.Q1) = geom d.Q1 (d.M0 * d.P1) := by
        have hne : d.Q1 ≠ d.e := d.he_not.2.2.2.2.2.1.symm
        simp only [expN, hne, ↓reduceIte]
        rw [sigmaFn_prime_pow d.hQ1_pr, Nat.sub_add_cancel (by omega : 1 ≤ d.M0 * d.P1)]
      have hs3 : sigmaFn (d.Q2 ^ expN d.Q2) = geom d.Q2 (d.P2 * d.P3) := by
        have hne1 : d.Q2 ≠ d.e := d.he_not.2.2.2.2.2.2.2.1.symm
        have hne2 : d.Q2 ≠ d.Q1 := d.hQ2_not.2.2.2.2.2.1
        simp only [expN, hne1, hne2, ↓reduceIte]
        rw [sigmaFn_prime_pow d.hQ2_pr, Nat.sub_add_cancel (by omega : 1 ≤ d.P2 * d.P3)]
      have hs4 : (∏ p ∈ d.A0, sigmaFn (p ^ expN p)) = d.sigA0 := by
        refine prod_congr rfl fun p hp => ?_
        have h1' : p ≠ d.e := fun h => d.he_not.1 (h ▸ hp)
        have h2' : p ≠ d.Q1 := fun h => d.hQ1_not.1 (h ▸ hp)
        have h3' : p ≠ d.Q2 := fun h => d.hQ2_not.1 (h ▸ hp)
        simp only [expN, h1', h2', h3', hp, ↓reduceIte]
        rw [sigmaFn_prime_pow (d.hA0 p hp).1, Nat.sub_add_cancel d.hL0.pos]
      have hs5 : (∏ p ∈ d.A1 ∪ d.T, sigmaFn (p ^ expN p)) = d.sigAT := by
        refine prod_congr rfl fun p hp => ?_
        have h1' : p ≠ d.e := fun h => by
          rw [h] at hp; rcases mem_union.mp hp with h' | h'
          · exact d.he_not.2.1 h'
          · exact d.he_not.2.2.1 h'
        have h2' : p ≠ d.Q1 := fun h => by
          rw [h] at hp; rcases mem_union.mp hp with h' | h'
          · exact d.hQ1_not.2.1 h'
          · exact d.hQ1_not.2.2.1 h'
        have h3' : p ≠ d.Q2 := fun h => by
          rw [h] at hp; rcases mem_union.mp hp with h' | h'
          · exact d.hQ2_not.2.1 h'
          · exact d.hQ2_not.2.2.1 h'
        have h4' : p ∉ d.A0 := disjoint_right.mp hA0_disj_A1T hp
        simp only [expN, h1', h2', h3', h4', ↓reduceIte]
        rw [sigmaFn_prime_pow (d.hA1T_prop p hp).1, Nat.sub_add_cancel d.hP2.pos]
      rw [hs1, hs2, hs3, hs4, hs5, ← d.he_eq, ← d.hQ1_eq, ← d.hQ2_eq]
      have hF_val_le : ∀ q ∈ d.Fprod.primeFactors, d.Fprod.factorization q ≤ d.Pstar - 1 := fun q hq => by
        have hqpr := Nat.prime_of_mem_primeFactors hq
        have hsigA0_cop_w1 : d.sigA0.Coprime d.w1 := Nat.coprime_of_dvd fun r hr h1 h2 => by
          have ha := hsigA0_lt r (Nat.mem_primeFactors.mpr ⟨hr, h1, hsigA0_pos.ne'⟩)
          have hb := (d.hw1_pf r (Nat.mem_primeFactors.mpr ⟨hr, h2, hw1_pos.ne'⟩)).1
          have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
        have hsigA0_cop_w2 : d.sigA0.Coprime d.w2 := Nat.coprime_of_dvd fun r hr h1 h2 => by
          have ha := hsigA0_lt r (Nat.mem_primeFactors.mpr ⟨hr, h1, hsigA0_pos.ne'⟩)
          have hb := (d.hw2_pf r (Nat.mem_primeFactors.mpr ⟨hr, h2, hw2_pos.ne'⟩)).1
          have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
        have hw1_cop_w2 : d.w1.Coprime d.w2 := Nat.coprime_of_dvd fun r hr h1 h2 =>
          (d.hw2_pf r (Nat.mem_primeFactors.mpr ⟨hr, h2, hw2_pos.ne'⟩)).2.2.2.2.2.2.2.1
            (Nat.mem_primeFactors.mpr ⟨hr, h1, hw1_pos.ne'⟩)
        rw [hFprod_pf] at hq
        dsimp [SeedData.Fprod]
        rw [Nat.factorization_mul (Nat.mul_pos hsigA0_pos hw1_pos).ne' hw2_pos.ne',
          Nat.factorization_mul hsigA0_pos.ne' hw1_pos.ne', Finsupp.add_apply, Finsupp.add_apply]
        rcases mem_union.mp hq with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · have e1 : d.w1.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hqpr.not_dvd_one (hsigA0_cop_w1 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h0) hd)
            have e2 : d.w2.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hqpr.not_dvd_one (hsigA0_cop_w2 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h0) hd)
            rw [e1, e2, add_zero, add_zero]
            have hv : 2 ^ d.sigA0.factorization q ≤ d.sigA0 :=
              (Nat.pow_le_pow_left hqpr.two_le _).trans
                (Nat.le_of_dvd hsigA0_pos ((hqpr.pow_dvd_iff_le_factorization hsigA0_pos.ne').mpr le_rfl))
            have hlt : d.sigA0.factorization q < 2 ^ d.sigA0.factorization q := Nat.lt_two_pow_self
            have hs0 : d.sigA0 < d.P1 := d.hP1_sigA0
            have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega
          · have e0 : d.sigA0.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hqpr.not_dvd_one (hsigA0_cop_w1 ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors h1))
            have e2 : d.w2.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hqpr.not_dvd_one (hw1_cop_w2 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) hd)
            rw [e0, e2, zero_add, add_zero]
            exact (d.hw1_pf q h1).2.2.2.2.2.2.2.le
        · have e0 : d.sigA0.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hqpr.not_dvd_one (hsigA0_cop_w2 ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors h2))
          have e1 : d.w1.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hqpr.not_dvd_one (hw1_cop_w2 ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors h2))
          rw [e0, e1, zero_add, zero_add]
          exact (d.hw2_pf q h2).2.2.2.2.2.2.2.2.2.le
      have hF_mul : d.Fprod *
          (∏ q ∈ d.Fprod.primeFactors, q ^ (d.Pstar - 1 - d.Fprod.factorization q)) = P_F :=
        mul_prod_compl_eq_prod_pow hFprod_pos hF_val_le
      have hAT_mul : d.sigAT *
          (∏ q ∈ d.sigAT.primeFactors, q ^ (d.Pstar - 1 - d.sigAT.factorization q)) = P_AT :=
        mul_prod_compl_eq_prod_pow hsigAT_pos fun q hq => (d.hsigAT_pf q hq).2.2.le
      have hA1T_split : (∏ p ∈ d.A1 ∪ d.T, p ^ (d.P2 - 1)) =
          (∏ p ∈ d.A1, p ^ (d.P2 - 1)) * (∏ t' ∈ d.T, t' ^ (d.P2 - 1)) :=
        prod_union d.hA1T_disj
      dsimp [SeedData.nRest, SeedData.sSeed, SeedData.Fprod, SeedData.sigA0, SeedData.sigAT] at hF_mul hAT_mul ⊢
      rw [hA1T_split]
      calc (2 * d.Q2 ^ (d.P2 * d.P3 - 1) * (∏ t' ∈ d.T, t' ^ (d.P2 - 1)) *
              (∏ q ∈ ((∏ p ∈ d.A0, geom p d.L0) * d.w1 * d.w2).primeFactors,
                q ^ (d.Pstar - 1 - ((∏ p ∈ d.A0, geom p d.L0) * d.w1 * d.w2).factorization q))) * d.u *
            ((∏ p ∈ d.A0, p ^ (d.L0 - 1)) * (∏ p ∈ d.A1, p ^ (d.P2 - 1)) * d.w1 *
              (d.Q1 ^ (d.M0 * d.P1 - 1) *
                (∏ q ∈ (∏ p ∈ d.A1 ∪ d.T, geom p d.P2).primeFactors,
                  q ^ (d.Pstar - 1 - (∏ p ∈ d.A1 ∪ d.T, geom p d.P2).factorization q)) * d.w2 *
                ((∏ p ∈ d.A0, geom p d.L0) * (∏ p ∈ d.A1 ∪ d.T, geom p d.P2))))
          = 2 * (d.Q1 ^ (d.M0 * d.P1 - 1) * d.Q2 ^ (d.P2 * d.P3 - 1) *
              (∏ p ∈ d.A0, p ^ (d.L0 - 1)) *
              ((∏ p ∈ d.A1, p ^ (d.P2 - 1)) * (∏ t' ∈ d.T, t' ^ (d.P2 - 1)))) *
            (((∏ p ∈ d.A0, geom p d.L0) * d.w1 * d.w2 *
              (∏ q ∈ ((∏ p ∈ d.A0, geom p d.L0) * d.w1 * d.w2).primeFactors,
                q ^ (d.Pstar - 1 - ((∏ p ∈ d.A0, geom p d.L0) * d.w1 * d.w2).factorization q))) *
             ((∏ p ∈ d.A1 ∪ d.T, geom p d.P2) *
              (∏ q ∈ (∏ p ∈ d.A1 ∪ d.T, geom p d.P2).primeFactors,
                q ^ (d.Pstar - 1 - (∏ p ∈ d.A1 ∪ d.T, geom p d.P2).factorization q))) * d.u) := by
            ring
        _ = 2 * (d.Q1 ^ (d.M0 * d.P1 - 1) * d.Q2 ^ (d.P2 * d.P3 - 1) *
              (∏ p ∈ d.A0, p ^ (d.L0 - 1)) *
              ((∏ p ∈ d.A1, p ^ (d.P2 - 1)) * (∏ t' ∈ d.T, t' ^ (d.P2 - 1)))) *
            (P_F * P_AT * d.u) := by rw [hF_mul, hAT_mul]
    · intro x hx y hy hxy
      exact ((Nat.coprime_primes (hSn_pr x hx) (hSn_pr y hy)).mpr hxy).pow _ _
  exact ⟨hn_pos.ne', hs_pos.ne', hn_odd, hj_lt_n, hj_lt_e, he_dvd_n, hsq_form, hn_pf, hn_card,
    ⟨hfact_e, hfact_Q1, hfact_Q2, hfact_A0, hfact_A1T⟩, hs_cop_n, hs_gt_j, hs_pf,
    hs_fact_FAT, hs_fact_u, hsigma_n⟩

private lemma seed_abundancy_and_budget {j : ℕ} (d : SeedData j) :
    d.n ∣ d.e * sigmaFn d.n ∧ ¬ d.n ∣ sigmaFn d.n ∧
    d.n < sigmaFn d.n ∧ sigmaFn d.n < 2 * d.n ∧ j * (2 * d.n - sigmaFn d.n) < d.n ∧
    20 * j * sigmaFn (FirstRepairBudget.squareMultiple d.sSeed) * d.sSeed +
      d.sSeed * FirstRepairBudget.squareMultiple d.sSeed ≤
      20 * j * d.e * FirstRepairBudget.squareMultiple d.sSeed := by
  obtain ⟨hn_ne, _, _, _, _, he_dvd_n, _, hn_pf, _, hfact, _, _, hs_pf, _, _, hsigma_n⟩ :=
    seed_basic_props d
  obtain ⟨hfe, hfQ1, hfQ2, hfA0, hfA1T⟩ := hfact
  have hn_pos : 0 < d.n := Nat.pos_of_ne_zero hn_ne
  let Sextra := insert d.e (insert d.Q1 (insert d.Q2 (d.A1 ∪ d.T)))
  have hA0_disj_extra : Disjoint d.A0 Sextra := disjoint_left.mpr fun p hp0 hpE => by
    simp only [Sextra, mem_insert, mem_union] at hpE
    rcases hpE with rfl | rfl | rfl | hp | hp
    · exact d.he_not.1 hp0
    · exact d.hQ1_not.1 hp0
    · exact d.hQ2_not.1 hp0
    · have h1 := (d.hA0 p hp0).2.2.1; have h2 := (d.hA1T_prop p (mem_union_left _ hp)).2.1
      have := d.hQ0L0; have := d.hL0P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
    · have h1 := (d.hA0 p hp0).2.2.1; have h2 := (d.hA1T_prop p (mem_union_right _ hp)).2.1
      have := d.hQ0L0; have := d.hL0P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
  have hnpf_part : d.n.primeFactors = d.A0 ∪ Sextra := by
    rw [hn_pf]; ext x; simp only [Sextra, mem_insert, mem_union]; tauto
  have hratio_eq : (sigmaFn d.n : ℝ) / (d.n : ℝ) =
      (∏ p ∈ d.A0, Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor d.L0 p) *
      (∏ p ∈ Sextra, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
        ((p ^ d.n.factorization p : ℕ) : ℝ)) := by
    have hself : ∏ p ∈ d.n.primeFactors, p ^ d.n.factorization p = d.n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn_ne
    have hsig_prod : sigmaFn d.n = ∏ p ∈ d.n.primeFactors, geom p (d.n.factorization p + 1) := by
      conv_lhs => rw [← hself]
      rw [sigmaFn_prod_coprime]
      · refine prod_congr rfl fun p hp => sigmaFn_prime_pow (Nat.prime_of_mem_primeFactors hp)
      · intro x hx y hy hxy
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
          (Nat.prime_of_mem_primeFactors hy)).mpr hxy).pow _ _
    have hdiv_prod : (sigmaFn d.n : ℝ) / (d.n : ℝ) =
        ∏ p ∈ d.n.primeFactors, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
          ((p ^ d.n.factorization p : ℕ) : ℝ) := by
      rw [hsig_prod]
      conv_lhs => arg 2; rw [← hself]
      rw [Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
    rw [hdiv_prod, hnpf_part, prod_union hA0_disj_extra]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [hfA0 p hp, Nat.sub_add_cancel d.hL0.pos]
    have hsub : d.L0 - 1 = d.L0 - 1 := rfl
    exact geom_div_pow_eq_factor (d.hA0 p hp).1.pos d.hL0.pos
  have hSextra_gt_one : ∀ p ∈ Sextra,
      (1 : ℝ) < ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) / ((p ^ d.n.factorization p : ℕ) : ℝ) := by
    intro p hp
    have hpmem : p ∈ d.n.primeFactors := by rw [hnpf_part]; exact mem_union_right _ hp
    have hp_pr := Nat.prime_of_mem_primeFactors hpmem
    have hfp : 1 ≤ d.n.factorization p :=
      hp_pr.factorization_pos_of_dvd hn_ne (Nat.dvd_of_mem_primeFactors hpmem)
    have hsub : d.n.factorization p + 1 - 1 = d.n.factorization p := by omega
    have h := one_lt_geom_div_pow hp_pr.two_le (by omega : 2 ≤ d.n.factorization p + 1)
    rwa [hsub] at h
  have hE_gt_one : (1 : ℝ) < ∏ p ∈ Sextra, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
      ((p ^ d.n.factorization p : ℕ) : ℝ) := by
    have he_mem : d.e ∈ Sextra := mem_insert_self _ _
    have hsplit : ∏ p ∈ Sextra, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
        ((p ^ d.n.factorization p : ℕ) : ℝ) =
        (((geom d.e (d.n.factorization d.e + 1) : ℕ) : ℝ) / ((d.e ^ d.n.factorization d.e : ℕ) : ℝ)) *
        ∏ p ∈ Sextra.erase d.e, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
          ((p ^ d.n.factorization p : ℕ) : ℝ) := (mul_prod_erase Sextra _ he_mem).symm
    rw [hsplit]
    have h1 := hSextra_gt_one d.e he_mem
    have h2 : (1 : ℝ) ≤ ∏ p ∈ Sextra.erase d.e, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
        ((p ^ d.n.factorization p : ℕ) : ℝ) :=
      one_le_prod_real fun p hp => (hSextra_gt_one p (mem_of_mem_erase hp)).le
    nlinarith only [h1, h2]
  have hP0_pos : (0 : ℝ) < ∏ p ∈ d.A0, Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor d.L0 p := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast d.hj
    have : (1 : ℝ) ≤ 2 - 1 / (j : ℝ) := by
      have : 1 / (j : ℝ) ≤ 1 := div_le_one_of_le₀ hj1 (by positivity)
      linarith
    linarith [d.hPlo]
  have hratio_lo : 2 - 1 / (j : ℝ) < (sigmaFn d.n : ℝ) / (d.n : ℝ) := by
    rw [hratio_eq]
    calc 2 - 1 / (j : ℝ) < ∏ p ∈ d.A0, Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor d.L0 p := d.hPlo
      _ = (∏ p ∈ d.A0, Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor d.L0 p) * 1 := (mul_one _).symm
      _ < (∏ p ∈ d.A0, Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor d.L0 p) *
          (∏ p ∈ Sextra, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
            ((p ^ d.n.factorization p : ℕ) : ℝ)) := mul_lt_mul_of_pos_left hE_gt_one hP0_pos
  have hSextra_card : Sextra.card ≤ (d.Rmul + 1) * d.C + 3 := by
    dsimp [Sextra]
    have h1 : (insert d.e (insert d.Q1 (insert d.Q2 (d.A1 ∪ d.T)))).card ≤ (d.A1 ∪ d.T).card + 3 := by
      have a := card_insert_le d.e (insert d.Q1 (insert d.Q2 (d.A1 ∪ d.T)))
      have b := card_insert_le d.Q1 (insert d.Q2 (d.A1 ∪ d.T))
      have c := card_insert_le d.Q2 (d.A1 ∪ d.T)
      omega
    have h2 : (d.A1 ∪ d.T).card = (d.Rmul + 1) * d.C := by
      rw [card_union_of_disjoint d.hA1T_disj, d.hA1_card, d.hT_card]; ring
    omega
  have hSextra_gt : ∀ p ∈ Sextra, 2 ^ d.me < p := fun p hp => by
    simp only [Sextra, mem_insert, mem_union] at hp
    rcases hp with rfl | rfl | rfl | hp | hp
    · exact d.he_gt
    · exact d.hQ1_gt
    · exact d.hQ2_gt
    · exact (d.hA1T_prop p (mem_union_left _ hp)).2.1
    · exact (d.hA1T_prop p (mem_union_right _ hp)).2.1
  have hE_hi : ∏ p ∈ Sextra, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
      ((p ^ d.n.factorization p : ℕ) : ℝ) ≤ 1 + 1 / (16 * (j : ℝ)) := by
    have hterm : ∀ p ∈ Sextra,
        ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) / ((p ^ d.n.factorization p : ℕ) : ℝ) ≤
        1 + 2 / ((2 ^ d.me : ℕ) : ℝ) := fun p hp => by
      have hpmem : p ∈ d.n.primeFactors := by rw [hnpf_part]; exact mem_union_right _ hp
      have hp_pr := Nat.prime_of_mem_primeFactors hpmem
      have h1 := geom_div_pow_le hp_pr.two_le (by omega : 1 ≤ d.n.factorization p + 1)
      have hsub : d.n.factorization p + 1 - 1 = d.n.factorization p := by omega
      rw [hsub] at h1
      have h2 : 2 / (p : ℝ) ≤ 2 / ((2 ^ d.me : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (hSextra_gt p hp).le)
      linarith only [h1, h2]
    have hprod1 : ∏ p ∈ Sextra, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
        ((p ^ d.n.factorization p : ℕ) : ℝ) ≤
        ∏ _p ∈ Sextra, (1 + 2 / ((2 ^ d.me : ℕ) : ℝ)) :=
      prod_le_prod₀ (fun p _ => by positivity) hterm
    have hprod2 : ∏ _p ∈ Sextra, (1 + 2 / ((2 ^ d.me : ℕ) : ℝ)) ≤
        Real.exp (∑ _p ∈ Sextra, (2 : ℝ) / ((2 ^ d.me : ℕ) : ℝ)) :=
      prod_one_add_le_exp_sum fun _ _ => by positivity
    have hsum_le : ∑ _p ∈ Sextra, (2 : ℝ) / ((2 ^ d.me : ℕ) : ℝ) ≤ 1 / (32 * (j : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
      have hcardR : (Sextra.card : ℝ) ≤ (((d.Rmul + 1) * d.C + 3 : ℕ) : ℝ) := by
        exact_mod_cast hSextra_card
      calc (Sextra.card : ℝ) * (2 / ((2 ^ d.me : ℕ) : ℝ))
          = (2 * (Sextra.card : ℝ)) / ((2 ^ d.me : ℕ) : ℝ) := by ring
        _ ≤ (2 * (((d.Rmul + 1) * d.C + 3 : ℕ) : ℝ)) / ((2 ^ d.me : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hcardR]) (by positivity)
        _ ≤ 1 / (32 * (j : ℝ)) := d.hextra_ratio
    have hx_le : 1 / (32 * (j : ℝ)) ≤ 1 / 2 := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast d.hj
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hj1]
    calc ∏ p ∈ Sextra, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
            ((p ^ d.n.factorization p : ℕ) : ℝ)
        ≤ Real.exp (∑ _p ∈ Sextra, (2 : ℝ) / ((2 ^ d.me : ℕ) : ℝ)) := hprod1.trans hprod2
      _ ≤ Real.exp (1 / (32 * (j : ℝ))) := Real.exp_le_exp.mpr hsum_le
      _ ≤ 1 + 2 * (1 / (32 * (j : ℝ))) := exp_le_one_add_two_mul (by positivity) hx_le
      _ = 1 + 1 / (16 * (j : ℝ)) := by ring
  have hratio_hi : (sigmaFn d.n : ℝ) / (d.n : ℝ) < 2 - 1 / (4 * (j : ℝ)) := by
    rw [hratio_eq]
    have hP0_hi := d.hPhi
    have hE_pos : (0 : ℝ) < ∏ p ∈ Sextra, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
        ((p ^ d.n.factorization p : ℕ) : ℝ) := by linarith only [hE_gt_one]
    have hmul : (∏ p ∈ d.A0, Conjectures.OddPerfect.SingleDeficitSeeds_aux.factor d.L0 p) *
        (∏ p ∈ Sextra, ((geom p (d.n.factorization p + 1) : ℕ) : ℝ) /
          ((p ^ d.n.factorization p : ℕ) : ℝ)) <
        (2 - 1 / (2 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hP0_hi hE_pos)
        (mul_le_mul_of_nonneg_left hE_hi (by
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast d.hj
          have : 1 / (2 * (j : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hj1]
          linarith only [this]))
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast d.hj
    have hquad : (2 - 1 / (2 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) ≤ 2 - 1 / (4 * (j : ℝ)) := by
      have h1 : (2 - 1 / (2 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) =
          2 - 3 / (8 * (j : ℝ)) - 1 / (32 * (j : ℝ) ^ 2) := by
        field_simp [hjpos.ne']; ring
      have h2 : 1 / (4 * (j : ℝ)) ≤ 3 / (8 * (j : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hjpos]
      have h3 : (0 : ℝ) ≤ 1 / (32 * (j : ℝ) ^ 2) := by positivity
      linarith only [h1, h2, h3]
    exact lt_of_lt_of_le hmul hquad
  have hnR_pos : (0 : ℝ) < (d.n : ℝ) := by exact_mod_cast hn_pos
  have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast d.hj
  have hn_lt_sig : d.n < sigmaFn d.n := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast d.hj
    have h1 : (1 : ℝ) ≤ 2 - 1 / (j : ℝ) := by
      have : 1 / (j : ℝ) ≤ 1 := div_le_one_of_le₀ hj1 hjR_pos.le
      linarith only [this]
    have hlt : (1 : ℝ) < (sigmaFn d.n : ℝ) / (d.n : ℝ) := lt_of_le_of_lt h1 hratio_lo
    rw [one_lt_div hnR_pos] at hlt
    exact_mod_cast hlt
  have hsig_lt_2n : sigmaFn d.n < 2 * d.n := by
    have hlt : (sigmaFn d.n : ℝ) / (d.n : ℝ) < 2 := by
      have hpos : (0 : ℝ) < 1 / (4 * (j : ℝ)) := by positivity
      linarith only [hratio_hi, hpos]
    rw [div_lt_iff₀ hnR_pos] at hlt
    exact_mod_cast hlt
  have hnot_dvd : ¬ d.n ∣ sigmaFn d.n := by
    rintro ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> omega
    have : 2 * d.n ≤ d.n * k := by
      calc 2 * d.n = d.n * 2 := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_left d.n hk2
    omega
  have hn_dvd_esig : d.n ∣ d.e * sigmaFn d.n := by
    refine ⟨2 * d.sSeed, ?_⟩
    rw [hsigma_n]
    have heq : d.e * (d.n / d.e) = d.n := Nat.mul_div_cancel' he_dvd_n
    calc d.e * (2 * (d.n / d.e) * d.sSeed) = (d.e * (d.n / d.e)) * (2 * d.sSeed) := by ring
      _ = d.n * (2 * d.sSeed) := by rw [heq]
  have hdef : j * (2 * d.n - sigmaFn d.n) < d.n := by
    have h1 : (2 - 1 / (j : ℝ)) * (d.n : ℝ) < (sigmaFn d.n : ℝ) := (lt_div_iff₀ hnR_pos).mp hratio_lo
    have h2 : (j : ℝ) * (2 * (d.n : ℝ) - (sigmaFn d.n : ℝ)) < (d.n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left h1 hjR_pos
      have hre : (j : ℝ) * ((2 - 1 / (j : ℝ)) * (d.n : ℝ)) = 2 * (j : ℝ) * (d.n : ℝ) - (d.n : ℝ) := by
        field_simp [hjR_pos.ne']
      linarith only [hmul, hre]
    have hcast : ((j * (2 * d.n - sigmaFn d.n) : ℕ) : ℝ) < (d.n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hsig_lt_2n.le, Nat.cast_mul, Nat.cast_ofNat]
      exact h2
    exact_mod_cast hcast
  have hload : 8 * j * d.sSeed + d.e ≤ 8 * j * d.e := by
    have heq : (sigmaFn d.n : ℝ) / (d.n : ℝ) = (2 * (d.sSeed : ℝ)) / (d.e : ℝ) := by
      have h1 : d.e * sigmaFn d.n = 2 * d.n * d.sSeed := by
        rw [hsigma_n]
        have heq' : d.e * (d.n / d.e) = d.n := Nat.mul_div_cancel' he_dvd_n
        calc d.e * (2 * (d.n / d.e) * d.sSeed) = 2 * (d.e * (d.n / d.e)) * d.sSeed := by ring
          _ = 2 * d.n * d.sSeed := by rw [heq']
      have h1R : (d.e : ℝ) * (sigmaFn d.n : ℝ) = 2 * (d.n : ℝ) * (d.sSeed : ℝ) := by exact_mod_cast h1
      have heR : (0 : ℝ) < (d.e : ℝ) := by exact_mod_cast d.he_pr.pos
      rw [div_eq_div_iff hnR_pos.ne' heR.ne']
      linarith only [h1R]
    rw [heq] at hratio_hi
    have heR : (0 : ℝ) < (d.e : ℝ) := by exact_mod_cast d.he_pr.pos
    have hmul : (4 * (j : ℝ) * (d.e : ℝ)) * ((2 * (d.sSeed : ℝ)) / (d.e : ℝ)) <
        (4 * (j : ℝ) * (d.e : ℝ)) * (2 - 1 / (4 * (j : ℝ))) :=
      mul_lt_mul_of_pos_left hratio_hi (by positivity)
    have hlhs : (4 * (j : ℝ) * (d.e : ℝ)) * ((2 * (d.sSeed : ℝ)) / (d.e : ℝ)) =
        8 * (j : ℝ) * (d.sSeed : ℝ) := by field_simp [heR.ne']; ring
    have hrhs : (4 * (j : ℝ) * (d.e : ℝ)) * (2 - 1 / (4 * (j : ℝ))) =
        8 * (j : ℝ) * (d.e : ℝ) - (d.e : ℝ) := by field_simp [hjR_pos.ne']; ring
    have hlt : 8 * (j : ℝ) * (d.sSeed : ℝ) + (d.e : ℝ) < 8 * (j : ℝ) * (d.e : ℝ) := by
      linarith only [hmul, hlhs, hrhs]
    have hnat : 8 * j * d.sSeed + d.e < 8 * j * d.e := by exact_mod_cast hlt
    omega
  have hmass_s : ((1000 * j : ℕ) : ℝ) * Conjectures.OddPerfect.SizeBounds.mass d.sSeed ≤ 3 := by
    have hmass_sub : Conjectures.OddPerfect.SizeBounds.mass d.sSeed ≤
        Conjectures.OddPerfect.SizeBounds.mass d.sigA0 +
        Conjectures.OddPerfect.SizeBounds.mass d.sigAT +
        Conjectures.OddPerfect.SizeBounds.mass d.w1 +
        Conjectures.OddPerfect.SizeBounds.mass d.w2 +
        Conjectures.OddPerfect.SizeBounds.mass d.u := by
      unfold Conjectures.OddPerfect.SizeBounds.mass
      rw [hs_pf]
      have hnn : ∀ x : ℕ, (0 : ℝ) ≤ (1 : ℝ) / (x : ℝ) := fun _ => by positivity
      have u1 := sum_union_le_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
        (S1 := d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors ∪ d.sigAT.primeFactors)
        (S2 := d.u.primeFactors) hnn
      have u2 := sum_union_le_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
        (S1 := d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors)
        (S2 := d.sigAT.primeFactors) hnn
      have u3 := sum_union_le_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
        (S1 := d.sigA0.primeFactors ∪ d.w1.primeFactors) (S2 := d.w2.primeFactors) hnn
      have u4 := sum_union_le_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
        (S1 := d.sigA0.primeFactors) (S2 := d.w1.primeFactors) hnn
      linarith only [u1, u2, u3, u4]
    have h1 : ((1000 * j : ℕ) : ℝ) * Conjectures.OddPerfect.SizeBounds.mass d.sigA0 ≤ 1 := d.hmassA0
    have h2 : (1000 * (j : ℝ)) *
        (Conjectures.OddPerfect.SizeBounds.mass d.sigAT +
          Conjectures.OddPerfect.SizeBounds.mass d.w1 +
          Conjectures.OddPerfect.SizeBounds.mass d.w2 +
          Conjectures.OddPerfect.SizeBounds.mass d.u) ≤ 2 := d.hmass_extra
    have hcast : ((1000 * j : ℕ) : ℝ) = 1000 * (j : ℝ) := by push_cast; rfl
    rw [hcast] at h1 ⊢
    have hmul := mul_le_mul_of_nonneg_left hmass_sub (show (0 : ℝ) ≤ 1000 * (j : ℝ) by positivity)
    linarith only [hmul, h1, h2]
  have hbudget := Conjectures.OddPerfect.BudgetEnd.squareBudget d.hj hmass_s hload
  exact ⟨hn_dvd_esig, hnot_dvd, hn_lt_sig, hsig_lt_2n, hdef, hbudget⟩

private lemma seed_repair_prime {j : ℕ} (d : SeedData j) :
    let b := FirstRepairBudget.squareMultiple d.sSeed
    ∃ z : ℕ, z.Prime ∧ j < z ∧ z.Coprime (d.n * d.sSeed) ∧
      sigmaFn (d.n * b) < z ∧
      d.e ∣ sigmaFn (z ^ 2) ∧ ¬ d.e ^ 2 ∣ sigmaFn (b * z ^ 2) ∧
      Nat.gcd (sigmaFn (b * z ^ 2)) d.n = d.e ∧
      (z ^ 2 + z + 1).Coprime d.sSeed ∧
      40 * j * sigmaFn (b * z ^ 2) * d.sSeed + d.sSeed * (b * z ^ 2) ≤
        40 * j * d.e * (b * z ^ 2) := by
  dsimp only
  let b := FirstRepairBudget.squareMultiple d.sSeed
  obtain ⟨hn_ne, hs_ne, _, _, _, he_dvd_n, _, hn_pf, _, _, hs_cop_n, _, hs_pf,
    hs_fact_FAT, hs_fact_u, _⟩ := seed_basic_props d
  obtain ⟨_, _, _, _, _, hbudget20⟩ := seed_abundancy_and_budget d
  have hb_pf : b.primeFactors = d.sSeed.primeFactors := squareMultiple_primeFactors d.sSeed
  have hb_ne : b ≠ 0 := prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hPs_odd : Odd d.Pstar :=
    d.hPstar.odd_of_ne_two (by have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega)
  have hsigb_cop_n : (sigmaFn b).Coprime d.n := by
    have hself : ∏ q ∈ b.primeFactors, q ^ b.factorization q = b := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hb_ne
    have hsig_prod : sigmaFn b = ∏ q ∈ b.primeFactors, sigmaFn (q ^ b.factorization q) := by
      conv_lhs => rw [← hself]
      exact sigmaFn_prod_coprime fun x hx y hy hxy =>
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
          (Nat.prime_of_mem_primeFactors hy)).mpr hxy).pow _ _
    rw [hsig_prod]
    apply Nat.Coprime.prod_left
    intro q hq
    have hqs : q ∈ d.sSeed.primeFactors := hb_pf ▸ hq
    have hqpr := Nat.prime_of_mem_primeFactors hqs
    have hqb := squareMultiple_factorization hqs
    apply Nat.coprime_of_dvd
    intro r hr_pr hr_sig hr_n
    have hr_mem : r ∈ d.n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hr_n, hn_ne⟩
    rw [hn_pf] at hr_mem
    have hq_split : q ∈ d.Fprod.primeFactors ∪ d.sigAT.primeFactors ∨ q ∈ d.u.primeFactors := by
      rw [hs_pf] at hqs
      have hFpf : d.Fprod.primeFactors = d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors := by
        dsimp [SeedData.Fprod]
        have ha : 0 < d.sigA0 := prod_pos fun _ _ => geom_pos d.hL0.pos
        have hb1 : 0 < d.w1 := Nat.pos_of_ne_zero d.hw1_ne
        have hb2 : 0 < d.w2 := Nat.pos_of_ne_zero d.hw2_ne
        rw [Nat.primeFactors_mul (Nat.mul_pos ha hb1).ne' hb2.ne',
          Nat.primeFactors_mul ha.ne' hb1.ne']
      rw [hFpf]; simp only [mem_union] at hqs ⊢; tauto
    rcases hq_split with hqFAT | hqu
    · have hv_eq : b.factorization q = d.Pstar - 1 := by
        rw [hqb, hs_fact_FAT q hqFAT]
        obtain ⟨k, hk⟩ := hPs_odd; omega
      rw [hv_eq, sigmaFn_prime_pow hqpr, Nat.sub_add_cancel d.hPstar.pos] at hr_sig
      rcases geom_prime_dvd_cases d.hPstar hr_pr hqpr.pos hr_sig with rfl | hcase
      · simp only [mem_insert, mem_union] at hr_mem
        rcases hr_mem with h | h | h | h | h | h
        · have := d.he_gt; have := d.hme_Ps; omega
        · have := d.hQ1_gt; have := d.hme_Ps; omega
        · have := d.hQ2_gt; have := d.hme_Ps; omega
        · have := (d.hA0 d.Pstar h).2.2.1; have := d.hQ0L0; have := d.hL0P1
          have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega
        · have := (d.hA1T_prop d.Pstar (mem_union_left _ h)).2.1; have := d.hme_Ps; omega
        · have := (d.hA1T_prop d.Pstar (mem_union_right _ h)).2.1; have := d.hme_Ps; omega
      · have hr_mod1 : r ≡ 1 [MOD d.Pstar] :=
          ((Nat.modEq_iff_dvd' hr_pr.one_lt.le).mpr hcase.2.1).symm
        have hPs5 : 5 < d.Pstar := by
          have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega
        simp only [mem_insert, mem_union] at hr_mem
        rcases hr_mem with rfl | rfl | rfl | hrA0 | hrA1 | hrT
        · have hmod := d.hePs
          have heq1 : Nat.mod d.e d.Pstar = 1 :=
            Eq.trans hr_mod1 (Nat.mod_eq_of_lt d.hPstar.one_lt)
          omega
        · have h2 : d.Pstar - 1 ≡ 1 [MOD d.Pstar] := d.hQ1_Ps.symm.trans hr_mod1
          have hadd := h2.add_right 1
          rw [Nat.sub_add_cancel d.hPstar.one_lt.le] at hadd
          have := Nat.le_of_dvd (by decide : 0 < 2) ((hadd.dvd_iff (dvd_refl d.Pstar)).mp (dvd_refl _))
          omega
        · have h2 : d.Pstar - 1 ≡ 1 [MOD d.Pstar] := d.hQ2_Ps.symm.trans hr_mod1
          have hadd := h2.add_right 1
          rw [Nat.sub_add_cancel d.hPstar.one_lt.le] at hadd
          have := Nat.le_of_dvd (by decide : 0 < 2) ((hadd.dvd_iff (dvd_refl d.Pstar)).mp (dvd_refl _))
          omega
        · have h1 := Nat.le_of_dvd (by have := hr_pr.two_le; omega) hcase.2.1
          have h2 := (d.hA0 r hrA0).2.2.1
          have := d.hQ0L0; have := d.hL0P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega
        · have h2 : d.Pstar - 1 ≡ 1 [MOD d.Pstar] :=
            (d.hA1T_prop r (mem_union_left _ hrA1)).2.2.2.2.2.symm.trans hr_mod1
          have hadd := h2.add_right 1
          rw [Nat.sub_add_cancel d.hPstar.one_lt.le] at hadd
          have := Nat.le_of_dvd (by decide : 0 < 2) ((hadd.dvd_iff (dvd_refl d.Pstar)).mp (dvd_refl _))
          omega
        · have h2 : d.Pstar - 1 ≡ 1 [MOD d.Pstar] :=
            (d.hA1T_prop r (mem_union_right _ hrT)).2.2.2.2.2.symm.trans hr_mod1
          have hadd := h2.add_right 1
          rw [Nat.sub_add_cancel d.hPstar.one_lt.le] at hadd
          have := Nat.le_of_dvd (by decide : 0 < 2) ((hadd.dvd_iff (dvd_refl d.Pstar)).mp (dvd_refl _))
          omega
    · have hv_eq : b.factorization q = 2 := by
        rw [hqb, hs_fact_u q hqu]
        have hpos : 1 ≤ d.u.factorization q :=
          hqpr.factorization_pos_of_dvd d.hu_ne (Nat.dvd_of_mem_primeFactors hqu)
        have hlt3 := (d.hu_pf q hqu).2.2.2.2.2.2.2.2.2.2.2
        omega
      rw [hv_eq, sigmaFn_prime_pow hqpr] at hr_sig
      have hgeom3 : geom q 3 = q ^ 2 + q + 1 := by simp [geom, Finset.sum_range_succ]; ring
      simp only [mem_insert, mem_union] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | hrA0 | hrA1 | hrT
      · rw [hgeom3] at hr_sig
        have heo : Odd d.e := d.he_pr.odd_of_ne_two (by
          have := d.he_gt; have := d.hme_Ps; have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega)
        have hqo : Odd q := hqpr.odd_of_ne_two (by
          have := (d.hu_pf q hqu).1; have := d.hme_Ps; have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega)
        have hqe : q ∣ d.e + 1 := (Nat.dvd_of_mem_primeFactors hqu).trans ⟨_, by rw [mul_comm, d.he_eq]⟩
        exact FirstRepairEulerAvoid.eulerPrimeAvoidsPhiThree d.he_pr hqpr heo hqo hqe hr_sig
      · rcases geom_prime_dvd_cases (by decide : Nat.Prime 3) hr_pr hqpr.pos hr_sig with h3 | hcase
        · have := d.hQ1_mod3; rw [h3] at this; norm_num at this
        · have hmod1 : Nat.mod d.Q1 3 = 1 :=
            Eq.trans ((Nat.modEq_iff_dvd' hr_pr.one_lt.le).mpr hcase.2.1).symm (by decide)
          have := d.hQ1_mod3; omega
      · rcases geom_prime_dvd_cases (by decide : Nat.Prime 3) hr_pr hqpr.pos hr_sig with h3 | hcase
        · have := d.hQ2_mod3; rw [h3] at this; norm_num at this
        · have hmod1 : Nat.mod d.Q2 3 = 1 :=
            Eq.trans ((Nat.modEq_iff_dvd' hr_pr.one_lt.le).mpr hcase.2.1).symm (by decide)
          have := d.hQ2_mod3; omega
      · rcases geom_prime_dvd_cases (by decide : Nat.Prime 3) hr_pr hqpr.pos hr_sig with h3 | hcase
        · have := (d.hA0 r hrA0).2.2.2; rw [h3] at this; norm_num at this
        · have hmod1 : Nat.mod r 3 = 1 :=
            Eq.trans ((Nat.modEq_iff_dvd' hr_pr.one_lt.le).mpr hcase.2.1).symm (by decide)
          have := (d.hA0 r hrA0).2.2.2; omega
      · rcases geom_prime_dvd_cases (by decide : Nat.Prime 3) hr_pr hqpr.pos hr_sig with h3 | hcase
        · have := (d.hA1T_prop r (mem_union_left _ hrA1)).2.2.1; rw [h3] at this; norm_num at this
        · have hmod1 : Nat.mod r 3 = 1 :=
            Eq.trans ((Nat.modEq_iff_dvd' hr_pr.one_lt.le).mpr hcase.2.1).symm (by decide)
          have := (d.hA1T_prop r (mem_union_left _ hrA1)).2.2.1; omega
      · rcases geom_prime_dvd_cases (by decide : Nat.Prime 3) hr_pr hqpr.pos hr_sig with h3 | hcase
        · have := (d.hA1T_prop r (mem_union_right _ hrT)).2.2.1; rw [h3] at this; norm_num at this
        · have hmod1 : Nat.mod r 3 = 1 :=
            Eq.trans ((Nat.modEq_iff_dvd' hr_pr.one_lt.le).mpr hcase.2.1).symm (by decide)
          have := (d.hA1T_prop r (mem_union_right _ hrT)).2.2.1; omega
  obtain ⟨u0, hu0_cop, hu0_1, hu0_2⟩ :=
    FirstRepairRootLift.existsExactResidue d.he_pr (Or.inr d.he3)
  let Zlo := max (max j (80 * j * sigmaFn b)) (sigmaFn (d.n * b))
  obtain ⟨z, hz_pr, hz_gt, hz_cop, hz_dvd1, hz_ndvd2, hz_gcd, hz_cop_s⟩ :=
    exists_repair_prime_avoid_s Zlo hn_ne (Nat.pos_of_ne_zero hs_ne) hs_cop_n
      d.he_pr he_dvd_n hu0_cop hu0_1 hu0_2
  have hb_cop_z : b.Coprime z := by
    dsimp [b, FirstRepairBudget.squareMultiple]
    apply Nat.Coprime.prod_left
    intro p hp
    have hzs : z.Coprime d.sSeed := (Nat.coprime_mul_iff_right.mp hz_cop).2
    exact ((hzs.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm).pow_left _
  have hsig_v : sigmaFn (b * z ^ 2) = sigmaFn b * (z ^ 2 + z + 1) := by
    rw [sigmaFn_mul_of_coprime (hb_cop_z.pow_right 2), sigmaFn_prime_pow hz_pr]
    have h3 : geom z 3 = z ^ 2 + z + 1 := by simp [geom, Finset.sum_range_succ]; ring
    rw [h3]
  have hsig_z2 : sigmaFn (z ^ 2) = z ^ 2 + z + 1 := by
    rw [sigmaFn_prime_pow hz_pr]; simp [geom, Finset.sum_range_succ]; ring
  have hsigb_cop_e : (sigmaFn b).Coprime d.e := hsigb_cop_n.coprime_dvd_right he_dvd_n
  have hndvd_e2 : ¬ d.e ^ 2 ∣ sigmaFn (b * z ^ 2) := by
    rw [hsig_v]
    intro hd
    exact hz_ndvd2 ((hsigb_cop_e.pow_right 2).symm.dvd_of_dvd_mul_left hd)
  have hgcd_v : Nat.gcd (sigmaFn (b * z ^ 2)) d.n = d.e := by
    rw [hsig_v, Nat.Coprime.gcd_mul_left_cancel _ hsigb_cop_n]
    exact hz_gcd
  have hbudget40 := FirstRepairBudget.firstRepairForSeed hz_pr hz_cop
    (le_of_lt (lt_of_le_of_lt ((le_max_right j _).trans (le_max_left _ _)) hz_gt)) hbudget20
  exact ⟨z, hz_pr, lt_of_le_of_lt ((le_max_left j _).trans (le_max_left _ _)) hz_gt,
    hz_cop, lt_of_le_of_lt (le_max_right _ _) hz_gt,
    hsig_z2 ▸ hz_dvd1, hndvd_e2, hgcd_v, hz_cop_s, hbudget40⟩

private lemma seed_capture_j1 {j : ℕ} (d : SeedData j) (hj1 : j = 1)
    {z : ℕ} (hz_pr : z.Prime) (hz_cop : z.Coprime (d.n * d.sSeed))
    (hz_gt_sig : sigmaFn (d.n * FirstRepairBudget.squareMultiple d.sSeed) < z) :
    let b := FirstRepairBudget.squareMultiple d.sSeed
    targetsFn 1 d.n = ∅ ∧ targetsFn 1 (d.n * (b * z ^ 2)) = ∅ := by
  dsimp only
  let b := FirstRepairBudget.squareMultiple d.sSeed
  let v := b * z ^ 2
  obtain ⟨hn_ne, hs_ne, _, _, _, he_dvd_n, _, hn_pf, _, hfact, hs_cop_n, _, hs_pf,
    hs_fact_FAT, hs_fact_u, _⟩ := seed_basic_props d
  obtain ⟨hfe, hfQ1, hfQ2, hfA0, hfA1T⟩ := hfact
  have hb_pf : b.primeFactors = d.sSeed.primeFactors := squareMultiple_primeFactors d.sSeed
  have hb_ne : b ≠ 0 := prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hv_ne : v ≠ 0 := mul_ne_zero hb_ne (pow_ne_zero _ hz_pr.ne_zero)
  have hzn : z.Coprime d.n := (Nat.coprime_mul_iff_right.mp hz_cop).1
  have hzs : z.Coprime d.sSeed := (Nat.coprime_mul_iff_right.mp hz_cop).2
  have hb_cop_z : b.Coprime z := Nat.Coprime.prod_left fun p hp =>
    ((hzs.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm).pow_left _
  have hnb : d.n.Coprime b := Nat.Coprime.prod_right fun p hp =>
    (hs_cop_n.symm.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).pow_right _
  have hnv : d.n.Coprime v := hnb.mul_right (hzn.symm.pow_right 2)
  have hPs_odd : Odd d.Pstar :=
    d.hPstar.odd_of_ne_two (by have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega)
  have hsigA0_pos : 0 < d.sigA0 := prod_pos fun _ _ => geom_pos d.hL0.pos
  have hsigA0_lt : ∀ q ∈ d.sigA0.primeFactors, q < d.P1 := fun q hq =>
    (Nat.le_of_dvd hsigA0_pos (Nat.dvd_of_mem_primeFactors hq)).trans_lt d.hP1_sigA0
  have hsigA0_gtL0 : ∀ q ∈ d.sigA0.primeFactors, d.L0 < q := fun q hq => by
    have hqpr := Nat.prime_of_mem_primeFactors hq
    obtain ⟨p, hp0, hqp⟩ := (hqpr.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hq)
    rcases geom_prime_dvd_cases d.hL0 hqpr (d.hA0 p hp0).1.pos hqp with rfl | hdvd
    · exfalso
      have hp_lt : p < d.L0 := (d.hA0 p hp0).2.2.1.trans d.hQ0L0
      have hp2 := (d.hA0 p hp0).1.two_le
      have hnot1 : ¬ d.L0 ∣ p - 1 := fun hd => by
        have := Nat.le_of_dvd (by omega : 0 < p - 1) hd; omega
      have hdvd_pow : d.L0 ∣ p ^ d.L0 - 1 := dvd_pow_sub_one_of_dvd_geom (d.hA0 p hp0).1.pos hqp
      have hfermat : p ^ d.L0 ≡ p [MOD d.L0] := by
        have : Fact d.L0.Prime := ⟨d.hL0⟩
        have h := ZMod.pow_card (p : ZMod d.L0)
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact h)
      have hp1 : p ^ d.L0 ≡ 1 [MOD d.L0] :=
        ((Nat.modEq_iff_dvd' (one_le_pow₀ (d.hA0 p hp0).1.pos)).mpr hdvd_pow).symm
      have h1 : p ≡ 1 [MOD d.L0] := hfermat.symm.trans hp1
      exact hnot1 ((Nat.modEq_iff_dvd' (by omega)).mp h1.symm)
    · have hq2 := hqpr.two_le
      have := Nat.le_of_dvd (by omega) hdvd.2.1; omega
  have hz_gt_2me : 2 ^ d.me < z := by
    have hnb_ne : d.n * b ≠ 0 := mul_ne_zero hn_ne hb_ne
    have hmem : d.n * b ∈ (d.n * b).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hnb_ne⟩
    have hle_sig : d.n * b ≤ sigmaFn (d.n * b) := by
      unfold sigmaFn
      simpa using Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hmem
    have he_le : d.e ≤ d.n * b :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne) he_dvd_n).trans
        (Nat.le_mul_of_pos_right d.n (Nat.pos_of_ne_zero hb_ne))
    exact d.he_gt.trans_le (he_le.trans (hle_sig.trans hz_gt_sig.le))
  have hnv_pf : ∀ q ∈ (d.n * v).primeFactors, q ∈ d.A0 ∨ q ∈ d.sigA0.primeFactors ∨ 2 ^ d.me < q := by
    intro q hq
    rw [Nat.primeFactors_mul hn_ne hv_ne, Nat.primeFactors_mul hb_ne (pow_ne_zero _ hz_pr.ne_zero),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hz_pr, hb_pf, hn_pf, hs_pf] at hq
    simp only [mem_union, mem_insert, mem_singleton] at hq
    rcases hq with (rfl | rfl | rfl | h | h | h) | ((((h | h) | h) | h) | h) | rfl
    · exact Or.inr (Or.inr d.he_gt)
    · exact Or.inr (Or.inr d.hQ1_gt)
    · exact Or.inr (Or.inr d.hQ2_gt)
    · exact Or.inl h
    · exact Or.inr (Or.inr (d.hA1T_prop q (mem_union_left _ h)).2.1)
    · exact Or.inr (Or.inr (d.hA1T_prop q (mem_union_right _ h)).2.1)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (d.hw1_pf q h).1)
    · exact Or.inr (Or.inr (d.hw2_pf q h).1)
    · exact Or.inr (Or.inr (d.hsigAT_pf q h).1)
    · exact Or.inr (Or.inr (d.hu_pf q h).1)
    · exact Or.inr (Or.inr hz_gt_2me)
  have hnot_in_nv : ∀ r : ℕ, r ∈ ({2, 3, d.L0, d.P1, d.P2, d.P3, d.Pstar} : Finset ℕ) →
      r ∉ (d.n * v).primeFactors := by
    intro r hr hmem
    have hlt_2me : r < 2 ^ d.me := by
      simp only [mem_insert, mem_singleton] at hr
      have := d.hL0_5; have := d.hL0P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hnotA0 : r ∉ d.A0 := fun h => by
      have ha := (d.hA0 r h).2.1; have hb := (d.hA0 r h).2.2.1
      have := d.hQ0L0; have := d.hL0P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hnotA0s : r ∉ d.sigA0.primeFactors := fun h => by
      have ha := hsigA0_gtL0 r h; have hb := hsigA0_lt r h
      have := d.hL0_5; have := d.hL0P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hnv_pf r hmem with h | h | h
    · exact hnotA0 h
    · exact hnotA0s h
    · omega
  have hnv_empty : targetsFn 1 (d.n * v) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨hqmem, p, hpmem, _, hd, h, hh, hmod⟩ := mem_targetsFn.mp hq
    have hh1 : h = 1 := by
      have := mem_Icc.mp hh; omega
    rw [hh1, pow_one] at hmod
    have hqpr := Nat.prime_of_mem_primeFactors hqmem
    have hppr := Nat.prime_of_mem_primeFactors hpmem
    have hpmod1 : p ≡ 1 [MOD q] := Eq.trans hmod (Nat.mod_eq_of_lt hqpr.one_lt).symm
    have hqdvd_k : q ∣ (d.n * v).factorization p + 1 := by
      rw [sigmaFn_prime_pow hppr] at hd
      exact ((geom_mod_one hpmod1).dvd_iff (dvd_refl q)).mp hd
    have hp_or := (Nat.primeFactors_mul hn_ne hv_ne ▸ hpmem)
    rcases mem_union.mp hp_or with hpn | hpv
    · rw [factorization_mul_coprime_left hn_ne hv_ne hnv hpn] at hqdvd_k hd
      rw [hn_pf] at hpn; simp only [mem_insert, mem_union] at hpn
      rcases hpn with rfl | rfl | rfl | hpA0 | hpA1 | hpT
      · rw [hfe] at hqdvd_k
        have hq2 := (Nat.prime_dvd_prime_iff_eq hqpr Nat.prime_two).mp hqdvd_k
        exact hnot_in_nv 2 (by simp) (hq2 ▸ hqmem)
      · rw [hfQ1, Nat.sub_add_cancel (by have := d.hM0_2; have := d.hP1.two_le; nlinarith only [this, d.hM0_2])] at hqdvd_k
        rw [hfQ1, sigmaFn_prime_pow d.hQ1_pr,
          Nat.sub_add_cancel (by have := d.hM0_2; have := d.hP1.two_le; nlinarith only [this, d.hM0_2])] at hd
        rcases hnv_pf q hqmem with hqA0 | hqA0s | hqgt
        · exact d.hQ1_A0 q hqA0 1 le_rfl (by omega) (by rw [pow_one]; exact hmod)
        · exact d.hQ1_sigA0 q hqA0s hd
        · have hle := Nat.le_of_dvd (Nat.mul_pos (by have := d.hM0_2; omega) d.hP1.pos) hqdvd_k
          have := d.hme_M1; omega
      · rw [hfQ2, Nat.sub_add_cancel (by have := d.hP2.two_le; have := d.hP3.two_le; nlinarith only [this, d.hP2.two_le])] at hqdvd_k
        rcases hqpr.dvd_mul.mp hqdvd_k with hd2 | hd3
        · have heq := (Nat.prime_dvd_prime_iff_eq hqpr d.hP2).mp hd2
          exact hnot_in_nv d.P2 (by simp) (heq ▸ hqmem)
        · have heq := (Nat.prime_dvd_prime_iff_eq hqpr d.hP3).mp hd3
          exact hnot_in_nv d.P3 (by simp) (heq ▸ hqmem)
      · rw [hfA0 p hpA0, Nat.sub_add_cancel d.hL0.pos] at hqdvd_k
        have heq := (Nat.prime_dvd_prime_iff_eq hqpr d.hL0).mp hqdvd_k
        exact hnot_in_nv d.L0 (by simp) (heq ▸ hqmem)
      · rw [hfA1T p (mem_union_left _ hpA1), Nat.sub_add_cancel d.hP2.pos] at hqdvd_k
        have heq := (Nat.prime_dvd_prime_iff_eq hqpr d.hP2).mp hqdvd_k
        exact hnot_in_nv d.P2 (by simp) (heq ▸ hqmem)
      · rw [hfA1T p (mem_union_right _ hpT), Nat.sub_add_cancel d.hP2.pos] at hqdvd_k
        have heq := (Nat.prime_dvd_prime_iff_eq hqpr d.hP2).mp hqdvd_k
        exact hnot_in_nv d.P2 (by simp) (heq ▸ hqmem)
    · rw [Nat.mul_comm d.n v, factorization_mul_coprime_left hv_ne hn_ne hnv.symm hpv] at hqdvd_k
      have hpv' : p ∈ b.primeFactors ∨ p = z := by
        rw [Nat.primeFactors_mul hb_ne (pow_ne_zero _ hz_pr.ne_zero),
          Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hz_pr, mem_union, mem_singleton] at hpv
        exact hpv
      rcases hpv' with hpb | hpz
      · rw [factorization_mul_coprime_left hb_ne (pow_ne_zero _ hz_pr.ne_zero) (hb_cop_z.pow_right 2) hpb] at hqdvd_k
        have hps : p ∈ d.sSeed.primeFactors := hb_pf ▸ hpb
        have hpb_val := squareMultiple_factorization hps
        have hp_split : p ∈ d.Fprod.primeFactors ∪ d.sigAT.primeFactors ∨ p ∈ d.u.primeFactors := by
          rw [hs_pf] at hps
          have hFpf : d.Fprod.primeFactors = d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors := by
            dsimp [SeedData.Fprod]
            have hb1 : 0 < d.w1 := Nat.pos_of_ne_zero d.hw1_ne
            have hb2 : 0 < d.w2 := Nat.pos_of_ne_zero d.hw2_ne
            rw [Nat.primeFactors_mul (Nat.mul_pos hsigA0_pos hb1).ne' hb2.ne',
              Nat.primeFactors_mul hsigA0_pos.ne' hb1.ne']
          rw [hFpf]; simp only [mem_union] at hps ⊢; tauto
        rcases hp_split with hpFAT | hpu
        · have hv_eq : b.factorization p = d.Pstar - 1 := by
            rw [hpb_val, hs_fact_FAT p hpFAT]
            obtain ⟨k, hk⟩ := hPs_odd; omega
          rw [hv_eq, Nat.sub_add_cancel d.hPstar.pos] at hqdvd_k
          have heq := (Nat.prime_dvd_prime_iff_eq hqpr d.hPstar).mp hqdvd_k
          exact hnot_in_nv d.Pstar (by simp) (heq ▸ hqmem)
        · have hv_eq : b.factorization p = 2 := by
            rw [hpb_val, hs_fact_u p hpu]
            have hpos : 1 ≤ d.u.factorization p :=
              hppr.factorization_pos_of_dvd d.hu_ne (Nat.dvd_of_mem_primeFactors hpu)
            have hlt3 := (d.hu_pf p hpu).2.2.2.2.2.2.2.2.2.2.2
            omega
          rw [hv_eq] at hqdvd_k
          have heq := (Nat.prime_dvd_prime_iff_eq hqpr (by decide : Nat.Prime 3)).mp hqdvd_k
          exact hnot_in_nv 3 (by simp) (heq ▸ hqmem)
      · rw [hpz] at hqdvd_k
        have hz_fact : v.factorization z = 2 := by
          dsimp [v]
          rw [Nat.mul_comm b (z ^ 2),
            factorization_mul_coprime_left (pow_ne_zero _ hz_pr.ne_zero) hb_ne (hb_cop_z.symm.pow_left 2)
              (by rw [Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hz_pr]; exact mem_singleton_self z),
            hz_pr.factorization_pow, Finsupp.single_eq_same]
        rw [hz_fact] at hqdvd_k
        have heq := (Nat.prime_dvd_prime_iff_eq hqpr (by decide : Nat.Prime 3)).mp hqdvd_k
        exact hnot_in_nv 3 (by simp) (heq ▸ hqmem)
  refine ⟨?_, hnv_empty⟩
  rw [eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hqn, p, hpn, hne, hd, hh⟩ := mem_targetsFn.mp hq
  have hmem : q ∈ targetsFn 1 (d.n * v) := by
    apply mem_targetsFn.mpr
    refine ⟨by rw [Nat.primeFactors_mul hn_ne hv_ne]; exact mem_union_left _ hqn,
      p, by rw [Nat.primeFactors_mul hn_ne hv_ne]; exact mem_union_left _ hpn, hne, ?_, hh⟩
    rwa [factorization_mul_coprime_left hn_ne hv_ne hnv hpn]
  rw [hnv_empty] at hmem
  exact notMem_empty q hmem

private lemma seed_capture_ge2 {j : ℕ} (d : SeedData j) (hj2 : 2 ≤ j)
    {z : ℕ} (hz_pr : z.Prime) (hz_cop : z.Coprime (d.n * d.sSeed))
    (hz_gt_sig : sigmaFn (d.n * FirstRepairBudget.squareMultiple d.sSeed) < z)
    (hz_gcd : Nat.gcd (sigmaFn (FirstRepairBudget.squareMultiple d.sSeed * z ^ 2)) d.n = d.e)
    (hz_cop_s : (z ^ 2 + z + 1).Coprime d.sSeed) :
    let b := FirstRepairBudget.squareMultiple d.sSeed
    let v := b * z ^ 2
    2 * (j + 1) * ((targetsFn j d.n).card + 1) ≤ d.n.primeFactors.card ∧
    (targetsFn j (d.n * v)).card ≤ 2 * (targetsFn j d.n).card + 1 := by
  dsimp only
  let b := FirstRepairBudget.squareMultiple d.sSeed
  let v := b * z ^ 2
  obtain ⟨hn_ne, hs_ne, _, _, _, _, _, hn_pf, hn_card, hfact, hs_cop_n, _, hs_pf,
    hs_fact_FAT, hs_fact_u, _⟩ := seed_basic_props d
  obtain ⟨hfe, hfQ1, hfQ2, hfA0, hfA1T⟩ := hfact
  have hb_pf : b.primeFactors = d.sSeed.primeFactors := squareMultiple_primeFactors d.sSeed
  have hb_ne : b ≠ 0 := prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hv_ne : v ≠ 0 := mul_ne_zero hb_ne (pow_ne_zero _ hz_pr.ne_zero)
  have hzn : z.Coprime d.n := (Nat.coprime_mul_iff_right.mp hz_cop).1
  have hzs : z.Coprime d.sSeed := (Nat.coprime_mul_iff_right.mp hz_cop).2
  have hb_cop_z : b.Coprime z := Nat.Coprime.prod_left fun p hp =>
    ((hzs.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm).pow_left _
  have hnb : d.n.Coprime b := Nat.Coprime.prod_right fun p hp =>
    (hs_cop_n.symm.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).pow_right _
  have hnv : d.n.Coprime v := hnb.mul_right (hzn.symm.pow_right 2)
  have hPs_odd : Odd d.Pstar :=
    d.hPstar.odd_of_ne_two (by have := d.h5P1; have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; omega)
  have hsigA0_pos : 0 < d.sigA0 := prod_pos fun _ _ => geom_pos d.hL0.pos
  have hsigAT_pos : 0 < d.sigAT := prod_pos fun _ _ => geom_pos d.hP2.pos
  have hj_lt_P1 : j < d.P1 := by have := d.hQ0_gt; have := d.hQ0L0; have := d.hL0P1; omega
  have hj_lt_P2 : j < d.P2 := hj_lt_P1.trans d.hP1P2
  have hj_lt_P3 : j < d.P3 := hj_lt_P2.trans d.hP2P3
  have hj_lt_Ps : j < d.Pstar := hj_lt_P3.trans d.hP3Ps
  have htargets_n : targetsFn j d.n = d.T ∪ {d.Q2} := by
    ext q
    rw [mem_targetsFn]
    constructor
    · rintro ⟨hqn, p, hpn, hne, hd, h, hh, hmod⟩
      have hh1 := (mem_Icc.mp hh).1
      have hh2 := (mem_Icc.mp hh).2
      have hqpr := Nat.prime_of_mem_primeFactors hqn
      rw [hn_pf] at hpn; simp only [mem_insert, mem_union] at hpn
      rcases hpn with rfl | rfl | rfl | hpA0 | hpA1 | hpT
      · rw [hfe, pow_one, ← pow_one d.e, sigmaFn_prime_pow d.he_pr] at hd
        have he1 : geom d.e 2 = d.e + 1 := by simp [geom, Finset.sum_range_succ]; ring
        rw [he1] at hd
        rw [hn_pf] at hqn; simp only [mem_insert, mem_union] at hqn
        rcases hqn with h | h | h | h | h | h
        · exact absurd h.symm hne
        · exact absurd hd (d.he_ndiv q (mem_union_left _ (mem_union_right _ (by rw [h]; exact mem_singleton_self _))))
        · exact mem_union_right _ (mem_singleton.mpr h)
        · exact absurd hd (d.he_ndiv q (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
        · exact absurd hd (d.he_ndiv q (mem_union_left _ (mem_union_left _ (mem_union_right _ h))))
        · exact mem_union_left _ h
      · rw [hfQ1, sigmaFn_prime_pow d.hQ1_pr,
          Nat.sub_add_cancel (by have := d.hM0_2; have := d.hP1.two_le; nlinarith only [this, d.hM0_2]),
          ← d.hQ1_eq] at hd
        have hq_not_w1 : ¬ q ∣ d.w1 := fun hqw => by
          have hmem_s : q ∈ d.sSeed.primeFactors := by
            rw [hs_pf]; exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
              (Nat.mem_primeFactors.mpr ⟨hqpr, hqw, d.hw1_ne⟩))))
          exact hqpr.not_dvd_one (hs_cop_n ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hmem_s)
            (Nat.dvd_of_mem_primeFactors hqn))
        have hd12 : q ∣ (∏ x ∈ d.A0, x ^ (d.L0 - 1)) * (∏ x ∈ d.A1, x ^ (d.P2 - 1)) :=
          (hqpr.dvd_mul.mp hd).resolve_right hq_not_w1
        rcases hqpr.dvd_mul.mp hd12 with hdA0 | hdA1
        · obtain ⟨x, hx0, hqx⟩ := (hqpr.prime.dvd_finsetProd_iff _).mp hdA0
          have heq := (Nat.prime_dvd_prime_iff_eq hqpr (d.hA0 x hx0).1).mp (hqpr.dvd_of_dvd_pow hqx)
          exact absurd hmod (d.hQ1_A0 q (heq ▸ hx0) h hh1 hh2)
        · obtain ⟨x, hx1, hqx⟩ := (hqpr.prime.dvd_finsetProd_iff _).mp hdA1
          have heq := (Nat.prime_dvd_prime_iff_eq hqpr (d.hA1T_prop x (mem_union_left _ hx1)).1).mp
            (hqpr.dvd_of_dvd_pow hqx)
          exact absurd hmod (d.hQ1_A1 q (heq ▸ hx1) h hh1 (hh2.trans_lt hj_lt_P1))
      · rw [hfQ2, sigmaFn_prime_pow d.hQ2_pr,
          Nat.sub_add_cancel (by have := d.hP2.two_le; have := d.hP3.two_le; nlinarith only [this, d.hP2.two_le]),
          ← d.hQ2_eq] at hd
        have hq_not_w2 : ¬ q ∣ d.w2 := fun hqw => by
          have hmem_s : q ∈ d.sSeed.primeFactors := by
            rw [hs_pf]; exact mem_union_left _ (mem_union_left _ (mem_union_right _
              (Nat.mem_primeFactors.mpr ⟨hqpr, hqw, d.hw2_ne⟩)))
          exact hqpr.not_dvd_one (hs_cop_n ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hmem_s)
            (Nat.dvd_of_mem_primeFactors hqn))
        have hq_not_AT : ¬ q ∣ ∏ r ∈ d.sigAT.primeFactors, r ^ (d.Pstar - 1 - d.sigAT.factorization r) := fun hdAT => by
          obtain ⟨r, hrAT, hqr⟩ := (hqpr.prime.dvd_finsetProd_iff _).mp hdAT
          have heq := (Nat.prime_dvd_prime_iff_eq hqpr (Nat.prime_of_mem_primeFactors hrAT)).mp
            (hqpr.dvd_of_dvd_pow hqr)
          have hmem_s : q ∈ d.sSeed.primeFactors := by
            rw [hs_pf]; exact mem_union_left _ (mem_union_right _ (heq ▸ hrAT))
          exact hqpr.not_dvd_one (hs_cop_n ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hmem_s)
            (Nat.dvd_of_mem_primeFactors hqn))
        have hdQ1 : q ∣ d.Q1 ^ (d.M0 * d.P1 - 1) :=
          (hqpr.dvd_mul.mp ((hqpr.dvd_mul.mp hd).resolve_right hq_not_w2)).resolve_right hq_not_AT
        have heq := (Nat.prime_dvd_prime_iff_eq hqpr d.hQ1_pr).mp (hqpr.dvd_of_dvd_pow hdQ1)
        rw [heq] at hmod
        exact absurd hmod (d.hQ2_Q1_ord h hh1 (hh2.trans_lt hj_lt_P3))
      · rw [hfA0 p hpA0, sigmaFn_prime_pow (d.hA0 p hpA0).1, Nat.sub_add_cancel d.hL0.pos] at hd
        have hq_sA0 : q ∈ d.sigA0.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hqpr, hd.trans (dvd_prod_of_mem (fun x => geom x d.L0) hpA0), hsigA0_pos.ne'⟩
        have hmem_s : q ∈ d.sSeed.primeFactors := by
          rw [hs_pf]; exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hq_sA0)))
        exact absurd (hs_cop_n ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hmem_s)
          (Nat.dvd_of_mem_primeFactors hqn)) hqpr.not_dvd_one
      · rw [hfA1T p (mem_union_left _ hpA1), sigmaFn_prime_pow (d.hA1T_prop p (mem_union_left _ hpA1)).1,
          Nat.sub_add_cancel d.hP2.pos] at hd
        have hq_sAT : q ∈ d.sigAT.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hqpr, hd.trans (dvd_prod_of_mem (fun x => geom x d.P2) (mem_union_left _ hpA1)), hsigAT_pos.ne'⟩
        have hmem_s : q ∈ d.sSeed.primeFactors := by
          rw [hs_pf]; exact mem_union_left _ (mem_union_right _ hq_sAT)
        exact absurd (hs_cop_n ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hmem_s)
          (Nat.dvd_of_mem_primeFactors hqn)) hqpr.not_dvd_one
      · rw [hfA1T p (mem_union_right _ hpT), sigmaFn_prime_pow (d.hA1T_prop p (mem_union_right _ hpT)).1,
          Nat.sub_add_cancel d.hP2.pos] at hd
        have hq_sAT : q ∈ d.sigAT.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hqpr, hd.trans (dvd_prod_of_mem (fun x => geom x d.P2) (mem_union_right _ hpT)), hsigAT_pos.ne'⟩
        have hmem_s : q ∈ d.sSeed.primeFactors := by
          rw [hs_pf]; exact mem_union_left _ (mem_union_right _ hq_sAT)
        exact absurd (hs_cop_n ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hmem_s)
          (Nat.dvd_of_mem_primeFactors hqn)) hqpr.not_dvd_one
    · intro hq
      have hqn : q ∈ d.n.primeFactors := by
        rw [hn_pf]
        rcases mem_union.mp hq with hT | hQ2
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_union_right _ hT))))
        · rw [mem_singleton.mp hQ2]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      have he_mem : d.e ∈ d.n.primeFactors := by rw [hn_pf]; exact mem_insert_self _ _
      have he_ne : d.e ≠ q := fun heq => by
        rw [← heq] at hq
        rcases mem_union.mp hq with hT | hQ2
        · exact d.he_not.2.2.1 hT
        · exact d.he_not.2.2.2.2.2.2.2.1 (mem_singleton.mp hQ2)
      refine ⟨hqn, d.e, he_mem, he_ne, ?_, 2, mem_Icc.mpr ⟨by decide, hj2⟩, (d.he_divTQ2 q hq).2⟩
      rw [hfe, pow_one, ← pow_one d.e, sigmaFn_prime_pow d.he_pr]
      have he1 : geom d.e 2 = d.e + 1 := by simp [geom, Finset.sum_range_succ]; ring
      rw [he1]
      exact (d.he_divTQ2 q hq).1
  have hcapt_n : (targetsFn j d.n).card = d.C + 1 := by
    rw [htargets_n, card_union_of_disjoint (disjoint_singleton_right.mpr d.hQ2_not.2.2.1),
      d.hT_card, card_singleton]
  refine ⟨?_, ?_⟩
  · rw [hcapt_n, hn_card, d.hA1_card, d.hT_card, d.hRmul_eq]
    have hA0c := d.hA0_card
    nlinarith only [hA0c]
  · have htrans := targets_transfer_subset (j := j) hn_ne hb_ne hz_pr hnb hzn.symm hb_cop_z
      d.he_pr hz_gcd hz_gt_sig
    let E := d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors ∪ d.u.primeFactors ∪
      (d.sigAT.primeFactors.filter fun q => hasHit3 d.u q = true)
    have hsub_E : b.primeFactors ∩ targetsFn j (d.n * v) ⊆ E := by
      intro q hq
      obtain ⟨hqb, hqt⟩ := mem_inter.mp hq
      have hqs : q ∈ d.sSeed.primeFactors := hb_pf ▸ hqb
      rw [hs_pf] at hqs
      simp only [mem_union] at hqs
      rcases hqs with (((h | h) | h) | hqAT) | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · refine mem_union_right _ (mem_filter.mpr ⟨hqAT, ?_⟩)
        obtain ⟨_, p, hpmem, _, hd, h, hh, hmod⟩ := mem_targetsFn.mp hqt
        have hh1 := (mem_Icc.mp hh).1
        have hh2 := (mem_Icc.mp hh).2
        have hqpr := Nat.prime_of_mem_primeFactors hqAT
        have hppr := Nat.prime_of_mem_primeFactors hpmem
        have hqgt : 2 ^ d.me < q := (d.hsigAT_pf q hqAT).1
        rw [Nat.primeFactors_mul hn_ne hv_ne, mem_union] at hpmem
        rcases hpmem with hpn | hpv
        · rw [factorization_mul_coprime_left hn_ne hv_ne hnv hpn] at hd
          rw [hn_pf] at hpn; simp only [mem_insert, mem_union] at hpn
          rcases hpn with rfl | rfl | rfl | hpA0 | hpA1 | hpT
          · rw [hfe, pow_one, ← pow_one d.e, sigmaFn_prime_pow d.he_pr] at hd
            have he1 : geom d.e 2 = d.e + 1 := by simp [geom, Finset.sum_range_succ]; ring
            rw [he1] at hd
            exact absurd hd (d.he_ndiv q (mem_union_right _ hqAT))
          · rw [hfQ1, sigmaFn_prime_pow d.hQ1_pr,
              Nat.sub_add_cancel (by have := d.hM0_2; have := d.hP1.two_le; nlinarith only [this, d.hM0_2])] at hd
            exact absurd hd (d.hQ1_sigAT q hqAT)
          · exact absurd hmod (d.hQ2_AT_ord q hqAT h hh1 (hh2.trans_lt hj_lt_P2))
          · rw [hfA0 p hpA0, sigmaFn_prime_pow (d.hA0 p hpA0).1, Nat.sub_add_cancel d.hL0.pos] at hd
            have hle : q ≤ d.sigA0 := (Nat.le_of_dvd (geom_pos d.hL0.pos) hd).trans
              (Nat.le_of_dvd hsigA0_pos (dvd_prod_of_mem (fun x => geom x d.L0) hpA0))
            have hs0 : d.sigA0 < d.P1 := d.hP1_sigA0
            have := d.hP1P2; have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps
            omega
          · rw [hfA1T p (mem_union_left _ hpA1), sigmaFn_prime_pow hppr, Nat.sub_add_cancel d.hP2.pos] at hd
            have hqne : q ≠ d.P2 := by
              have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
            exact absurd hmod (geom_prime_no_short_order d.hP2 hqpr hppr.pos hj_lt_P2 hqne hd h hh)
          · rw [hfA1T p (mem_union_right _ hpT), sigmaFn_prime_pow hppr, Nat.sub_add_cancel d.hP2.pos] at hd
            have hqne : q ≠ d.P2 := by
              have := d.hP2P3; have := d.hP3Ps; have := d.hme_Ps; omega
            exact absurd hmod (geom_prime_no_short_order d.hP2 hqpr hppr.pos hj_lt_P2 hqne hd h hh)
        · rw [Nat.mul_comm d.n v, factorization_mul_coprime_left hv_ne hn_ne hnv.symm hpv] at hd
          rw [Nat.primeFactors_mul hb_ne (pow_ne_zero _ hz_pr.ne_zero),
            Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hz_pr, mem_union, mem_singleton] at hpv
          rcases hpv with hpb | hpz
          · rw [factorization_mul_coprime_left hb_ne (pow_ne_zero _ hz_pr.ne_zero)
              (hb_cop_z.pow_right 2) hpb] at hd
            have hps : p ∈ d.sSeed.primeFactors := hb_pf ▸ hpb
            have hpb_val := squareMultiple_factorization hps
            have hp_split : p ∈ d.Fprod.primeFactors ∪ d.sigAT.primeFactors ∨ p ∈ d.u.primeFactors := by
              rw [hs_pf] at hps
              have hFpf : d.Fprod.primeFactors = d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors := by
                dsimp [SeedData.Fprod]
                have hb1 : 0 < d.w1 := Nat.pos_of_ne_zero d.hw1_ne
                have hb2 : 0 < d.w2 := Nat.pos_of_ne_zero d.hw2_ne
                rw [Nat.primeFactors_mul (Nat.mul_pos hsigA0_pos hb1).ne' hb2.ne',
                  Nat.primeFactors_mul hsigA0_pos.ne' hb1.ne']
              rw [hFpf]; simp only [mem_union] at hps ⊢; tauto
            rcases hp_split with hpFAT | hpu
            · have hv_eq : b.factorization p = d.Pstar - 1 := by
                rw [hpb_val, hs_fact_FAT p hpFAT]
                obtain ⟨k, hk⟩ := hPs_odd; omega
              rw [hv_eq, sigmaFn_prime_pow hppr, Nat.sub_add_cancel d.hPstar.pos] at hd
              have hqne : q ≠ d.Pstar := by have := d.hme_Ps; omega
              exact absurd hmod (geom_prime_no_short_order d.hPstar hqpr hppr.pos hj_lt_Ps hqne hd h hh)
            · have hv_eq : b.factorization p = 2 := by
                rw [hpb_val, hs_fact_u p hpu]
                have hpos : 1 ≤ d.u.factorization p :=
                  hppr.factorization_pos_of_dvd d.hu_ne (Nat.dvd_of_mem_primeFactors hpu)
                have hlt3 := (d.hu_pf p hpu).2.2.2.2.2.2.2.2.2.2.2
                omega
              rw [hv_eq, sigmaFn_prime_pow hppr] at hd
              exact hasHit3_eq_true.mpr ⟨p, hpu, hd⟩
          · rw [hpz] at hd
            have hz_fact : v.factorization z = 2 := by
              dsimp [v]
              rw [Nat.mul_comm b (z ^ 2),
                factorization_mul_coprime_left (pow_ne_zero _ hz_pr.ne_zero) hb_ne (hb_cop_z.symm.pow_left 2)
                  (by rw [Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hz_pr]; exact mem_singleton_self z),
                hz_pr.factorization_pow, Finsupp.single_eq_same]
            rw [hz_fact, sigmaFn_prime_pow hz_pr] at hd
            have hgeom3 : geom z 3 = z ^ 2 + z + 1 := by simp [geom, Finset.sum_range_succ]; ring
            rw [hgeom3] at hd
            have hq_s : q ∣ d.sSeed := Nat.dvd_of_mem_primeFactors (hb_pf ▸ hqb)
            exact absurd (hz_cop_s ▸ Nat.dvd_gcd hd hq_s) hqpr.not_dvd_one
      · exact mem_union_left _ (mem_union_right _ h)
    have hE_card : E.card ≤ d.C + 1 := by
      have hcard_le : (E.card : ℝ) ≤
          (d.sigA0.primeFactors.card : ℝ) + (d.w1.primeFactors.card : ℝ) +
          (d.w2.primeFactors.card : ℝ) +
          ((d.u.primeFactors.card : ℝ) +
            ((d.sigAT.primeFactors.filter fun q => hasHit3 d.u q = true).card : ℝ)) := by
        dsimp [E]
        have u1 := card_union_le
          (d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors ∪ d.u.primeFactors)
          (d.sigAT.primeFactors.filter fun q => hasHit3 d.u q = true)
        have u2 := card_union_le
          (d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors) d.u.primeFactors
        have u3 := card_union_le (d.sigA0.primeFactors ∪ d.w1.primeFactors) d.w2.primeFactors
        have u4 := card_union_le d.sigA0.primeFactors d.w1.primeFactors
        have hnat : (d.sigA0.primeFactors ∪ d.w1.primeFactors ∪ d.w2.primeFactors ∪ d.u.primeFactors ∪
            (d.sigAT.primeFactors.filter fun q => hasHit3 d.u q = true)).card ≤
            d.sigA0.primeFactors.card + d.w1.primeFactors.card + d.w2.primeFactors.card +
            (d.u.primeFactors.card +
              (d.sigAT.primeFactors.filter fun q => hasHit3 d.u q = true).card) := by omega
        exact_mod_cast hnat
      have hC_nn : (0 : ℝ) ≤ (d.C : ℝ) := Nat.cast_nonneg _
      have hsA0c : (d.sigA0.primeFactors.card : ℝ) ≤ (d.C : ℝ) / 16 := d.hsigA0_card
      have huhit : (d.u.primeFactors.card : ℝ) +
          ((d.sigAT.primeFactors.filter fun q => hasHit3 d.u q = true).card : ℝ) ≤ (d.C : ℝ) / 2 :=
        d.hu_hit_card
      have hR : (E.card : ℝ) ≤ (d.C : ℝ) + 1 := by
        linarith only [hcard_le, hsA0c, d.hw1_card, d.hw2_card, huhit, hC_nn]
      exact_mod_cast hR
    have htrans' : targetsFn j (d.n * v) ⊆
        insert d.e (targetsFn j d.n ∪ (b.primeFactors ∩ targetsFn j (d.n * v))) := htrans
    have hcard_trans : (targetsFn j (d.n * v)).card ≤
        1 + (targetsFn j d.n).card + (b.primeFactors ∩ targetsFn j (d.n * v)).card := by
      have h1 := card_le_card htrans'
      have h2 := card_insert_le d.e (targetsFn j d.n ∪ (b.primeFactors ∩ targetsFn j (d.n * v)))
      have h3 := card_union_le (targetsFn j d.n) (b.primeFactors ∩ targetsFn j (d.n * v))
      omega
    have h4 := card_le_card hsub_E
    change (targetsFn j (d.n * v)).card ≤ 2 * (targetsFn j d.n).card + 1
    rw [hcapt_n] at hcard_trans ⊢
    omega

theorem core_of_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ j : ℕ, 0 < j → ∃ n r s : ℕ,
      (j < n ∧ Odd n ∧ (∃ e a s0 : ℕ, e.Prime ∧ Nat.mod e 4 = 1 ∧ e.Coprime s0 ∧ n = e ^ (4 * a + 1) * s0 ^ 2) ∧
      r.Prime ∧ j < r ∧ r ∣ n ∧ n ∣ r * sigmaFn n ∧ ¬ n ∣ sigmaFn n ∧
      n < sigmaFn n ∧ sigmaFn n < 2 * n ∧ j * (2 * n - sigmaFn n) < n ∧
      2 * (j + 1) * ((targetsFn j n).card + 1) ≤ n.primeFactors.card) ∧
      s.Coprime n ∧ sigmaFn n = 2 * (n / r) * s ∧
      (∀ q ∈ s.primeFactors, j < q) ∧
      20 * j * sigmaFn (FirstRepairBudget.squareMultiple s) * s +
        s * FirstRepairBudget.squareMultiple s ≤
        20 * j * r * FirstRepairBudget.squareMultiple s ∧
      ∃ z : ℕ, z.Prime ∧ j < z ∧ Nat.Coprime z (n * s) ∧
        let b := FirstRepairBudget.squareMultiple s
        let v := b * z ^ 2
        r ∣ sigmaFn (z ^ 2) ∧ ¬ r ^ 2 ∣ sigmaFn v ∧ Nat.gcd (sigmaFn v) n = r ∧
          40 * j * sigmaFn v * s + s * v ≤ 40 * j * r * v ∧
          (targetsFn j (n * v)).card ≤ 2 * (targetsFn j n).card + 1 := by
  obtain ⟨C_grh, hC, hG⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  intro j hj
  obtain ⟨d⟩ := build_seed_data hC hG hj
  obtain ⟨_, _, hn_odd, hj_lt_n, hj_lt_e, he_dvd_n, ⟨s0, hs0_cop, hs0_eq⟩, _, hn_card, _,
    hs_cop_n, hs_gt_j, _, _, _, hsigma_n⟩ := seed_basic_props d
  obtain ⟨hn_dvd_esig, hnot_dvd, hn_lt_sig, hsig_lt_2n, hdef, hbudget20⟩ :=
    seed_abundancy_and_budget d
  obtain ⟨z, hz_pr, hj_lt_z, hz_cop, hz_gt_sig, hz_dvd1, hz_ndvd2, hz_gcd, hz_cop_s, hbudget40⟩ :=
    seed_repair_prime d
  have hcapt : 2 * (j + 1) * ((targetsFn j d.n).card + 1) ≤ d.n.primeFactors.card ∧
      (targetsFn j (d.n * (FirstRepairBudget.squareMultiple d.sSeed * z ^ 2))).card ≤
        2 * (targetsFn j d.n).card + 1 := by
    by_cases hj1 : j = 1
    · obtain ⟨h1, h2⟩ := seed_capture_j1 d hj1 hz_pr hz_cop hz_gt_sig
      subst hj1
      rw [h1, h2, card_empty, hn_card]
      have hA0c := d.hA0_card
      omega
    · exact seed_capture_ge2 d (by omega) hz_pr hz_cop hz_gt_sig hz_gcd hz_cop_s
  refine ⟨d.n, d.e, d.sSeed,
    ⟨hj_lt_n, hn_odd, ⟨d.e, 0, s0, d.he_pr, d.he4, hs0_cop, hs0_eq⟩,
      d.he_pr, hj_lt_e, he_dvd_n, hn_dvd_esig, hnot_dvd, hn_lt_sig, hsig_lt_2n, hdef, hcapt.1⟩,
    hs_cop_n, hsigma_n, hs_gt_j, hbudget20,
    z, hz_pr, hj_lt_z, hz_cop, hz_dvd1, hz_ndvd2, hz_gcd, hbudget40, hcapt.2⟩

end RepairShortBudget.Main

theorem Conjectures.OddPerfect.RedARepairShortOrderBudget : (by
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
      20 * j * sigma (squareMultiple s) * s + s * squareMultiple s ≤ 20 * j * r * squareMultiple s ∧
      ∃ z : ℕ, z.Prime ∧ j < z ∧ Nat.Coprime z (n*s) ∧
        let b := squareMultiple s
        let v := b*z^2
        r ∣ sigma (z^2) ∧ ¬ r^2 ∣ sigma v ∧ Nat.gcd (sigma v) n = r ∧
          40*j*sigma v*s + s*v ≤ 40*j*r*v ∧
          captured j (n*v) ≤ 2*captured j n + 1) :=
  RepairShortBudget.Main.core_of_grh LFunction_eq_zero_re
