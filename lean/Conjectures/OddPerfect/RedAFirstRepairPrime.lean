import Conjectures.OddPerfect.RedASquareBudgetRoom

namespace FirstRepairBudget

theorem budgetTransfer {j b B r s z : ℕ} (hb : 1 ≤ b) (hz : 1 ≤ z)
    (hsize : 80*j*B ≤ z)
    (hbudget : 20*j*B*s + s*b ≤ 20*j*r*b) :
    40*j*(B*(z^2+z+1))*s + s*(b*z^2) ≤ 40*j*r*(b*z^2) := by
  have hlinear : z+1 ≤ 2*z := by omega
  have herr : 40*j*B*(z+1) ≤ b*z^2 := calc
    _ ≤ 40*j*B*(2*z) := Nat.mul_le_mul_left _ hlinear
    _ = (80*j*B)*z := by ring
    _ ≤ z*z := Nat.mul_le_mul_right _ hsize
    _ = 1*z^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hb
  calc
    _ = (2*z^2)*(20*j*B*s) + (40*j*B*(z+1))*s + s*(b*z^2) := by ring
    _ ≤ (2*z^2)*(20*j*B*s) + (b*z^2)*s + s*(b*z^2) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ herr) _) _
    _ = (2*z^2)*(20*j*B*s + s*b) := by ring
    _ ≤ (2*z^2)*(20*j*r*b) := Nat.mul_le_mul_left _ hbudget
    _ = _ := by ring

theorem sigmaSquareRepair {b z : ℕ} (hz : z.Prime) (hc : b.Coprime z) :
    (b*z^2).divisors.sum id = (b.divisors.sum id)*(z^2+z+1) := by
  change (∑ d ∈ (b*z^2).divisors, d) = (∑ d ∈ b.divisors, d)*(z^2+z+1)
  rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2),
    ArithmeticFunction.sigma_one_apply_prime_pow hz]
  congr 1
  simp [Finset.sum_range_succ]
  ring

theorem firstRepairBudget {j b r s z : ℕ} (hb : 1 ≤ b) (hz : z.Prime) (hc : b.Coprime z)
    (hsize : 80*j*(b.divisors.sum id) ≤ z)
    (hbudget : 20*j*(b.divisors.sum id)*s + s*b ≤ 20*j*r*b) :
    40*j*((b*z^2).divisors.sum id)*s + s*(b*z^2) ≤ 40*j*r*(b*z^2) := by
  rw [sigmaSquareRepair hz hc]
  exact budgetTransfer hb hz.one_lt.le hsize hbudget

def squareMultiple (s : ℕ) : ℕ :=
  ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2))

theorem firstRepairForSeed {j n r s z : ℕ} (hz : z.Prime) (hc : z.Coprime (n*s))
    (hsize : 80*j*((squareMultiple s).divisors.sum id) ≤ z)
    (hbudget : 20*j*((squareMultiple s).divisors.sum id)*s + s*squareMultiple s ≤
      20*j*r*squareMultiple s) :
    40*j*((squareMultiple s*z^2).divisors.sum id)*s + s*(squareMultiple s*z^2) ≤
      40*j*r*(squareMultiple s*z^2) := by
  have hs : z.Coprime s := (Nat.coprime_mul_iff_right.mp hc).2
  have hpos : 0 < squareMultiple s :=
    Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  have hc' : (squareMultiple s).Coprime z := by
    apply Nat.Coprime.prod_left
    intro p hp
    exact ((hs.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm).pow_left _
  exact firstRepairBudget hpos hz hc' hsize hbudget

end FirstRepairBudget

namespace FirstRepairCRT

private theorem predecessorCoprime {m : ℕ} (hm : 0 < m) : (m-1).Coprime m := by
  apply Nat.dvd_one.mp
  have h := Nat.dvd_sub (Nat.gcd_dvd_right (m-1) m) (Nat.gcd_dvd_left (m-1) m)
  rwa [show m - (m-1) = 1 by omega] at h

theorem exists_repair_prime {n r u s : ℕ} (K : ℕ) (hn : n ≠ 0) (hs : 0 < s)
    (hr : r.Prime) (hrn : r ∣ n) (hu : u.Coprime (r^2))
    (h1 : r ∣ u^2+u+1) (h2 : ¬r^2 ∣ u^2+u+1) :
    ∃ z : ℕ, z.Prime ∧ K < z ∧ z.Coprime (n*s) ∧
      r ∣ z^2+z+1 ∧ ¬r^2 ∣ z^2+z+1 ∧ Nat.gcd (z^2+z+1) n = r := by
  let m := n / r^(n.factorization r)
  have hm : 0 < m := Nat.ordCompl_pos r hn
  have hrm : (r^2).Coprime m := (Nat.coprime_ordCompl hr hn).pow_left 2
  obtain ⟨a, har, ham⟩ := Nat.chineseRemainder hrm u (m-1)
  have ha : a.Coprime (r^2*m) := Nat.coprime_mul_iff_right.mpr ⟨har.gcd_eq.trans hu,
    ham.gcd_eq.trans (predecessorCoprime hm)⟩
  obtain ⟨z, hzgt, hz, hza⟩ := Nat.forall_exists_prime_gt_and_modEq (max K (n*s))
    (Nat.mul_ne_zero (pow_ne_zero _ hr.ne_zero) hm.ne') ha
  have hzr := (hza.of_dvd (dvd_mul_right _ _)).trans har
  have hzm := (hza.of_dvd (dvd_mul_left _ _)).trans ham
  have hzposit : 0 < n*s := Nat.mul_pos (Nat.pos_of_ne_zero hn) hs
  have hzc : z.Coprime (n*s) := hz.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt (lt_of_le_of_lt (le_max_right K _) hzgt)) (Nat.le_of_dvd hzposit hd)
  have hpoly := ((hzr.pow 2).add hzr).add_right 1
  have hz1 := (hpoly.dvd_iff (show r ∣ r^2 by simp)).mpr h1
  have hz2 := fun h => h2 ((hpoly.dvd_iff (dvd_refl _)).mp h)
  refine ⟨z, hz, lt_of_le_of_lt (le_max_left _ _) hzgt, hzc, hz1, hz2, ?_⟩
  have hzero : z+1 ≡ 0 [MOD m] := (hzm.add_right 1).trans (by
    rw [show m-1+1 = m by omega]
    exact (dvd_refl m).modEq_zero_nat)
  have hpmod : z^2+z+1 ≡ 1 [MOD m] := by
    rw [show z^2+z+1 = z*(z+1)+1 by ring]
    simpa using (hzero.mul_left z).add_right 1
  have hcop : m.Coprime (z^2+z+1) :=
    (show (z^2+z+1).Coprime m from hpmod.gcd_eq.trans (Nat.gcd_one_left _)).symm
  let g := Nat.gcd (z^2+z+1) n
  have hgr : g ∣ r^(n.factorization r) := by
    have he : r^(n.factorization r)*m = n := Nat.ordProj_mul_ordCompl_eq_self n r
    change Nat.gcd (z^2+z+1) n ∣ _
    nth_rw 1 [← he]
    rw [hcop.gcd_mul_right_cancel_right]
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
    exact (pow_dvd_pow r hkge).trans (hk ▸ Nat.gcd_dvd_left (z^2+z+1) n)
  change g = r
  rw [hk, show k = 1 by omega, pow_one]

end FirstRepairCRT

namespace FirstRepairRootLift

private theorem residueCoprime {r u : ℕ} (hr : r.Prime) (h : r ∣ u ^ 2 + u + 1) :
    u.Coprime (r ^ 2) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hr.coprime_iff_not_dvd.mpr
  intro hu
  have hsum : r ∣ u ^ 2 + u := dvd_add (hu.trans (dvd_pow_self u (by decide : 2 ≠ 0))) hu
  exact hr.not_dvd_one ((Nat.dvd_add_right hsum).mp h)

theorem existsExactResidue {r : ℕ} (hr : r.Prime) (hclass : r = 3 ∨ r % 3 = 1) :
    ∃ u : ℕ, u.Coprime (r ^ 2) ∧ r ∣ u ^ 2 + u + 1 ∧ ¬ r ^ 2 ∣ u ^ 2 + u + 1 := by
  rcases hclass with rfl | hc
  · exact ⟨1, by decide, by decide, by decide⟩
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod r)ˣ)
  have hg' : orderOf g = r - 1 := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using hg
  have hr2 := hr.two_le
  have hg0 : orderOf g ≠ 0 := by omega
  have hd : 3 ∣ orderOf g := by omega
  let a : (ZMod r)ˣ := g ^ (orderOf g / 3)
  have ha : orderOf a = 3 := orderOf_pow_orderOf_div hg0 hd
  let x : ZMod r := a
  have hx : orderOf x = 3 := orderOf_units.trans ha
  have hcube : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hx
    contradiction
  have hf : x ^ 2 + x + 1 = 0 := by
    have hprod : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hcube
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hx1)
  let t := x.val
  have hft : r ∣ t ^ 2 + t + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, t, ZMod.natCast_zmod_val] using hf
  by_cases hbad : r ^ 2 ∣ t ^ 2 + t + 1
  · have hder : ¬ r ∣ 2 * t + 1 := by
      intro he
      have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr he
      have hd' : 2*x + 1 = 0 := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, t,
          ZMod.natCast_zmod_val] using hzero
      have h3 : (3 : ZMod r) = 0 := by linear_combination 4*hf - (2*x+1)*hd'
      have hr3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h3
      have := Nat.le_of_dvd (by decide : 0 < 3) hr3
      omega
    have hid : (t+r)^2 + (t+r) + 1 = (t^2+t+1) + r*(2*t+1) + r^2 := by ring
    have hgood : r ∣ (t+r)^2 + (t+r) + 1 := by
      rw [hid]
      exact dvd_add (dvd_add hft (dvd_mul_right _ _)) (dvd_pow_self _ (by decide))
    refine ⟨t+r, residueCoprime hr hgood, hgood, ?_⟩
    intro hh
    rw [hid] at hh
    have h1 := (Nat.dvd_add_left (dvd_refl (r^2))).mp hh
    have h2 := (Nat.dvd_add_right hbad).mp h1
    rw [pow_two] at h2
    exact hder (Nat.dvd_of_mul_dvd_mul_left hr.pos h2)
  · exact ⟨t, residueCoprime hr hft, hft, hbad⟩

end FirstRepairRootLift

namespace FirstRepairCriterion

def sig (n : ℕ) := n.divisors.sum id

def forcedSquare (s : ℕ) := ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2))

private theorem squareCoprime {s n z : ℕ} (hz : z.Coprime (n*s)) :
    (forcedSquare s).Coprime z := by
  apply Nat.Coprime.prod_left
  intro q hq
  exact ((hz.coprime_dvd_right ((Nat.mem_primeFactors.mp hq).2.1.trans
    (dvd_mul_left s n))).symm).pow_left _

theorem necessaryCoprime {A B n r : ℕ} (hr : r.Prime) (hrB : r ∣ B)
    (hg : (A*B).gcd n = r) (hvaluation : ¬r^2 ∣ A*B) : A.Coprime n := by
  have hdiv : A.gcd n ∣ r := by
    rw [← hg]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left A n).trans (dvd_mul_right A B)) (Nat.gcd_dvd_right A n)
  rcases (Nat.dvd_prime hr).mp hdiv with h | h
  · exact h
  · have hrA : r ∣ A := h ▸ Nat.gcd_dvd_left A n
    exact (hvaluation (by simpa only [pow_two] using Nat.mul_dvd_mul hrA hrB)).elim

theorem necessaryClass {r z : ℕ} (hr : r.Prime) (h : r ∣ z^2+z+1) :
    r = 3 ∨ r % 3 = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  let x : ZMod r := z
  have hf : x^2+x+1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, x] using
      (ZMod.natCast_eq_zero_iff _ _).mpr h
  by_cases hx1 : x = 1
  · have h3 : (3 : ZMod r) = 0 := by rw [hx1] at hf; linear_combination hf
    have hdiv := (ZMod.natCast_eq_zero_iff 3 r).mp h3
    exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdiv).resolve_left hr.ne_one)
  · have hx0 : x ≠ 0 := by intro hz; simp [hz] at hf
    have hc : x^3 = 1 := by linear_combination (x-1)*hf
    have ho : orderOf x = 3 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hc)).resolve_left
        (fun he => hx1 (orderOf_eq_one_iff.mp he))
    have hd := ZMod.orderOf_dvd_card_sub_one hx0
    rw [ho] at hd
    have := hr.two_le
    exact Or.inr (by omega)

def repair (n r s j : ℕ) : Prop :=
  let b := forcedSquare s
  ∃ z : ℕ, z.Prime ∧ j < z ∧ z.Coprime (n*s) ∧
    r ∣ sig (z^2) ∧ ¬r^2 ∣ sig (b*z^2) ∧ (sig (b*z^2)).gcd n = r ∧
    40*j*sig (b*z^2)*s+s*(b*z^2) ≤ 40*j*r*(b*z^2)

theorem repair_iff {n r s j : ℕ} (hn : n ≠ 0) (hs : 0 < s) (hr : r.Prime)
    (hrn : r ∣ n)
    (hbudget : 20*j*sig (forcedSquare s)*s+s*forcedSquare s ≤ 20*j*r*forcedSquare s) :
    repair n r s j ↔ (sig (forcedSquare s)).Coprime n ∧ (r=3 ∨ r % 3=1) := by
  let b := forcedSquare s
  have primeSigma {z : ℕ} (h : z.Prime) : sig (z^2) = z^2+z+1 := by
    simpa [sig] using (FirstRepairBudget.sigmaSquareRepair (b := 1) h (Nat.coprime_one_left _))
  constructor
  · rintro ⟨z,hz,-,hc,hrz,hv,hg,-⟩
    rw [primeSigma hz] at hrz
    change ¬r^2 ∣ (b*z^2).divisors.sum id at hv
    change Nat.gcd ((b*z^2).divisors.sum id) n = r at hg
    rw [FirstRepairBudget.sigmaSquareRepair hz (squareCoprime hc)] at hv hg
    exact ⟨necessaryCoprime hr hrz hg hv, necessaryClass hr hrz⟩
  · rintro ⟨hcop,hmod⟩
    obtain ⟨u,hu,h1,h2⟩ := FirstRepairRootLift.existsExactResidue hr hmod
    obtain ⟨z,hz,hlarge,hzn,hrz,hsq,hg⟩ :=
      FirstRepairCRT.exists_repair_prime (max j (80*j*sig b)) hn hs hr hrn hu h1 h2
    have hbpos : 0 < b := Finset.prod_pos (fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)
    have hcz : b.Coprime z := squareCoprime hzn
    have hsig : sig (b*z^2) = sig b * (z^2+z+1) := FirstRepairBudget.sigmaSquareRepair hz hcz
    have hrc : r.Coprime (sig b) := hcop.symm.coprime_dvd_left hrn
    refine ⟨z,hz,lt_of_le_of_lt (le_max_left ..) hlarge,hzn,?_,?_,?_,?_⟩
    · rwa [primeSigma hz]
    · change ¬r^2 ∣ sig (b*z^2)
      rw [hsig]
      exact fun h => hsq ((hrc.pow_left 2).dvd_of_dvd_mul_left h)
    · change Nat.gcd (sig (b*z^2)) n = r
      rw [hsig, hcop.gcd_mul_left_cancel, hg]
    · exact FirstRepairBudget.firstRepairBudget hbpos hz hcz
        ((le_max_right ..).trans hlarge.le) hbudget

end FirstRepairCriterion

namespace FirstRepairEulerAvoid

theorem eulerPrimeAvoidsPhiThree {e q : ℕ} (he : e.Prime) (hq : q.Prime)
    (heo : Odd e) (hqo : Odd q) (hqe : q ∣ e+1) :
    ¬ e ∣ q^2+q+1 := by
  rintro ⟨k, hk⟩
  obtain ⟨u, hu⟩ := hqe
  have hq2 := hq.two_le
  obtain ⟨i, hi⟩ := heo
  obtain ⟨j, hj⟩ := hqo
  have hu2 : 2 ≤ u := by
    by_contra! h
    rcases (show u = 0 ∨ u = 1 by omega) with h0 | h1
    · rw [h0, mul_zero] at hu
      omega
    · rw [h1, mul_one] at hu
      omega
  by_cases h3 : q = 3
  · rw [h3] at hk hu
    have hed : e ∣ 13 := ⟨k, by simpa using hk⟩
    have he13 := ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hed).resolve_left he.ne_one
    rw [he13] at hu
    omega
  have h5 : 5 ≤ q := by omega
  have heq : 2*q ≤ e+1 := by
    rw [hu, mul_comm 2 q]
    exact Nat.mul_le_mul_left q hu2
  have hd1 : q ∣ k*(e+1) := dvd_mul_of_dvd_right ⟨u, hu⟩ _
  have he2 : k*(e+1) = q*(q+1)+(k+1) := by nlinarith
  have hdk : q ∣ k+1 := by
    rw [he2] at hd1
    exact (Nat.dvd_add_iff_right (dvd_mul_right q (q+1))).mpr hd1
  have hkq := Nat.le_of_dvd (Nat.succ_pos k) hdk
  have hq4 : 0 < q-4 := by omega
  have hgap : 0 < q*(q-4) := Nat.mul_pos hq.pos hq4
  have hmul := Nat.mul_le_mul (show 2*q-1 ≤ e by omega) (show q-1 ≤ k by omega)
  have hqsub : q-1+1 = q := by omega
  have hqsub4 : q-4+4 = q := by omega
  have hqsub2 : 2*q-1+1 = 2*q := by omega
  nlinarith only [hmul, hk, hqsub, hqsub2, hqsub4, hgap,
    congrArg (fun x : ℕ => x*(q-1)) hqsub2,
    congrArg (fun x : ℕ => (2*q)*x) hqsub,
    congrArg (fun x : ℕ => q*x) hqsub4]

end FirstRepairEulerAvoid

namespace FirstRepairExponentCRT

private theorem predecessorCoprime {m : ℕ} (hm : 0 < m) : (m-1).Coprime m := by
  apply Nat.dvd_one.mp
  have h := Nat.dvd_sub (Nat.gcd_dvd_right (m-1) m) (Nat.gcd_dvd_left (m-1) m)
  rwa [show m - (m-1) = 1 by omega] at h

theorem liftExponent {q k e : ℕ} (hq : q.Prime)
    (h : e ≡ q^k-1 [MOD q^(k+1)]) : (e+1).factorization q = k := by
  have hp := Nat.pow_pos hq.pos (n := k)
  have he : e+1 ≡ q^k [MOD q^(k+1)] := by
    simpa only [Nat.sub_add_cancel hp] using h.add_right 1
  have hle : k ≤ (e+1).factorization q := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero e)).mp
    ((he.dvd_iff (pow_dvd_pow q (Nat.le_succ k))).mpr (dvd_refl _))
  have hlt : ¬ k+1 ≤ (e+1).factorization q := by
    intro hh
    have hd := (he.dvd_iff (dvd_refl _)).mp ((hq.pow_dvd_iff_le_factorization
      (Nat.succ_ne_zero e)).mpr hh)
    have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hd
    omega
  omega

theorem prescribePrimePowers {a D : ℕ} (F : ℕ) (k : ℕ → ℕ)
    (ha : a.Coprime D) (hF : F.Coprime D) (hk : ∀ q ∈ F.primeFactors, 0 < k q) :
    let W := ∏ q ∈ F.primeFactors, q^(k q+1)
    ∃ b : ℕ, b.Coprime (D*W) ∧ b ≡ a [MOD D] ∧
      ∀ e : ℕ, e ≡ b [MOD D*W] →
        ∀ q ∈ F.primeFactors, (e+1).factorization q = k q := by
  classical
  dsimp only
  let f := fun q : ℕ => q^(k q+1)
  let W := ∏ q ∈ F.primeFactors, f q
  have hne : ∀ q ∈ F.primeFactors, f q ≠ 0 :=
    fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hpairs : Set.Pairwise (↑F.primeFactors : Set ℕ) (fun p q => (f p).Coprime (f q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun q => q^(k q)-1) f
    F.primeFactors hne hpairs
  have hcW : c.Coprime W := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hp := (Nat.prime_of_mem_primeFactors hq).pos
    have hbase : (q^(k q)-1).Coprime q :=
      (predecessorCoprime (Nat.pow_pos hp)).coprime_dvd_right (dvd_pow_self q (by have := hk q hq; omega))
    exact (hc q hq).gcd_eq.trans (hbase.pow_right _)
  have hDW : D.Coprime W := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    exact (hF.symm.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hq)).pow_right _
  obtain ⟨b, hbD, hbW⟩ := Nat.chineseRemainder hDW a c
  refine ⟨b, Nat.coprime_mul_iff_right.mpr ⟨hbD.gcd_eq.trans ha, hbW.gcd_eq.trans hcW⟩,
    hbD, ?_⟩
  intro e he q hq
  have hec := (he.of_dvd (show W ∣ D*W from dvd_mul_left _ _)).trans hbW
  have hlocal := (hec.of_dvd (Finset.dvd_prod_of_mem f hq)).trans (hc q hq)
  exact liftExponent (Nat.prime_of_mem_primeFactors hq) hlocal

end FirstRepairExponentCRT

namespace FirstRepairTail

open Finset

noncomputable def mass (n : ℕ) : ℝ := ∑ q ∈ n.primeFactors, (1:ℝ)/q

theorem fixedAndFree {u f e Y scale : ℕ} (hu : u ≠ 0) (hf : f ≠ 0) (hsize : u ≤ e+1)
    (hfree : ∀ q ∈ u.primeFactors, q ∉ f.primeFactors → Y < q)
    (hrough : ∀ v : ℕ, v ≠ 0 → v ≤ e+1 → (∀ q ∈ v.primeFactors, Y < q) →
        (scale:ℝ)*mass v ≤ 1) :
    (scale:ℝ)*mass (u*f) ≤ 1+(scale:ℝ)*mass f := by
  let T := u.primeFactors \ f.primeFactors
  let v := ∏ q ∈ T, q
  have sub : T ⊆ u.primeFactors := sdiff_subset
  have prime (q) (hq : q ∈ T) : q.Prime := Nat.prime_of_mem_primeFactors (sub hq)
  have hv : v ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (prime q hq).ne_zero
  have hpf : v.primeFactors = T := Nat.primeFactors_prod prime
  have hd : v ∣ u := (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd u)
  have bound := hrough v hv ((Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hd).trans hsize) (by
    intro q hq
    obtain ⟨huq,hfq⟩ := mem_sdiff.mp (hpf ▸ hq)
    exact hfree q huq hfq)
  have disj : Disjoint T f.primeFactors := sdiff_disjoint
  have hset : (u*f).primeFactors = T ∪ f.primeFactors := by
    rw [Nat.primeFactors_mul hu hf]
    ext q
    simp only [T, mem_union, mem_sdiff]
    tauto
  have hm : mass (u*f) = mass v + mass f := by
    simp only [mass, hset, sum_union disj, hpf]
  rw [hm, mul_add]
  exact add_le_add bound le_rfl

theorem massMul {w a : ℕ} (hw : w ≠ 0) (ha : a ≠ 0) : mass (w*a) ≤ mass w + mass a := by
  simp only [mass, Nat.primeFactors_mul hw ha]
  have hun := sum_union_inter (s₁ := w.primeFactors) (s₂ := a.primeFactors) (f := fun q:ℕ => (1:ℝ)/q)
  have hi : 0 ≤ ∑ q ∈ w.primeFactors ∩ a.primeFactors, (1:ℝ)/q := sum_nonneg fun _ _ => by positivity
  exact hun ▸ le_add_of_nonneg_right hi

end FirstRepairTail

namespace FirstRepairTuned

open Finset

def PrimeSupply : Prop := ∀ {D a : ℕ}, 0 < D → a.Coprime D → ∀ bound scale : ℕ,
    ∃ e Y : ℕ, bound < Y ∧ Y < e ∧ e.Prime ∧ e ≡ a [MOD D] ∧
      (∀ q, q.Prime → q ≤ Y → ¬ q ∣ D → e ≡ 1 [MOD q]) ∧
      (∀ q, q.Prime → Y < q → ¬ q^3 ∣ e+1) ∧
      ∀ v : ℕ, v ≠ 0 → v ≤ e+1 → (∀ q ∈ v.primeFactors, Y < q) →
        (scale:ℝ)*FirstRepairTail.mass v ≤ 1

def target (H f q : ℕ) := H*(f.factorization q + 1)

theorem tunedEuler (supply : PrimeSupply) {D a f H : ℕ} (hD : 0 < D) (ha : a.Coprime D)
    (hf : f.Coprime D) (hH : 0 < H) (bound scale : ℕ) :
    ∃ e Y : ℕ, bound < Y ∧ Y < e ∧ e.Prime ∧ e ≡ a [MOD D] ∧
      (∀ q ∈ f.primeFactors, (e+1).factorization q + f.factorization q = target H f q) ∧
      (∀ q ∈ f.primeFactors, (q^(target H f q)).divisors.sum id < e) ∧
      (∀ q, q.Prime → q ≤ Y → ¬ q ∣ D → q ∉ f.primeFactors → e ≡ 1 [MOD q]) ∧
      (∀ q, q.Prime → Y < q → ¬ q^3 ∣ e+1) ∧
      ∀ v : ℕ, v ≠ 0 → v ≤ e+1 → (∀ q ∈ v.primeFactors, Y < q) →
        (scale:ℝ)*FirstRepairTail.mass v ≤ 1 := by
  classical
  let t := fun q => target H f q - f.factorization q
  have hgreater (q) : f.factorization q < target H f q := by
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hH)
  obtain ⟨b, hb, hbD, hval⟩ := FirstRepairExponentCRT.prescribePrimePowers f t ha hf
    (fun q _ => Nat.sub_pos_of_lt (hgreater q))
  let W := ∏ q ∈ f.primeFactors, q^(t q + 1)
  let extra := f.primeFactors.sup (fun q => (q^(target H f q)).divisors.sum id)
  have hW : 0 < W := prod_pos (fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)
  obtain ⟨e,Y,hY,heY,he,heb,havoid,hcube,hmass⟩ := supply (Nat.mul_pos hD hW) hb
    (max bound extra) scale
  refine ⟨e,Y,(le_max_left ..).trans_lt hY,heY,he,(heb.of_dvd (dvd_mul_right D W)).trans hbD,?_,?_,?_,hcube,hmass⟩
  · intro q hq
    rw [hval e heb q hq]
    exact Nat.sub_add_cancel (hgreater q).le
  · intro q hq
    exact ((le_sup (f := fun q => (q^(target H f q)).divisors.sum id) hq).trans
      (le_max_right bound extra)).trans_lt (hY.trans heY)
  · intro q hq hqY hqD hqF
    apply havoid q hq hqY
    intro hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact hqD h
    · obtain ⟨p,hp,hdp⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
      have hpq : p = q := ((Nat.prime_of_mem_primeFactors hp).dvd_iff_eq hq.ne_one).mp
        (hq.dvd_of_dvd_pow hdp)
      exact hqF (hpq ▸ hp)

end FirstRepairTuned

namespace FirstRepairForcedAvoid

def exponent (s q : ℕ) := 2 * ((s.factorization q + 1) / 2)

def geom (q E : ℕ) := ∑ i ∈ Finset.range (E+1), q^i

theorem exponent_of_even {s q d : ℕ} (h : s.factorization q = 2*d) :
    exponent s q = 2*d := by unfold exponent; omega

theorem geom_eq_divisorSum {q E : ℕ} (hq : q.Prime) :
    geom q E = (q^E).divisors.sum id := by
  change geom q E = ∑ d ∈ (q^E).divisors, d
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hq]
  rfl

theorem fixedPowerGeom {p q E : ℕ} (hp : p.Prime) (hc : q.Coprime p)
    (hd : p*(p-1) ∣ E) : (geom q E).Coprime p := by
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := q
  have hx : x ≠ 0 := fun h => (hp.coprime_iff_not_dvd.mp hc.symm)
    ((ZMod.natCast_eq_zero_iff q p).mp h)
  have hpE : p ∣ E := (dvd_mul_right p (p-1)).trans hd
  have hE0 : (E : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpE
  obtain ⟨k,hk⟩ : p-1 ∣ E := (dvd_mul_left (p-1) p).trans hd
  have hxE : x^E = 1 := by
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  have hgeom : (∑ i ∈ Finset.range (E+1), x^i) = 1 := by
    by_cases hx1 : x=1
    · simp [hx1, hE0]
    · have hz : (∑ i ∈ Finset.range E, x^i) * (x-1) = 0 := by
        rw [geom_sum_mul, hxE, sub_self]
      rw [Finset.sum_range_succ, (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hx1),
        hxE, zero_add]
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
  simp only [geom, Nat.cast_sum, Nat.cast_pow] at hz
  exact one_ne_zero (hgeom.symm.trans hz)

theorem sigForced (s : ℕ) :
    FirstRepairCriterion.sig (FirstRepairCriterion.forcedSquare s) =
      ∏ q ∈ s.primeFactors, geom q (exponent s q) := by
  change (∑ d ∈ (∏ q ∈ s.primeFactors, q ^ exponent s q).divisors, d) = _
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_prod (fun q => q^exponent s q) s.primeFactors
      (by
        intro x hx y hy hxy
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
          (Nat.prime_of_mem_primeFactors hy)).mpr hxy).pow _ _)]
  exact Finset.prod_congr rfl fun q hq =>
    ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)

private theorem geomTwo (q : ℕ) : geom q 2 = q^2+q+1 := by
  simp [geom, Finset.sum_range_succ]
  ring

theorem forcedSquareCoprime {s e f : ℕ} (A : Finset ℕ) (v : ℕ → ℕ)
    (he : e.Prime) (heo : Odd e)
    (hold : ∀ p ∈ A, p.Prime ∧ p % 3=2 ∧ ¬p∣s)
    (hfixed : ∀ q ∈ s.primeFactors, q∣f →
      geom q (exponent s q) < e ∧ ∀ p ∈ A, p*(p-1) ∣ exponent s q)
    (hfree : ∀ q ∈ s.primeFactors, ¬q∣f →
      Odd q ∧ (s.factorization q=1 ∨ s.factorization q=2) ∧ q∣e+1) :
    (FirstRepairCriterion.sig (FirstRepairCriterion.forcedSquare s)).Coprime
      (e * ∏ p ∈ A, p^(v p)) := by
  rw [sigForced]
  apply Nat.Coprime.prod_left
  intro q hq
  have hqprime := Nat.prime_of_mem_primeFactors hq
  by_cases hqf : q∣f
  · have hf := hfixed q hq hqf
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      apply he.coprime_iff_not_dvd.mpr
      intro h
      have hpos : 0 < geom q (exponent s q) := by
        rw [geom, Finset.sum_range_succ']
        simp
      exact (Nat.not_le_of_gt hf.1) (Nat.le_of_dvd hpos h)
    · apply Nat.Coprime.prod_right
      intro p hp
      have h := hold p hp
      have hcop : q.Coprime p := (h.1.coprime_iff_not_dvd.mpr
        (fun hpq => h.2.2 (hpq.trans (Nat.dvd_of_mem_primeFactors hq)))).symm
      exact (fixedPowerGeom h.1 hcop (hf.2 p hp)).pow_right _
  · obtain ⟨hqo, hval, hqe⟩ := hfree q hq hqf
    have hE : exponent s q = 2 := by
      rcases hval with h | h <;> simp [exponent, h]
    rw [hE, geomTwo]
    apply Nat.Coprime.mul_right
    · exact (he.coprime_iff_not_dvd.mpr
        (FirstRepairEulerAvoid.eulerPrimeAvoidsPhiThree he hqprime heo hqo hqe)).symm
    · apply Nat.Coprime.prod_right
      intro p hp
      have h := hold p hp
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply h.1.coprime_iff_not_dvd.mpr
      intro hd
      rcases FirstRepairCriterion.necessaryClass h.1 hd with hk | hk <;> omega

end FirstRepairForcedAvoid

namespace FirstRepairFinalAvoid

open FirstRepairCriterion FirstRepairForcedAvoid FirstRepairTuned

theorem finish {n r s u f H d Y : ℕ} (A : Finset ℕ) (v : ℕ → ℕ)
    (hn : n = r * ∏ p ∈ A, p^(v p)) (he : r.Prime) (heo : Odd r)
    (hs : s = u*f) (hu : u ≠ 0) (hf : f ≠ 0) (hue : r+1 = d*u)
    (hd : d ≠ 0) (hfd : f.Coprime d) (hcop : s.Coprime n)
    (hOld : ∀ p ∈ A, p.Prime ∧ p % 3=2 ∧ p∣n) (hH : Even H)
    (hpaid : ∀ p ∈ A, p*(p-1)∣H)
    (hval : ∀ q ∈ f.primeFactors, (r+1).factorization q + f.factorization q = target H f q)
    (hsmall : ∀ q ∈ f.primeFactors, (q^(target H f q)).divisors.sum id < r)
    (hfree : ∀ q ∈ u.primeFactors, q ∉ f.primeFactors → Y < q) (hY : 2 ≤ Y)
    (hcube : ∀ q, q.Prime → Y<q → ¬q^3 ∣ r+1) :
    (sig (forcedSquare s)).Coprime n := by
  have hsval (q : ℕ) : s.factorization q = u.factorization q + f.factorization q := by
    rw [hs, Nat.factorization_mul hu hf, Finsupp.add_apply]
  rw [hn]
  apply forcedSquareCoprime (f := f) A v he heo
  · intro p hp
    have h := hOld p hp
    exact ⟨h.1, h.2.1, h.1.coprime_iff_not_dvd.mp (hcop.symm.coprime_dvd_left h.2.2)⟩
  · intro q hqs hqf
    have hqp := Nat.prime_of_mem_primeFactors hqs
    have hfmem : q ∈ f.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqf, hf⟩
    have hqd : ¬q∣d := hqp.coprime_iff_not_dvd.mp (hfd.coprime_dvd_left hqf)
    have hru : (r+1).factorization q = u.factorization q := by
      rw [hue, Nat.factorization_mul hd hu, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hqd, zero_add]
    have hst : s.factorization q = target H f q := by
      rw [hsval, ← hru, hval q hfmem]
    obtain ⟨j,hj⟩ := hH
    have htwo : target H f q = 2*(j*(f.factorization q+1)) := by
      unfold target
      rw [hj]
      ring
    have hE : exponent s q = target H f q :=
      (exponent_of_even (hst.trans htwo)).trans htwo.symm
    rw [hE, geom_eq_divisorSum hqp]
    exact ⟨hsmall q hfmem, fun p hp => (hpaid p hp).trans (dvd_mul_right H _)⟩
  · intro q hqs hqf
    have hqp := Nat.prime_of_mem_primeFactors hqs
    have hqu : q ∣ u := by
      have hqs' := Nat.dvd_of_mem_primeFactors hqs
      rw [hs] at hqs'
      exact (hqp.dvd_mul.mp hqs').resolve_right hqf
    have hqumem : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqu, hu⟩
    have hqY := hfree q hqumem (fun h => hqf (Nat.dvd_of_mem_primeFactors h))
    have hqo : Odd q := hqp.odd_of_ne_two (by omega)
    have hud : u ∣ r+1 := hue ▸ dvd_mul_left u d
    have hqr := hqu.trans hud
    have h1 := hqp.factorization_pos_of_dvd hu hqu
    have h3 : ¬3 ≤ u.factorization q := fun h =>
      hcube q hqp hqY (((hqp.pow_dvd_iff_le_factorization hu).mpr h).trans hud)
    rw [hsval, Nat.factorization_eq_zero_of_not_dvd hqf, add_zero]
    exact ⟨hqo, by omega, hqr⟩

end FirstRepairFinalAvoid

open Finset Filter
open scoped Topology

namespace FirstRepairNetwork

private def primesTo (n : ℕ) : Finset ℕ :=
  (Ioc 0 n).filter fun p => p.Prime ∧ p ≡ 11 [MOD 12]

private def count (k : ℕ) : ℝ := (primesTo (4 ^ k)).card

private theorem count_bounds :
    ∀ᶠ k : ℕ in atTop,
      (1 : ℝ) / 5 ≤ count k * (k * Real.log 4) / 4 ^ k ∧
      count k * (k * Real.log 4) / 4 ^ k ≤ (1 : ℝ) / 3 := by
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 12) (a := 11) (by decide)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
  have lim : Tendsto (fun k : ℕ => count k * (k * Real.log 4) / 4 ^ k) atTop
      (𝓝 ((4 : ℝ)⁻¹)) := by
    have ht : Nat.totient 12 = 4 := by decide
    have hfloor (k : ℕ) : ⌊(4 : ℝ)^k⌋₊ = 4^k := by
      convert (Nat.floor_natCast (R := ℝ) (4^k)) using 1
      norm_num
    simpa [Function.comp_def, count, primesTo, hfloor, Real.log_pow, ht] using h
  filter_upwards [lim.eventually_const_lt (by norm_num : (1 : ℝ)/5 < 4⁻¹),
    lim.eventually_lt_const (by norm_num : (4 : ℝ)⁻¹ < 1/3)] with k hl hu
  exact ⟨hl.le, hu.le⟩

private theorem primesTo_mono : Monotone primesTo := by
  intro a b hab p hp
  simp only [primesTo, mem_filter, mem_Ioc] at *
  exact ⟨⟨hp.1.1, hp.1.2.trans hab⟩, hp.2⟩

private noncomputable def mass (k : ℕ) : ℝ :=
  ∑ p ∈ primesTo (4^k), (1:ℝ) / p

private theorem block_card (k : ℕ) :
    (count (k+1) - count k) / (4:ℝ)^(k+1) ≤ mass (k+1) - mass k := by
  let s := primesTo (4 ^ k)
  let t := primesTo (4 ^ (k+1))
  have hst : s ⊆ t := primesTo_mono (pow_le_pow_right' (by decide) (Nat.le_succ k))
  have hc : ((t \ s).card : ℝ) = count (k+1) - count k := by
    rw [card_sdiff_of_subset hst, Nat.cast_sub (card_le_card hst)]
    rfl
  change _ ≤ (∑ p ∈ t, (1:ℝ)/p) - ∑ p ∈ s, (1:ℝ)/p
  rw [← hc, ← sum_sdiff_eq_sub hst, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  have ht : p ∈ primesTo (4^(k+1)) := (mem_sdiff.mp hp).1
  obtain ⟨⟨hpos, hle⟩, _⟩ := (show (0 < p ∧ p ≤ 4^(k+1)) ∧ _ from by
    simpa only [primesTo, mem_filter, mem_Ioc] using ht)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hle)

private theorem block_estimate :
    ∀ᶠ k : ℕ in atTop,
      1 / ((k+1 : ℝ) * (30 * Real.log 4)) ≤ mass (k+1) - mass k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp count_bounds
  apply eventually_atTop.mpr
  refine ⟨max K 1, fun k hk => ?_⟩
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (le_trans (le_max_right K 1) hk)
  have h2 := (div_le_iff₀ (by positivity : 0 < (4:ℝ)^k)).mp (hK k hkK).2
  have h1 := (le_div_iff₀ (by positivity : 0 < (4:ℝ)^(k+1))).mp
    (hK (k+1) (by omega)).1
  rw [Nat.cast_add, Nat.cast_one, pow_succ] at h1
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hck : 0 ≤ count k := Nat.cast_nonneg _
  have h3 := mul_nonneg (mul_nonneg hck hlog.le) (sub_nonneg.mpr hk1)
  apply le_trans _ (block_card k)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  nlinarith

private theorem unbounded_mass (T : ℝ) : ∃ k, T ≤ mass k := by
  by_contra! h
  have hs : Summable (fun k => mass (k+1) - mass k) := by
    apply summable_of_sum_range_le (c := T - mass 0)
    · intro k
      apply le_trans _ (block_card k)
      apply div_nonneg _ (by positivity)
      apply sub_nonneg.mpr
      apply Nat.cast_le.mpr
      apply card_le_card
      exact primesTo_mono (pow_le_pow_right' (by decide) (Nat.le_succ k))
    · intro n
      rw [sum_range_sub]
      linarith [h n]
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc : 0 < 30 * Real.log 4 := by positivity
  have hh : Summable (fun k : ℕ => 1 / ((k+1 : ℝ) * (30 * Real.log 4))) :=
    hs.of_norm_bounded_eventually_nat (by
      filter_upwards [block_estimate] with k hk
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  convert hh.mul_left (30 * Real.log 4) using 1
  ext k
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp

/-- Primes in the fixed class eleven modulo twelve and above any fixed cutoff
can supply an arbitrarily large sum of reciprocals. -/
theorem exists_large_reciprocal_sum (c : ℕ) (T : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ c < p ∧ p ≡ 11 [MOD 12]) ∧
      T ≤ ∑ p ∈ s, (1:ℝ) / p := by
  let u := range (c+1)
  obtain ⟨k, hk⟩ := unbounded_mass (T + ∑ p ∈ u, (1:ℝ)/p)
  let t := primesTo (4^k)
  refine ⟨t \ u, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp,hu⟩ := mem_sdiff.mp hp
    have hh := (mem_filter.mp hp).2
    have hc : c < p := by simpa [u, Nat.succ_le_iff] using hu
    exact ⟨hh.1, hc, hh.2⟩
  · have hle : (∑ p ∈ t ∩ u, (1:ℝ)/p) ≤ ∑ p ∈ u, (1:ℝ)/p :=
      sum_le_sum_of_subset_of_nonneg (inter_subset_right) (fun _ _ _ => by positivity)
    have hsum := t.sum_inter_add_sum_sdiff u (fun p : ℕ => (1:ℝ)/p)
    change T + (∑ p ∈ u, (1:ℝ)/p) ≤ ∑ p ∈ t, (1:ℝ)/p at hk
    linarith

/-- The class eleven modulo twelve meets the old seed's odd-divisor condition. -/
theorem supply (j c : ℕ) (T : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ c < p ∧ p % 3 = 2 ∧
      ∃ d, d ∣ p-1 ∧ Odd d ∧ j < d) ∧ T ≤ ∑ p ∈ s, (1:ℝ)/p := by
  obtain ⟨s,hs,ht⟩ := exists_large_reciprocal_sum (max c (2*j+1)) T
  refine ⟨s,fun p hp => ?_,ht⟩
  obtain ⟨hprime,hcut,hmod⟩ := hs p hp
  change p % 12 = 11 % 12 at hmod
  refine ⟨hprime, by omega, by omega, (p-1)/2, ⟨2, by omega⟩, ⟨(p-1)/4, by omega⟩, by omega⟩

end FirstRepairNetwork

namespace FirstRepairNetworkGlue

open Finset
open Conjectures.OddPerfect.SingleDeficitSeeds_aux
open Conjectures.OddPerfect.ExactSeedsAux
open Conjectures.OddPerfect.SizeBounds

/- The network proof follows ExactSeedsAux.network. We use the fixed
residue-class supply and retain it when chooseSubset passes from S to A. -/
set_option maxHeartbeats 1600000 in
theorem network (j : ℕ) (hj : 0 < j) : ∃ (A : Finset ℕ) (Q L M : ℕ),
    (∀ p ∈ A, p.Prime ∧ 2*j+2 < p ∧ p < Q) ∧ 4*j+2 ≤ A.card ∧
    Q.Prime ∧ 16*j+2 < Q ∧ L.Prime ∧ Q < L ∧ Odd M ∧ 2 ≤ M ∧
    (∀ p ∈ A, (∑ i ∈ range M, Q^i).factorization p = L-1) ∧
    (∀ p ∈ A, ∀ h, 1 ≤ h → h ≤ j → Q^h % p ≠ 1) ∧
    j.factorial ∣ Q+1 ∧ 2 - 1 / (j : ℝ) < (∏ p ∈ A, factor L p) ∧
    (∏ p ∈ A, factor L p) < 2 - 1 / (2 * (j : ℝ)) ∧
    (1000*j:ℕ)*mass (∏ p ∈ A, ∑ i ∈ range L, p^i) ≤ 1 ∧
    (∀ p ∈ A, p % 3 = 2) := by
  classical
  obtain ⟨S, hs, hm⟩ := FirstRepairNetwork.supply j (100*(j+1)) 1
  have hSgood (p : ℕ) (hp : p ∈ S) : Good j (100*(j+1)) p :=
    ⟨(hs p hp).1, (hs p hp).2.1, (hs p hp).2.2.2⟩
  have hSprod : (2 : ℝ) ≤ ∏ p ∈ S, factor 2 p := by
    linarith [sum_le_product S (L := 2) (by decide)]
  have hAprime : ∀ p ∈ S, p.Prime := fun p hp => (hSgood p hp).1
  have hAgt2 (p) (hp : p ∈ S) : 2 < p := by have := (hSgood p hp).2.1; omega
  have hdex : ∀ p : ℕ, ∃ d : ℕ, p ∈ S → d ∣ p - 1 ∧ Odd d ∧ j < d := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨d, h1, h2, h3⟩ := (hSgood p hp).2.2
      exact ⟨d, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose d hd_spec using hdex
  have hd_dvd : ∀ p ∈ S, d p ∣ p - 1 := fun p hp => (hd_spec p hp).1
  have hd_odd : ∀ p ∈ S, Odd (d p) := fun p hp => (hd_spec p hp).2.1
  have hd_gt : ∀ p ∈ S, j < d p := fun p hp => (hd_spec p hp).2.2
  have hd_pos : ∀ p ∈ S, 0 < d p := fun p hp => by have := hd_gt p hp; omega
  have hd_ge2 : ∀ p ∈ S, 2 ≤ d p := fun p hp => by
    have := hd_gt p hp
    obtain ⟨k, hk⟩ := hd_odd p hp
    omega
  have hrho_ex : ∀ p : ℕ, ∃ ρ : ℕ, p ∈ S →
      ρ < p ∧ (∀ k, 0 < k → k < d p → ρ ^ k % p ≠ 1) ∧ ρ ^ (d p) % p = 1 := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨ρ, h1, h2, h3⟩ := exists_prim_root p (d p) (hAprime p hp) (hd_dvd p hp)
      exact ⟨ρ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose ρ hρ_spec using hrho_ex
  have hρ_lt : ∀ p ∈ S, ρ p < p := fun p hp => (hρ_spec p hp).1
  have hρ_ne : ∀ p ∈ S, ∀ k, 0 < k → k < d p → ρ p ^ k % p ≠ 1 := fun p hp => (hρ_spec p hp).2.1
  have hρ_pow : ∀ p ∈ S, ρ p ^ (d p) % p = 1 := fun p hp => (hρ_spec p hp).2.2
  let P1 : ℕ := ∏ p ∈ S, p
  have hP1ne : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hAprime p hp).ne_zero
  have hpair : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
    intro p hp q hq hpq
    simp only [Function.onFun]
    have hp1 : p ≠ 1 := by have := (hAprime p hp).one_lt; omega
    rw [Nat.Prime.coprime_iff_not_dvd (hAprime p hp)]
    intro h
    exact hpq (((hAprime q hq).dvd_iff_eq hp1).mp h).symm
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset ρ (fun p : ℕ => p) S
    (fun p hp => (hAprime p hp).ne_zero) hpair
  have hcop : k.Coprime P1 := by
    apply Nat.Coprime.prod_right
    intro p hp
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hAprime p hp)]
    intro hdvd
    have hmod : k % p = ρ p % p := hk p hp
    have hk0 : k % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod, Nat.mod_eq_of_lt (hρ_lt p hp)] at hk0
    have hdvdρ : p ∣ ρ p := by rw [hk0]; exact dvd_zero p
    have hρ0 : ρ p = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvdρ
      have := hρ_lt p hp
      omega
    have hbad := hρ_pow p hp
    rw [hρ0, zero_pow (hd_pos p hp).ne', Nat.zero_mod] at hbad
    omega
  have hcopF : P1.Coprime j.factorial := by
    apply Nat.Coprime.prod_left
    intro p hp
    exact (hAprime p hp).coprime_factorial_of_lt (by have := (hSgood p hp).2.1; omega)
  have hfpos := Nat.factorial_pos j
  obtain ⟨Q,hQgt,hQprime,hQmod,hQsmall⟩ := primeCRT (S.sup id + 16*j+2) hP1ne hfpos.ne' hcopF hcop
    (u := k) (v := j.factorial - 1) (coprime_of_dvd_sub_one hfpos (dvd_refl _)).symm
  have hQsm : j.factorial ∣ Q+1 := by
    have hh := hQsmall.add_right 1
    rw [Nat.sub_add_cancel hfpos] at hh
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hQgtA : ∀ p ∈ S, p < Q := fun p hp => by
    have : p ≤ S.sup id := Finset.le_sup (f := id) hp
    omega
  have hQgt2 : 2 < Q := by omega
  have hQodd : Odd Q := hQprime.odd_of_ne_two (by omega)
  have hQmodp : ∀ p ∈ S, Q ≡ ρ p [MOD p] := fun p hp =>
    (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem id hp) hQmod).trans (hk p hp)
  have hQpow : ∀ p ∈ S, Q ^ (d p) % p = 1 := fun p hp => by
    have h : Q ^ (d p) % p = ρ p ^ (d p) % p := (hQmodp p hp).pow (d p)
    rw [hρ_pow p hp] at h
    exact h
  have hQnot1 : ∀ p ∈ S, ¬ p ∣ Q - 1 := by
    intro p hp h
    have h1 : Q % p = 1 % p := by
      have hpos : 1 ≤ Q := by omega
      conv_lhs => rw [show Q = Q - 1 + 1 by omega]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_add, Nat.mod_mod]
    have h2 : Q % p = ρ p % p := hQmodp p hp
    rw [h1, Nat.mod_eq_of_lt (hρ_lt p hp)] at h2
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hAgt2 p hp; omega)
    rw [h1p] at h2
    have hρ1 : ρ p = 1 := by omega
    have hne := hρ_ne p hp 1 (by omega) (by have := hd_gt p hp; omega)
    rw [hρ1, pow_one, Nat.mod_eq_of_lt (by have := hAgt2 p hp; omega)] at hne
    exact hne rfl
  let D := ∏ p ∈ S, d p
  have hD : 0 < D := Finset.prod_pos (fun p hp => hd_pos p hp)
  have hDodd : Odd D := odd_prod hd_odd
  have hqd (p) (hp : p ∈ S) : Q^D ≡ 1 [MOD p] := by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem d hp
    have heq : Q^(d p) ≡ 1 [MOD p] := by
      change Q^(d p) % p = 1 % p
      rw [hQpow p hp, Nat.mod_eq_of_lt (by have := hAgt2 p hp; omega)]
    simpa only [D,ht,pow_mul,one_pow] using heq.pow t
  let v := (Q^D-1).factorization
  let base := 2 * ∏ p ∈ S, (p+1)
  obtain ⟨L, hLbound, hLprime⟩ := Nat.exists_infinite_primes (Q + S.sup (fun p => v p) + 4 + base^(1000*j))
  obtain ⟨A, hAS, hcard,hlo,hhi⟩ := chooseSubset j hj S L (by omega) hSgood hSprod
  let W := ∏ p ∈ A, p ^ (L-1-v p)
  have hW : 0 < W := Finset.prod_pos (fun p hp => pow_pos (hAprime p (hAS hp)).pos _)
  have hwOdd : Odd W := odd_prod (fun p hp => ((hAprime p (hAS hp)).odd_of_ne_two (by have := hAgt2 p (hAS hp); omega)).pow)
  refine ⟨A,Q,L,D*W,fun p hp => ⟨hAprime p (hAS hp), by have := (hSgood p (hAS hp)).2.1; omega,hQgtA p (hAS hp)⟩,
    hcard,hQprime, by omega,hLprime,by omega,hDodd.mul hwOdd,?_,?_,?_,hQsm,hlo,hhi,?_,fun p hp => (hs p (hAS hp)).2.2.1⟩
  · obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hdvd : d p ∣ D := Finset.dvd_prod_of_mem d (hAS hp)
    have := Nat.le_of_dvd hD hdvd
    have := hd_ge2 p (hAS hp)
    exact le_trans (by omega : 2 ≤ D) (Nat.le_mul_of_pos_right _ hW)
  · intro p hp
    rw [geomLTE (hAprime p (hAS hp)) (by have := hAgt2 p (hAS hp); omega) (by omega) hD hW (hqd p (hAS hp)) (hQnot1 p (hAS hp)),
      show W.factorization p = L-1-v p from prodFac _ (fun x h => hAprime x (hAS h)) hp]
    change v p + (L-1-v p) = L-1
    have := Finset.le_sup (s := S) (f := fun t => v t) (hAS hp)
    omega
  · intro p hp h hh hjh
    have hmod : Q^h % p = (ρ p)^h % p := (hQmodp p (hAS hp)).pow h
    rw [hmod]
    exact hρ_ne p (hAS hp) h hh (by have := hd_gt p (hAS hp); omega)
  · apply smallMass (base := base) (Y := L) (prod_ne_zero_iff.mpr (fun p _ => (geomPos hLprime.pos).ne')) hLprime.pos
      (by dsimp [base]; have hpos : 0 < ∏ p ∈ S, (p+1) := Finset.prod_pos (fun p _ => by omega); omega) (by omega)
    · refine le_trans (Finset.prod_le_prod (fun p hp => geomSizePos p L (hAprime p (hAS hp)).pos)) ?_
      rw [Finset.prod_pow]
      apply Nat.pow_le_pow_left
      have hsub := Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => p+1) hAS (fun p _ _ => by omega)
      dsimp only [base]; omega
    · intro q hq
      obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨p,hp,hqp⟩ := prime_dvd_prod_exists hq' hd
      by_contra! hlt
      exact noSmallCyclo hq' hLprime hlt (hAprime p (hAS hp)).pos hqp

end FirstRepairNetworkGlue

namespace FirstRepairPrimeSupply

open Finset

def cubeHits (X D a l : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun e => e % D = a % D ∧ l^3 ∣ e+1

theorem cubeHits_card_le (X D a l : ℕ) (hc : D.Coprime l) :
    (cubeHits X D a l).card ≤ X / (D*l^3) + 1 := by
  let M := D*l^3
  have hcard : (cubeHits X D a l).card ≤ (range (X / M + 1)).card := by
    refine card_le_card_of_injOn (fun e : ℕ => e / M) ?_ ?_
    · intro e he
      have heX := mem_range.mp (mem_filter.mp he).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro e he f hf hef
      obtain ⟨_, heD, hel⟩ := mem_filter.mp he
      obtain ⟨_, hfD, hfl⟩ := mem_filter.mp hf
      have hD : e ≡ f [MOD D] := heD.trans hfD.symm
      have hl : e ≡ f [MOD l^3] :=
        Nat.ModEq.add_right_cancel' 1
          ((Nat.modEq_zero_iff_dvd.mpr hel).trans (Nat.modEq_zero_iff_dvd.mpr hfl).symm)
      have hmod : e % M = f % M := (Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_right 3)).mp ⟨hD,hl⟩
      have heq := Nat.mod_add_div e M
      have hfq := Nat.mod_add_div f M
      change e / M = f / M at hef
      rw [hmod, hef] at heq
      exact heq.symm.trans hfq
  simpa only [card_range] using hcard

theorem cubeSieve_card_le (X D a : ℕ) (T : Finset ℕ)
    (hc : ∀ l ∈ T, D.Coprime l) :
    (T.biUnion (cubeHits X D a)).card ≤ ∑ l ∈ T, (X / (D*l^3) + 1) := by
  exact card_biUnion_le.trans (sum_le_sum fun l hl => cubeHits_card_le X D a l (hc l hl))

private theorem cube_step {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) :
    1 / (t+1)^3 ≤ (1/y)*(1/t - 1/(t+1)) := by
  have ht : 0 < t := hy.trans_le hyt
  have hp : 0 < t+1 := by linarith
  have hprod : y*t ≤ (t+1)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hyt ht.le]
  field_simp
  nlinarith

theorem reciprocalCubeTail {Y L : ℕ} (hY : 0 < Y) (hYL : Y ≤ L) :
    ∑ l ∈ Ioc Y L, (1 : ℝ)/(l:ℝ)^3 ≤ 1/(Y:ℝ)^2 := by
  have hy : 0 < (Y : ℝ) := by exact_mod_cast hY
  have telescope : ∀ N : ℕ, Y ≤ N →
      ∑ l ∈ Ioc Y N, (1 : ℝ)/(l:ℝ)^3 ≤ (1/(Y:ℝ))*(1/Y - 1/N) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rw [Finset.Ioc_self]; simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn]
      push_cast
      have hstep := cube_step hy (by exact_mod_cast hn : (Y:ℝ) ≤ n)
      linarith only [ih,hstep]
  have hm := telescope L hYL
  have hpos : 0 ≤ (1/(Y:ℝ))*(1/(L:ℝ)) := by positivity
  calc
    _ ≤ (1/(Y:ℝ))*(1/Y - 1/L) := hm
    _ ≤ (1/(Y:ℝ))*(1/Y) := by linarith only [hpos]
    _ = _ := by ring

theorem cubeSieve_real_bound (X D a Y L : ℕ) (T : Finset ℕ)
    (hY : 0 < Y) (hYL : Y ≤ L) (hT : T ⊆ Ioc Y L)
    (hc : ∀ l ∈ T, D.Coprime l) :
    ((T.biUnion (cubeHits X D a)).card : ℝ) ≤ (X:ℝ)/D*(1/(Y:ℝ)^2) + T.card := by
  have hint := cubeSieve_card_le X D a T hc
  have hreal : ((T.biUnion (cubeHits X D a)).card : ℝ) ≤
      ∑ l ∈ T, (((X / (D*l^3) : ℕ):ℝ) + 1) := by exact_mod_cast hint
  have hsum : (∑ l ∈ T, (1:ℝ)/(l:ℝ)^3) ≤ 1/(Y:ℝ)^2 :=
    (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans
      (reciprocalCubeTail hY hYL)
  calc
    _ ≤ _ := hreal
    _ ≤ ∑ l ∈ T, ((X:ℝ)/D*(1/(l:ℝ)^3)+1) := by
      apply sum_le_sum
      intro l hl
      apply add_le_add_left
      calc
        _ ≤ (X:ℝ)/((D*l^3:ℕ):ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; simp [div_eq_mul_inv, mul_assoc, mul_comm]
    _ = (X:ℝ)/D*(∑ l ∈ T, (1:ℝ)/(l:ℝ)^3) + T.card := by
      rw [sum_add_distrib, mul_sum]
      simp
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hsum (by positivity)) _

def progression (X D a : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun e => e % D = a % D

theorem progressionMassUpper (X D a : ℕ) (hX : 1 ≤ X) :
    (∑ e ∈ progression X D a, ArithmeticFunction.vonMangoldt e) ≤
      (((progression X D a).filter Nat.Prime).card : ℝ) * Real.log X +
        2 * Real.sqrt X * Real.log X := by
  classical
  let T := progression X D a
  have hx (e : ℕ) (he : e ∈ T) : e ≤ X := by
    have h := mem_range.mp (mem_filter.mp he).1
    omega
  have hp : (∑ e ∈ T.filter Nat.Prime, ArithmeticFunction.vonMangoldt e) ≤
      ((T.filter Nat.Prime).card : ℝ) * Real.log X := calc
    _ ≤ ∑ _e ∈ T.filter Nat.Prime, Real.log X := by
      refine sum_le_sum fun e he => ?_
      have hprime := (mem_filter.mp he).2
      rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
      exact Real.log_le_log (by exact_mod_cast hprime.pos)
        (by exact_mod_cast hx e (mem_filter.mp he).1)
    _ = _ := by simp
  let U := T.filter fun e => ¬ e.Prime
  have hn : (∑ e ∈ U, ArithmeticFunction.vonMangoldt e) ≤ 2*Real.sqrt X*Real.log X := by
    have hglobal := Chebyshev.psi_sub_theta_le (x := (X : ℝ)) (by exact_mod_cast hX)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at hglobal
    refine le_trans ?_ hglobal
    rw [← Finset.sum_erase (s := U) (a := 0) (f := fun e => ArithmeticFunction.vonMangoldt e) (by simp)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro e he
    obtain ⟨hne, he⟩ := mem_erase.mp he
    obtain ⟨het,hen⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hx e het⟩,hen⟩
  change (∑ e ∈ T, _) ≤ _
  rw [← sum_filter_add_sum_filter_not T Nat.Prime]
  exact add_le_add hp hn

theorem progressionPrimeSupply (X D a : ℕ) (hX : 1 ≤ X) (E : ℝ)
    (hpsi : |(∑ e ∈ progression X D a, ArithmeticFunction.vonMangoldt e) -
       (X:ℝ)/D.totient| ≤ E) :
    (X:ℝ)/D.totient - E - 2*Real.sqrt X*Real.log X ≤
      (((progression X D a).filter Nat.Prime).card : ℝ) * Real.log X := by
  linarith only [(abs_le.mp hpsi).1, progressionMassUpper X D a hX]

/-- The choice of the sixteenth power follows the project's SizeBounds.boundedAP.
The conclusion estimates the full prime population of the residue class. -/
theorem primeMassAtSixteenthPower {C : ℝ} (hC : 0 ≤ C)
    (happ : ∀ q a X : ℕ, 0 < q → a.Coprime q → 2 ≤ X →
      |(∑ e ∈ progression X q a, ArithmeticFunction.vonMangoldt e) -
        (X:ℝ)/q.totient| ≤ C * Real.sqrt X * (Real.log (2*(q:ℝ)*X))^2) :
    ∃ K : ℕ, 0 < K ∧ 800 ≤ K ∧ ∀ q a : ℕ, 0 < q → a.Coprime q →
      let X := (K*q)^16
      (X:ℝ)/q.totient / 2 ≤
        (((progression X q a).filter Nat.Prime).card : ℝ) * Real.log X := by
  obtain ⟨K,hK⟩ := exists_nat_gt (800*(C+1))
  have hKpos : 0 < (K:ℝ) := by linarith
  refine ⟨K, by exact_mod_cast hKpos,
    by exact_mod_cast (show (800:ℝ) ≤ K by linarith), ?_⟩
  intro q a hq hc
  let R := K*q
  let X := R^16
  change (X:ℝ)/q.totient / 2 ≤ _
  have hkr : K ≤ R := Nat.le_mul_of_pos_right _ hq
  have hknat : 0 < K := by exact_mod_cast hKpos
  have hqr : q ≤ R := Nat.le_mul_of_pos_left _ hknat
  have hr : 800*(C+1) < (R:ℝ) := hK.trans_le (by exact_mod_cast hkr)
  have hr1 : 1 ≤ (R:ℝ) := by linarith
  have hrn : 2 ≤ R := by exact_mod_cast (show (2:ℝ) ≤ R by linarith)
  have hX : 2 ≤ X := le_trans hrn (Nat.le_self_pow (by decide) _)
  have hx : (X:ℝ) = (R:ℝ)^16 := by simp [X]
  have hsqrt : Real.sqrt (X:ℝ) = (R:ℝ)^8 := by
    rw [hx, show (R:ℝ)^16=((R:ℝ)^8)^2 by ring, Real.sqrt_sq (by positivity)]
  have hpr : (q.totient:ℝ) ≤ R := by exact_mod_cast ((Nat.totient_le q).trans hqr)
  have hmain : (R:ℝ)^15 ≤ (X:ℝ)/q.totient := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq), hx, pow_succ]
    exact mul_le_mul_of_nonneg_left hpr (by positivity)
  have hlR : Real.log (R:ℝ) ≤ R := Real.log_le_self (by positivity)
  have hlX : Real.log (X:ℝ) ≤ 16*(R:ℝ) := by rw [hx,Real.log_pow]; norm_num; linarith
  have hlq : Real.log (q:ℝ) ≤ R :=
    (Real.log_le_self (by positivity)).trans (by exact_mod_cast hqr)
  have hl2 : Real.log (2:ℝ) ≤ R :=
    (Real.log_le_self (by norm_num)).trans (by linarith)
  have hl : Real.log (2*(q:ℝ)*X) ≤ 18*R := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hl0 : 0 ≤ Real.log (2*(q:ℝ)*X) := by
    apply Real.log_nonneg
    exact_mod_cast (show 0 < 2*q*X by positivity)
  have hcount := progressionPrimeSupply X q a (by omega) _ (happ q a X hq hc hX)
  rw [hsqrt] at hcount
  have hpow := pow_le_pow_left₀ hl0 hl 2
  have herr := mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*(R:ℝ)^8 by positivity)
  have hrange := mul_le_mul_of_nonneg_left hlX (show 0 ≤ 2*(R:ℝ)^8 by positivity)
  have h9 : (R:ℝ)^9 ≤ (R:ℝ)^10 := pow_le_pow_right₀ hr1 (by decide)
  have h11 : (R:ℝ)^11 ≤ (R:ℝ)^15 := pow_le_pow_right₀ hr1 (by decide)
  have hbig := mul_lt_mul_of_pos_right hr (show 0 < (R:ℝ)^10 by positivity)
  linarith only [hmain, hcount, herr, hrange, hbig, h9, h11,
    show 0 ≤ C*(R:ℝ)^10 by positivity, show 0 ≤ (R:ℝ)^10 by positivity]

theorem primeAvoidingCubes {X D a Y : ℕ} (hX : 2 ≤ X) (hY : 0 < Y)
    (hsupply : ((X:ℝ)/D*(1/(Y:ℝ)^2) + Nat.sqrt (X+1))*Real.log X <
      (((progression X D a).filter Nat.Prime).card : ℝ) * Real.log X) :
    ∃ e : ℕ, e.Prime ∧ e ≤ X ∧ e ≡ a [MOD D] ∧
      ∀ l : ℕ, l.Prime → Y < l → ¬ l ∣ D → ¬ l^3 ∣ e+1 := by
  classical
  let L := Nat.sqrt (X+1)
  let T := (Ioc Y L).filter fun l => l.Prime ∧ ¬ l ∣ D
  have hT : T ⊆ Ioc Y L := filter_subset _ _
  have hTW : T ⊆ Ioc Y (max Y L) := fun l hl =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (hT hl)).1, (mem_Ioc.mp (hT hl)).2.trans (le_max_right _ _)⟩
  have hc (l) (hl : l ∈ T) : D.Coprime l :=
    ((mem_filter.mp hl).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hl).2.2).symm
  have hcard : T.card ≤ L :=
    (card_le_card hT).trans (by rw [Nat.card_Ioc]; omega)
  have hbad := cubeSieve_real_bound X D a Y (max Y L) T hY (le_max_left _ _) hTW hc
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hnot : ¬ ((progression X D a).filter Nat.Prime ⊆ T.biUnion (cubeHits X D a)) := by
    intro hsub
    have h1 : (((progression X D a).filter Nat.Prime).card : ℝ) ≤
        ((T.biUnion (cubeHits X D a)).card : ℝ) := by exact_mod_cast card_le_card hsub
    have h2 : (T.card : ℝ) ≤ (L:ℝ) := by exact_mod_cast hcard
    apply not_le_of_gt hsupply
    apply mul_le_mul_of_nonneg_right _ hlog
    exact (h1.trans hbad).trans (add_le_add_right h2 _)
  obtain ⟨e,he,hgood⟩ := Finset.not_subset.mp hnot
  obtain ⟨heprogress,hprime⟩ := mem_filter.mp he
  obtain ⟨heRange,heMod⟩ := mem_filter.mp heprogress
  have heX : e ≤ X := by have := mem_range.mp heRange; omega
  refine ⟨e,hprime,heX,heMod,?_⟩
  intro l hl hly hld hdiv
  have hcub : l^3 ≤ e+1 := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  have hpow : l^2 ≤ l^3 := Nat.pow_le_pow_right hl.pos (by decide)
  have hlsq : l ≤ L := Nat.le_sqrt.mpr (by
    simpa only [pow_two] using (show l^2 ≤ X+1 by omega))
  apply hgood
  apply mem_biUnion.mpr
  exact ⟨l, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hly,hlsq⟩,hl,hld⟩,
    mem_filter.mpr ⟨heRange,heMod,hdiv⟩⟩

theorem sieveWindow {K D a Y : ℕ} (hK : 800 ≤ K) (hD : 0 < D) (hY : 0 < Y)
    (hr : 8*Real.log (((K*D)^16:ℕ):ℝ) ≤ (Y:ℝ)^2)
    (hpop : let X := (K*D)^16
      (X:ℝ)/D.totient/2 ≤ (((progression X D a).filter Nat.Prime).card : ℝ)*Real.log X) :
    ∃ e : ℕ, e.Prime ∧ e ≤ (K*D)^16 ∧ e ≡ a [MOD D] ∧
      ∀ l : ℕ, l.Prime → Y < l → ¬ l ∣ D → ¬ l^3 ∣ e+1 := by
  let R := K*D
  let X := R^16
  have hkr : K ≤ R := Nat.le_mul_of_pos_right _ hD
  have hdr : D ≤ R := Nat.le_mul_of_pos_left _ (by omega : 0<K)
  have hrn : 800 ≤ R := hK.trans hkr
  have hR : (800:ℝ) ≤ R := by exact_mod_cast hrn
  have h1 : (1:ℝ) ≤ R := by linarith
  have hX : 2 ≤ X := (show 2 ≤ R by omega).trans (Nat.le_self_pow (by decide) _)
  have hx : (X:ℝ) = (R:ℝ)^16 := by simp [X]
  change 8*Real.log (X:ℝ) ≤ (Y:ℝ)^2 at hr
  have hy : 0 < (Y:ℝ)^2 := pow_pos (by exact_mod_cast hY) _
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hlog0 : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤X))
  have hlog : Real.log (X:ℝ) ≤ 16*(R:ℝ) := by
    rw [hx,Real.log_pow]; norm_num
    linarith [Real.log_le_self (show 0 ≤ (R:ℝ) by positivity)]
  have hroot : (Nat.sqrt (X+1):ℝ) ≤ 2*(R:ℝ)^8 := by
    have hxpos : 1 ≤ X := by omega
    have h : X+1 ≤ (2*R^8)^2 := by
      have hrw : (2*R^8)^2 = 4*X := by dsimp [X]; ring
      omega
    have hh := Nat.sqrt_le_sqrt h
    rw [pow_two, Nat.sqrt_eq] at hh
    exact_mod_cast hh
  have hmain : (R:ℝ)^15 ≤ (X:ℝ)/D := by
    have hdreal : (D:ℝ) ≤ (R:ℝ) := by exact_mod_cast hdr
    rw [le_div_iff₀ hd,hx,pow_succ]
    exact mul_le_mul_of_nonneg_left hdreal (by positivity)
  have hsmall : (1/(Y:ℝ)^2)*Real.log X ≤ 1/8 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ hy (by norm_num)]
    linarith
  have hexception : (X:ℝ)/D*(1/(Y:ℝ)^2)*Real.log X ≤ (X:ℝ)/D/8 := by
    rw [mul_assoc]
    convert mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (X:ℝ)/D by positivity) using 1; ring
  have hround : (Nat.sqrt (X+1):ℝ)*Real.log X ≤ (X:ℝ)/D/8 := by
    have hprod := mul_le_mul hroot hlog hlog0 (by positivity)
    have hbig := mul_le_mul_of_nonneg_right hR (show 0 ≤ (R:ℝ)^9 by positivity)
    have h10 : (R:ℝ)^10 ≤ (R:ℝ)^15 := pow_le_pow_right₀ h1 (by decide)
    linarith only [hprod,hbig,h10,hmain,show 0 ≤ (R:ℝ)^9 by positivity]
  have hphi : (X:ℝ)/D ≤ (X:ℝ)/D.totient :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.totient_pos.mpr hD)
      (by exact_mod_cast Nat.totient_le D)
  have hmainpos : 0 < (X:ℝ)/D := by positivity
  apply primeAvoidingCubes hX hY
  rw [add_mul]
  change (X:ℝ)/D.totient/2 ≤ _ at hpop
  linarith only [hexception,hround,hphi,hmainpos,hpop]

/-- A rough number of bounded size has small reciprocal prime mass.
This counting step follows SizeBounds.smallMass. -/
theorem roughMass {v Y base scale : ℕ} (hv : v ≠ 0) (hy : 0 < Y) (hb : 1 < base)
    (hY : base^scale ≤ Y) (hsize : v ≤ base^Y) (hr : ∀ q ∈ v.primeFactors, Y ≤ q) :
    (scale:ℝ)*(∑ q ∈ v.primeFactors, (1:ℝ)/q) ≤ 1 := by
  have hc : base^(scale*v.primeFactors.card) ≤ base^Y := by
    rw [pow_mul, ← Finset.prod_const]
    refine le_trans (Finset.prod_le_prod (fun q h => hY.trans (hr q h))) ?_
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (Nat.prod_primeFactors_dvd v)).trans hsize
  have hcard := (Nat.pow_le_pow_iff_right hb).mp hc
  have hm : (∑ q ∈ v.primeFactors, (1:ℝ)/q) ≤ (v.primeFactors.card:ℝ)*(1/(Y:ℝ)) := by
    calc
      _ ≤ ∑ _q ∈ v.primeFactors, (1:ℝ)/Y := by
        apply sum_le_sum
        intro q h
        exact one_div_le_one_div_of_le (by exact_mod_cast hy) (by exact_mod_cast hr q h)
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg scale)).trans ?_
  rw [← mul_assoc,mul_one_div,div_le_one (by exact_mod_cast hy)]
  exact_mod_cast hcard

/-- Extend a reduced residue class by fixing all small prime residues to one.
The progression and primorial estimates follow SizeBounds.selectPrime. -/
theorem selectCubeFreePrime {K d a : ℕ} (hK : 800 ≤ K)
    (hAP : ∀ q c : ℕ, 0 < q → c.Coprime q →
      let X := (K*q)^16
      (X:ℝ)/q.totient/2 ≤ (((progression X q c).filter Nat.Prime).card : ℝ)*Real.log X)
    (hd : 0<d) (ha : a.Coprime d) (bound scale : ℕ) :
    ∃ e Y : ℕ, bound < Y ∧ Y < e ∧ e.Prime ∧ e ≡ a [MOD d] ∧
      (∀ p, p.Prime → p ≤ Y → ¬ p ∣ d → e ≡ 1 [MOD p]) ∧
      (∀ l, l.Prime → Y < l → ¬ l^3 ∣ e+1) ∧
      ∀ v : ℕ, v ≠ 0 → v ≤ e+1 → (∀ q ∈ v.primeFactors,Y < q) →
        (scale:ℝ)*(∑ q ∈ v.primeFactors, (1:ℝ)/q) ≤ 1 := by
  classical
  let B := (8*K*d)^16
  let Y := bound + B^scale + 2000 + K*d
  let S := (range (Y+1)).filter fun p => p.Prime ∧ ¬ p ∣ d
  let F := ∏ p ∈ S, p
  have hK0 : 0 < K := by omega
  have hKD : 0 < K*d := Nat.mul_pos hK0 hd
  have hKDle : K*d ≤ Y := by dsimp [Y];omega
  have hdY : d ≤ Y := (Nat.le_mul_of_pos_left _ hK0).trans hKDle
  have hylarge : 2000 ≤ Y := by dsimp [Y];omega
  have hy : 0 < Y := by omega
  have hF : 0 < F := prod_pos (fun p hp => (mem_filter.mp hp).2.1.pos)
  have hdf : d.Coprime F := Nat.Coprime.prod_right
    (fun p hp => ((mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm)
  obtain ⟨k,hkd,hkf⟩ := Nat.chineseRemainder hdf a 1
  have hk : k.Coprime (d*F) :=
    Nat.Coprime.mul_right (hkd.gcd_eq.trans ha) (hkf.gcd_eq.trans (Nat.coprime_one_left _))
  have hFp : ∀ q, q.Prime → q ≤ Y → ¬q ∣ d → q ∣ F := by
    intro q hq hqY hqd
    exact dvd_prod_of_mem id (mem_filter.mpr ⟨mem_range.mpr (by omega),hq,hqd⟩ : q ∈ S)
  have hFbound : F ≤ 4^Y := by
    refine le_trans ?_ (primorial_le_four_pow Y)
    apply prod_le_prod_of_subset_of_one_le (f := id) _ (fun i hi _ => (mem_filter.mp hi).2.one_lt.le)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  have hFlog : Real.log (F:ℝ) ≤ Y*Real.log 4 := by
    have hb : (F:ℝ) ≤ (4:ℝ)^Y := by exact_mod_cast hFbound
    exact (Real.log_le_log (by exact_mod_cast hF) hb).trans_eq (Real.log_pow _ _)
  have hcut : 8*Real.log (((K*(d*F))^16:ℕ):ℝ) ≤ (Y:ℝ)^2 := by
    rw [← mul_assoc]
    push_cast
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)]
    norm_num
    have hkdLog : Real.log ((K:ℝ)*d) ≤ Y := (Real.log_le_self (by positivity)).trans
      (by exact_mod_cast hKDle)
    have hlog4 := Real.log_le_self (show (0:ℝ) ≤ 4 by norm_num)
    have h1 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg Y)
    have h2 := mul_le_mul_of_nonneg_right (show (2000:ℝ) ≤ Y by exact_mod_cast hylarge)
      (Nat.cast_nonneg Y)
    linarith only [hkdLog,hFlog,h1,h2,show 0 ≤ (Y:ℝ) by positivity]
  obtain ⟨e,hprime,hesize,hem,hfree⟩ :=
    sieveWindow hK (Nat.mul_pos hd hF) hy hcut (hAP (d*F) k (Nat.mul_pos hd hF) hk)
  have hecop : e.Coprime (d*F) := hem.gcd_eq.trans hk
  have heY : Y < e := by
    by_contra! hh
    apply (hprime.coprime_iff_not_dvd.mp hecop)
    by_cases he : e ∣ d
    · exact he.trans (dvd_mul_right _ _)
    · exact (hFp e hprime hh he).trans (dvd_mul_left _ _)
  refine ⟨e,Y,by dsimp [Y];omega,heY,hprime,(hem.of_dvd (dvd_mul_right _ _)).trans hkd,?_,?_,?_⟩
  · intro q hq hqy hqd
    exact ((hem.of_dvd (dvd_mul_left _ _)).trans hkf).of_dvd (hFp q hq hqy hqd)
  · intro l hl hly
    apply hfree l hl hly
    intro hldf
    rcases hl.dvd_mul.mp hldf with hld | hlf
    · exact (not_le_of_gt hly) ((Nat.le_of_dvd hd hld).trans hdY)
    · obtain ⟨p,hp,hdiv⟩ := (hl.prime.dvd_finsetProd_iff id).mp hlf
      have hpprime := (mem_filter.mp hp).2.1
      have heq : l=p := (Nat.prime_dvd_prime_iff_eq hl hpprime).mp hdiv
      have hpY := mem_range.mp (mem_filter.mp hp).1
      omega
  · intro v hv hvle hvrough
    have hb1 : 1 < 8*K*d := by nlinarith
    apply roughMass (Y := Y) (base := B) hv hy (one_lt_pow₀ hb1 (by decide))
      (by dsimp [Y];omega) _ (fun q h => (hvrough q h).le)
    have hKM : K*d ≤ (K*d)^Y := Nat.le_self_pow (by omega) _
    have hx : K*(d*F) ≤ (4*K*d)^Y := by
      rw [show 4*K*d=K*d*4 by ring,mul_pow,← mul_assoc]
      exact Nat.mul_le_mul hKM hFbound
    have hz : e ≤ ((4*K*d)^Y)^16 := hesize.trans (Nat.pow_le_pow_left hx _)
    have h2 : 2 ≤ (2^Y)^16 :=
      (Nat.le_self_pow (by omega : Y ≠ 0) 2).trans (Nat.le_self_pow (by decide) _)
    have heupper : e+1 ≤ ((8*K*d)^Y)^16 := by
      rw [show 8*K*d=2*(4*K*d) by ring,mul_pow,mul_pow]
      have := Nat.mul_le_mul h2 hz
      have := hprime.two_le
      omega
    exact hvle.trans (heupper.trans_eq (by dsimp [B]; rw [← pow_mul, ← pow_mul, Nat.mul_comm Y]))

/-- A direct interface for the project's GRH bound on the progression sum. -/
theorem selectFromProgressionError {C : ℝ} (hC : 0 < C)
    (happ : ∀ q a X : ℕ, 0 < q → a.Coprime q → 2 ≤ X →
      |(∑ e ∈ progression X q a, ArithmeticFunction.vonMangoldt e) -
        (X:ℝ)/q.totient| ≤ C * Real.sqrt X * (Real.log (2*(q:ℝ)*X))^2)
    {d a : ℕ} (hd : 0<d) (ha : a.Coprime d) (bound scale : ℕ) :
    ∃ e Y : ℕ, bound < Y ∧ Y < e ∧ e.Prime ∧ e ≡ a [MOD d] ∧
      (∀ p, p.Prime → p ≤ Y → ¬ p ∣ d → e ≡ 1 [MOD p]) ∧
      (∀ l, l.Prime → Y < l → ¬ l^3 ∣ e+1) ∧
      ∀ v : ℕ, v ≠ 0 → v ≤ e+1 → (∀ q ∈ v.primeFactors,Y < q) →
        (scale:ℝ)*(∑ q ∈ v.primeFactors, (1:ℝ)/q) ≤ 1 := by
  obtain ⟨K,_,hK,hAP⟩ := primeMassAtSixteenthPower hC.le happ
  exact selectCubeFreePrime hK hAP hd ha bound scale

end FirstRepairPrimeSupply

namespace FirstRepairAnalytic

theorem supply : FirstRepairTuned.PrimeSupply := by
  obtain ⟨C,hC,hpsi⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  obtain ⟨K,_,hK,hAP⟩ := FirstRepairPrimeSupply.primeMassAtSixteenthPower hC.le hpsi
  intro D a hD ha bound scale
  exact FirstRepairPrimeSupply.selectCubeFreePrime hK hAP hD ha bound scale

end FirstRepairAnalytic

/- Adapted from ExactSeedsAux.exactSeeds in RedASquareBudgetRoom. The network and the final prime now preserve extra residue and valuation conditions. -/
namespace FirstRepairSeeds
open Finset
open Conjectures.OddPerfect.SingleDeficitSeeds_aux
open Conjectures.OddPerfect.SizeBounds
open Conjectures.OddPerfect.ExactSeedsAux

set_option maxHeartbeats 5000000 in
theorem exactSeeds (supply : FirstRepairTuned.PrimeSupply) (j : ℕ) (hj : 0 < j) :
    ∃ n r s : ℕ, seed j n r ∧ s.Coprime n ∧ sig n = 2 * (n / r) * s ∧
    (∀ q ∈ s.primeFactors, j < q) ∧ (1000*j:ℕ)*mass s ≤ 3 ∧
    8*j*s+r ≤ 8*j*r ∧ r % 3=1 ∧
    (FirstRepairCriterion.sig (FirstRepairCriterion.forcedSquare s)).Coprime n := by
  classical
  obtain ⟨A,Qold,L,M,hset,hAcard,hOldprime,hOldgt,hLprime,hOldL,hModd,hM2,hvalOld,hordOld,hsmallOld,hPlo,hPhi,hmassA,hAmod⟩ := FirstRepairNetworkGlue.network j hj
  have hAprime : ∀ p ∈ A, p.Prime := fun p hp => (hset p hp).1
  have hAgt : ∀ p ∈ A, 2*j+2 < p := fun p hp => (hset p hp).2.1
  have hOldA : ∀ p ∈ A, p < Qold := fun p hp => (hset p hp).2.2
  have hL3 : 3 ≤ L := by omega
  have hjL : j < L := by omega
  have hAgt2 : ∀ p ∈ A, 2 < p := fun p hp => by have := hAgt p hp; omega
  have hAne2 : ∀ p ∈ A, p ≠ 2 := fun p hp => by have := hAgt2 p hp; omega
  have hAodd : ∀ p ∈ A, Odd p := fun p hp => (hAprime p hp).odd_of_ne_two (hAne2 p hp)
  have hLodd : Odd L := hLprime.odd_of_ne_two (by omega)
  have hL1even : Even (L - 1) := by obtain ⟨k, hk⟩ := hLodd; exact ⟨k, by omega⟩
  have hL1pos : 1 ≤ L - 1 := by omega
  have hLpos : 1 ≤ L := by omega
  let mA : ℕ := ∏ p ∈ A, p ^ (L - 1)
  let P1 : ℕ := ∏ p ∈ A, p
  have hmAne : mA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hAprime p hp).ne_zero
  have hP1ne : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hAprime p hp).ne_zero
  let paid := ∏ p ∈ A, p^L
  have hpaid : 0 < paid := Finset.prod_pos (fun p hp => pow_pos (hAprime p hp).pos _)
  have hcp : Qold.Coprime paid := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact (hOldprime.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt (hOldA p hp)) (Nat.le_of_dvd (hAprime p hp).pos hd))).pow_right L
  obtain ⟨Q,Y,hY,hQY,hQprime,hQpaid,havoidQ,hmassQ⟩ := selectPrime hpaid hcp
    (Qold + ∏ p ∈ A, ∑ i ∈ range L, p^i) M (1000*j) true
  have hbig : Qold < Y := by omega
  have hQgt : 16*j+2 < Q := by omega
  have hQgtA : ∀ p ∈ A, p < Q := fun p hp => by have := hOldA p hp;omega
  have hQpowmod (p) (hp : p ∈ A) : Q ≡ Qold [MOD p^L] := hQpaid.of_dvd (Finset.dvd_prod_of_mem (fun x => x^L) hp)
  have hval (p) (hp : p ∈ A) : (∑ i ∈ range M, Q^i).factorization p = L-1 := by
    apply transferVal (hAprime p hp) (geomPos (by omega)).ne' (geomPos (x := Qold) (by omega : 0<M)).ne' _ (hvalOld p hp)
    rw [Nat.sub_add_cancel hLprime.pos]
    exact Nat.ModEq.sum (fun i _ => (hQpowmod p hp).pow i)
  have hordQ (p) (hp : p ∈ A) (h) (hh : 1 ≤ h) (hjh : h ≤ j) : Q^h % p ≠ 1 := by
    have hmod := ((hQpowmod p hp).of_dvd (dvd_pow_self p hLprime.ne_zero)).pow h
    change Q^h % p = Qold^h % p at hmod
    rw [hmod]; exact hordOld p hp h hh hjh
  have hdpaid (p) (hp : p.Prime) (hd : p ∣ paid) : p ∈ A := by
    obtain ⟨q,hq,hdq⟩ := prime_dvd_prod_exists hp hd
    have heq := ((hAprime q hq).dvd_iff_eq hp.ne_one).mp (prime_dvd_pow_imp hp hdq)
    simpa only [← heq] using hq
  have hMpos : 1 ≤ M := le_trans (by norm_num) hM2
  have hM1 : 1 ≤ M - 1 := by omega
  have hM1ne : M - 1 ≠ 0 := Nat.one_le_iff_ne_zero.mp hM1
  have hMeven : Even (M - 1) := by obtain ⟨k, hk⟩ := hModd; exact ⟨k, by omega⟩
  have hQgt2 : 2 < Q := by omega
  have hQodd : Odd Q := hQprime.odd_of_ne_two (by omega)
  have hkey (p) (hp : p ∈ A) : p^(L-1) ∣ ∑ i ∈ range M, Q^i := by
    apply ((hAprime p hp).pow_dvd_iff_le_factorization (geomPos (x := Q) (by omega : 0 < M)).ne').2
    exact (hval p hp).ge
  have hmAdvd : mA ∣ ∑ i ∈ Finset.range M, Q ^ i := by
    apply prod_dvd_of_coprime_nat
    · intro p hp q hq hpq
      have hp1 : p ≠ 1 := by have := (hAprime p hp).one_lt; omega
      have hcopq : p.Coprime q := by
        rw [Nat.Prime.coprime_iff_not_dvd (hAprime p hp)]
        intro h
        exact hpq (((hAprime q hq).dvd_iff_eq hp1).mp h).symm
      exact hcopq.pow (L - 1) (L - 1)
    · intro p hp
      exact hkey p hp
  let sigQ : ℕ := ∑ i ∈ Finset.range M, Q ^ i
  let sigA : ℕ := ∏ p ∈ A, ∑ i ∈ Finset.range L, p ^ i
  have hsigQ1 : 1 ≤ sigQ := by
    have hmem : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => Q ^ i) (fun i _ => Nat.zero_le _) hmem
    simpa using this
  have hsigA1 : 1 ≤ sigA := by
    apply Finset.one_le_prod
    intro p _
    have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => p ^ i) (fun i _ => Nat.zero_le _) hmem
    simpa using this
  have hsigQpos : 0 < sigQ := lt_of_lt_of_le Nat.zero_lt_one hsigQ1
  have hsigApos : 0 < sigA := lt_of_lt_of_le Nat.zero_lt_one hsigA1
  let modE : ℕ := Q ^ (M - 1)
  let modF := (4*P1) * j.factorial
  have hcF : Q.Coprime modF := by
    apply Nat.Coprime.mul_right _ (hQprime.coprime_factorial_of_lt (by omega))
    apply Nat.Coprime.mul_right
    · rw [hQprime.coprime_iff_not_dvd]
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 4) h
      omega
    · apply Nat.Coprime.prod_right
      intro p hp
      rw [hQprime.coprime_iff_not_dvd]
      intro hd
      have := Nat.le_of_dvd (hAprime p hp).pos hd
      have := hQgtA p hp
      omega
  have hFne : modF ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hP1ne) (Nat.factorial_ne_zero j)
  let B : ℕ := sigQ * sigA + Q + A.sup id + 16 * j + 2
  obtain ⟨old,told,holdgt,holdprime,holdF,holdt,holdQt⟩ := eulerSource (B := B) hQprime hM1 hFne hcF
  let fullMod := Q^M*modF
  have hfullpos : 0 < fullMod := Nat.mul_pos (pow_pos hQprime.pos _) (Nat.pos_of_ne_zero hFne)
  have holdcop : old.Coprime fullMod := by
    apply Nat.Coprime.mul_right _ (holdF.gcd_eq.trans (Nat.coprime_one_left _))
    apply Nat.Coprime.pow_right
    exact holdprime.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hQprime.pos hd; dsimp [B] at holdgt;omega)
  obtain ⟨w,hw⟩ := hmAdvd
  change sigQ = mA*w at hw
  have hmAdvd : mA ∣ sigQ := ⟨w,hw⟩
  have hmw : w ≠ 0 := by rintro rfl; simp [hw] at hsigQpos
  have hnodA (q) (hp : q.Prime) (hq : q < L) : ¬ q ∣ sigA := by
    intro hd
    obtain ⟨p,hpA,hdp⟩ := prime_dvd_prod_exists hp hd
    exact noSmallCyclo hp hLprime hq (hAprime p hpA).pos hdp
  have hnq : ¬ Q ∣ sigQ := by
    intro hd
    have hx := dvd_pow_sub_one_of_dvd_geom hQprime.pos hd
    have hy := (dvd_pow_self Q (by omega : M ≠ 0))
    have hz := Nat.dvd_sub hy hx
    have hpos := pow_pos hQprime.pos M
    rw [show Q^M-(Q^M-1)=1 by omega] at hz
    exact hQprime.not_dvd_one hz
  have ha (p) (hp : p ∈ A) : ¬ p ∣ w := by
    have hh := hval p hp
    change sigQ.factorization p = _ at hh
    rw [hw,Nat.factorization_mul hmAne hmw,Finsupp.add_apply,
      show mA.factorization p = L-1 from prodFac _ hAprime hp] at hh
    intro hd
    have hf := (hAprime p hp).factorization_pos_of_dvd hmw hd
    omega
  have hnQA : ¬ Q ∣ sigA := by intro hd;have := Nat.le_of_dvd hsigApos hd;change Qold+sigA < Y at hY; omega
  let f := w*sigA
  have hf0 : f ≠ 0 := mul_ne_zero hmw hsigApos.ne'
  have hminor (p : ℕ) (hp : p.Prime) (hsmall : p ≤ j ∨ p ≤ 3) : ¬ p ∣ f := by
    intro hd
    have hbound : p < L := by rcases hsmall with hh | hh <;> omega
    have hYp : p ≤ Y := by rcases hsmall with hh | hh <;> omega
    rcases hp.dvd_mul.mp hd with hh | hh
    · have hpaidp : ¬ p ∣ paid := by
        intro h
        have := hAgt p (hdpaid p hp h)
        rcases hsmall with h | h <;> omega
      have hplus : p ∣ Q+1 := havoidQ p hp hYp hpaidp
      have hdq : p ∣ sigQ := hw ▸ hh.trans (dvd_mul_left w mA)
      exact oddGeom hModd hp hplus hdq
    · exact hnodA p hp hbound hh
  have hffull : f.Coprime fullMod := by
    have hfQ : f.Coprime Q := hQprime.coprime_iff_not_dvd.mpr (fun hd => by
      rcases hQprime.dvd_mul.mp hd with h | h
      · exact hnq (hw ▸ h.trans (dvd_mul_left w mA))
      · exact hnQA h) |>.symm
    have h2 : f.Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (hminor 2 Nat.prime_two (Or.inr (by decide)))).symm
    apply Nat.Coprime.mul_right (hfQ.pow_right M)
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.mul_right (h2.pow_right 2)
      apply Nat.Coprime.prod_right
      intro p hp
      apply Nat.Coprime.symm
      apply (hAprime p hp).coprime_iff_not_dvd.mpr
      intro hd
      rcases (hAprime p hp).dvd_mul.mp hd with h | h
      · exact ha p hp h
      · exact hnodA p (hAprime p hp) ((hOldA p hp).trans hOldL) h
    · apply Nat.coprime_of_dvd
      intro p hp hpf hfac
      exact hminor p hp (Or.inl (hp.dvd_factorial.mp hfac)) hpf
  let S := insert Q A
  have hQout : Q ∉ A := fun h => (lt_irrefl Q) (hQgtA Q h)
  have hSpr (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases mem_insert.mp hp with rfl | hp
    · exact hQprime
    · exact hAprime p hp
  have hQ3 : Q % 3 = 2 := by
    have h3paid : ¬ 3 ∣ paid := by
      intro h
      have := hAgt 3 (hdpaid 3 (by decide) h)
      omega
    have h3Q : 3 ∣ Q+1 := havoidQ 3 (by decide) (by omega) h3paid
    omega
  let H := 2 * ∏ p ∈ S, p*(p-1)
  have hH : 0 < H := by
    apply Nat.mul_pos (by decide) (prod_pos _)
    intro p hp
    have h := (hSpr p hp).one_lt
    exact Nat.mul_pos (by omega) (by omega)
  have hevenH : Even H := ⟨∏ p ∈ S, p*(p-1), by dsimp [H]; omega⟩
  have hdivH (p : ℕ) (hp : p ∈ S) : p*(p-1) ∣ H :=
    (dvd_prod_of_mem (fun q : ℕ => q*(q-1)) hp).trans (dvd_mul_left _ 2)
  obtain ⟨e,Z,hZ,heZ,heprime,heold,hvaluation,hfixedSmall,havoidE,hcube,hmassE⟩ :=
    FirstRepairTuned.tunedEuler supply hfullpos holdcop hffull hH B (1000*j)
  have he3 : e % 3=1 := by
    by_cases h3F : 3 ∣ modF
    · exact (((heold.of_dvd (dvd_mul_left modF (Q^M))).trans holdF).of_dvd h3F :
        e ≡ 1 [MOD 3])
    · have h3full : ¬ 3 ∣ fullMod := by
        intro hh
        rcases Nat.prime_three.dvd_mul.mp hh with h | h
        · have heq := (hQprime.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.prime_three.dvd_of_dvd_pow h)
          omega
        · exact h3F h
      have h3f : 3 ∉ f.primeFactors :=
        fun h => hminor 3 (by decide) (Or.inr (by decide)) (Nat.dvd_of_mem_primeFactors h)
      have h3Z : 3 ≤ Z := by dsimp [B] at hZ; omega
      exact (havoidE 3 (by decide) h3Z h3full h3f : e ≡ 1 [MOD 3])
  have hegt : B < e := by omega
  have hemodF : e ≡ 1 [MOD modF] := (heold.of_dvd (dvd_mul_left _ _)).trans holdF
  have heplus := (heold.of_dvd (dvd_mul_right (Q^M) modF)).add_right 1
  have hdM : modE ∣ Q^M := pow_dvd_pow Q (by omega)
  obtain ⟨t,het⟩ := (heplus.dvd_iff hdM).mpr (show modE ∣ old+1 from ⟨told,holdt⟩)
  have hQt : ¬ Q ∣ t := by
    intro hh
    have heM : Q^M = modE*Q := by change Q^M=Q^(M-1)*Q; nth_rw 1 [←Nat.sub_add_cancel hMpos];rw [pow_succ]
    have hd : Q^M ∣ e+1 := by rw [het,heM];exact Nat.mul_dvd_mul_left _ hh
    have hh := (heplus.dvd_iff (dvd_refl _)).mp hd
    rw [holdt,heM] at hh
    exact holdQt (Nat.dvd_of_mul_dvd_mul_left (pow_pos hQprime.pos _) hh)
  have hegtB : sigQ * sigA < e := by omega
  have hegtQ : Q < e := by omega
  have hegtA : ∀ p ∈ A, p < e := fun p hp => by
    have : p ≤ A.sup id := Finset.le_sup (f := id) hp
    omega
  have hegt2 : 2 < e := by omega
  have he_ne_Q : e ≠ Q := by omega
  have he_notA : e ∉ A := fun h => by have := hegtA e h; omega
  have he_odd : Odd e := heprime.odd_of_ne_two (by omega)
  have hmodEdvd : modE ∣ e+1 := ⟨t,het⟩
  have hQdvd_e : Q ∣ e + 1 := (dvd_pow_self Q hM1ne).trans hmodEdvd
  have he4 : e % 4 = 1 := by
    have hd4 : 4 ∣ modF := (dvd_mul_right 4 P1).trans (dvd_mul_right _ _)
    exact (Nat.ModEq.of_dvd hd4 hemodF : e % 4 = 1 % 4)
  have he_modp (p) (hp : p ∈ A) : e ≡ 1 [MOD p] := Nat.ModEq.of_dvd
    ((Finset.dvd_prod_of_mem id hp).trans ((dvd_mul_left P1 4).trans (dvd_mul_right _ _))) hemodF
  let n : ℕ := e * Q ^ (M - 1) * mA
  have hnne : n ≠ 0 := by
    dsimp only [n]
    exact mul_ne_zero (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne
  have hpf : n.primeFactors = insert e (insert Q A) := by
    have h1 : n.primeFactors = (e * Q ^ (M - 1)).primeFactors ∪ mA.primeFactors :=
      Nat.primeFactors_mul (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne
    have h2 : (e * Q ^ (M - 1)).primeFactors = e.primeFactors ∪ (Q ^ (M - 1)).primeFactors :=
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
  have hpfcard : n.primeFactors.card = A.card + 2 := by
    have h1 : e ∉ insert Q A := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨he_ne_Q, he_notA⟩
    have h2 : Q ∉ A := fun h => by have := hQgtA Q h; omega
    rw [hpf, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
  have hfac : n.factorization = e.factorization + (Q ^ (M - 1)).factorization + mA.factorization := by
    dsimp only [n]
    rw [Nat.factorization_mul (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne,
        Nat.factorization_mul heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)]
  have hfac_e : n.factorization e = 1 := by
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization e = 1 := heprime.factorization_self
    have h2 : (Q ^ (M - 1)).factorization e = 0 := by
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
  have hfac_Q : n.factorization Q = M - 1 := by
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization Q = 0 := by
      by_contra h
      exact he_ne_Q (heprime.eq_of_factorization_pos h)
    have h2 : (Q ^ (M - 1)).factorization Q = M - 1 := Nat.factorization_pow_self hQprime
    have h3 : mA.factorization Q = 0 := by
      dsimp only [mA]
      rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hAprime p hp).ne_zero)]
      apply Finset.sum_eq_zero
      intro p hp
      rw [factorization_pow_apply]
      have hne : p ≠ Q := by have := hQgtA p hp; omega
      have h0 : p.factorization Q = 0 := by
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
    have h2 : (Q ^ (M - 1)).factorization p = 0 := by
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
            simp only [ite_true]
            exact (hAprime q hq).factorization_self
          · simp only [hqp, ite_false]
            by_contra h
            exact hqp ((hAprime q hq).eq_of_factorization_pos h)
        rw [hsum3, Finset.sum_ite_eq' A p (fun _ => 1)]
        simp [hp]
      rw [hsum2, mul_one]
    omega
  have hsig : sig n = (e + 1) * sigQ * sigA := by
    rw [sig]
    have hsumid : n.divisors.sum id = ∑ d ∈ n.divisors, d := rfl
    rw [hsumid, Nat.sum_divisors hnne, hpf]
    have h1 : e ∉ insert Q A := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨he_ne_Q, he_notA⟩
    have h2 : Q ∉ A := fun h => by have := hQgtA Q h; omega
    rw [Finset.prod_insert h1, Finset.prod_insert h2]
    rw [hfac_e, hfac_Q, Nat.sub_add_cancel hMpos]
    have hA : ∏ p ∈ A, ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k =
        ∏ p ∈ A, ∑ k ∈ Finset.range L, p ^ k := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hfac_p p hp, Nat.sub_add_cancel hLpos]
    rw [hA]
    dsimp only [sigQ, sigA]
    have he1 : (∑ k ∈ Finset.range (1 + 1), e ^ k) = e + 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    rw [he1]
    ring
  have hn_eq : n = e * (Q ^ (M - 1) * mA) := by dsimp only [n]; ring
  have hndvd : n ∣ e * sig n := by
    have hcopQmA : (Q ^ (M - 1)).Coprime mA := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hcopQ : Q.Coprime p := by
        rw [Nat.Prime.coprime_iff_not_dvd hQprime]
        intro h
        have := Nat.le_of_dvd (hAprime p hp).pos h
        have := hQgtA p hp
        omega
      exact hcopQ.pow (M - 1) (L - 1)
    have hmodEdvd' : Q ^ (M - 1) ∣ e + 1 := hmodEdvd
    have hmAdvd' : mA ∣ sigQ := hmAdvd
    have hdvd : Q ^ (M - 1) * mA ∣ (e + 1) * sigQ :=
      hcopQmA.mul_dvd_of_dvd_of_dvd (hmodEdvd'.trans (dvd_mul_right (e + 1) sigQ))
        (hmAdvd'.trans (dvd_mul_left sigQ (e + 1)))
    have hdvd2 : Q ^ (M - 1) * mA ∣ sig n := by
      rw [hsig]
      exact hdvd.trans (dvd_mul_right ((e + 1) * sigQ) sigA)
    have hndvd2 : e * (Q ^ (M - 1) * mA) ∣ e * sig n := Nat.mul_dvd_mul_left e hdvd2
    rwa [← hn_eq] at hndvd2
  have hnndvd : ¬ n ∣ sig n := by
    intro h
    have he1 : e ∣ sig n := by
      have : e ∣ n := by rw [hn_eq]; exact dvd_mul_right e _
      exact this.trans h
    rw [hsig] at he1
    rcases heprime.dvd_mul.mp he1 with h | h
    · rcases heprime.dvd_mul.mp h with h | h
      · have : e ∣ 1 := by
          have := Nat.dvd_sub h (dvd_refl e)
          rwa [show e + 1 - e = 1 by omega] at this
        have := Nat.le_of_dvd (by norm_num) this
        have := heprime.one_lt
        omega
      · have := Nat.le_of_dvd hsigQpos h
        have : sigQ ≤ sigQ * sigA := Nat.le_mul_of_pos_right sigQ hsigApos
        omega
    · have := Nat.le_of_dvd hsigApos h
      have : sigA ≤ sigQ * sigA := by
        rw [mul_comm sigQ sigA]
        exact Nat.le_mul_of_pos_right sigA hsigQpos
      omega
  have hsigQ_cast : (sigQ : ℝ) = ∑ i ∈ Finset.range M, (Q : ℝ) ^ i := by
    dsimp only [sigQ]
    push_cast
    rfl
  have hsigA_cast : (sigA : ℝ) = ∏ p ∈ A, ∑ i ∈ Finset.range L, (p : ℝ) ^ i := by
    dsimp only [sigA]
    push_cast
    rfl
  have hmA_cast : (mA : ℝ) = ∏ p ∈ A, (p : ℝ) ^ (L - 1) := by
    dsimp only [mA]
    push_cast
    rfl
  have hn_cast : (n : ℝ) = (e : ℝ) * (Q : ℝ) ^ (M - 1) * (mA : ℝ) := by
    dsimp only [n]
    push_cast
    ring
  have habund : (sig n : ℝ) / (n : ℝ) =
      ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) := by
    rw [hsig, hn_cast]
    have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast heprime.ne_zero
    have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQprime.ne_zero
    have hmA0 : (mA : ℝ) ≠ 0 := by exact_mod_cast hmAne
    push_cast
    field_simp
  have hG : (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) ≤ 1 + 1 / ((Q : ℝ) - 1) := by
    rw [hsigQ_cast]
    have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (by omega : 1 < Q)
    have hpos : 0 < (Q : ℝ) - 1 := by linarith
    have hgeom : (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ M - 1 :=
      geom_sum_mul (Q : ℝ) M
    have hle : (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) ≤ (Q : ℝ) ^ M / ((Q : ℝ) - 1) := by
      rw [le_div_iff₀ hpos]
      have : (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) ≤ (Q : ℝ) ^ M := by
        rw [hgeom]
        exact sub_le_iff_le_add.mpr (le_add_of_nonneg_right zero_le_one)
      exact this
    calc (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) / (Q : ℝ) ^ (M - 1)
        ≤ ((Q : ℝ) ^ M / ((Q : ℝ) - 1)) / (Q : ℝ) ^ (M - 1) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = (Q : ℝ) / ((Q : ℝ) - 1) := by
          have hQpow : (Q : ℝ) ^ M = (Q : ℝ) ^ (M - 1) * (Q : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hMpos]
          rw [hQpow]
          field_simp
      _ = 1 + 1 / ((Q : ℝ) - 1) := by field_simp; ring
  have hG1 : 1 ≤ (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) := by
    rw [hsigQ_cast]
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    rw [le_div_iff₀ (by positivity)]
    have hmem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun i => (Q : ℝ) ^ i) (fun i _ => by positivity) hmem
    rw [one_mul]
    exact hsingle
  have hE1 : ((e : ℝ) + 1) / (e : ℝ) ≤ 1 + 1 / (16 * (j : ℝ)) := by
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hj : (0 : ℝ) < j := by exact_mod_cast hj
    have hsplit : ((e : ℝ) + 1) / (e : ℝ) = 1 + 1 / (e : ℝ) := by field_simp
    rw [hsplit]
    have hle : 1 / (e : ℝ) ≤ 1 / (16 * (j : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos (by norm_num) hj)
        (by exact_mod_cast (by omega : 16 * j ≤ e))
    exact add_le_add_right hle 1
  have hE1' : 1 ≤ ((e : ℝ) + 1) / (e : ℝ) := by
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    rw [le_div_iff₀ he0, one_mul]
    exact le_add_of_nonneg_right zero_le_one
  have hG_bound : (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) ≤ 1 + 1 / (16 * (j : ℝ)) := by
    have hle : 1 / ((Q : ℝ) - 1) ≤ 1 / (16 * (j : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h1 : 16 * j + 1 ≤ Q := by omega
      have hcast : ((16 * j + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h1
      push_cast at hcast
      exact le_sub_iff_add_le.mpr hcast
    exact le_trans hG (add_le_add_right hle 1)
  have hPA : (sigA : ℝ) / (mA : ℝ) = ∏ p ∈ A, ∑ i ∈ Finset.range L, (1 : ℝ) / (p : ℝ) ^ i := by
    rw [hsigA_cast, hmA_cast, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by have := hAgt2 p hp; omega : 0 < p)
    have h := geom_div_pow hp0 L (by omega)
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div_pow]
  have hPA0 : 0 ≤ (sigA : ℝ) / (mA : ℝ) := by
    rw [hPA]
    apply Finset.prod_nonneg
    intro p hp
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hubStrong : (sig n : ℝ) / (n : ℝ) ≤ 2-1/(4*(j:ℝ)) := by
    rw [habund]
    have hPA' : (sigA : ℝ) / (mA : ℝ) < 2 - 1 / (2 * (j : ℝ)) := by rw [hPA]; exact hPhi
    have hE0 : 0 ≤ ((e : ℝ) + 1) / (e : ℝ) :=
      div_nonneg (by positivity) (Nat.cast_nonneg e)
    have hG0 : 0 ≤ (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) :=
      div_nonneg (Nat.cast_nonneg sigQ) (by positivity)
    have hb0 : 0 ≤ 1 + 1 / (16 * (j : ℝ)) := by
      have h16 : 0 ≤ 16 * (j : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg j)
      have : 0 ≤ 1 / (16 * (j : ℝ)) := div_nonneg (by norm_num) h16
      exact add_nonneg zero_le_one this
    have h1 : ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) ≤
        (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) :=
      mul_le_mul hE1 hG_bound hG0 hb0
    have h2a : ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) ≤
        ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * (2 - 1 / (2 * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hPA') (mul_nonneg hE0 hG0)
    have h2b : 0 ≤ 2 - 1 / (2 * (j : ℝ)) := le_of_lt (lt_of_le_of_lt hPA0 hPA')
    have h2 : ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) ≤
        (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) * (2 - 1 / (2 * (j : ℝ))) :=
      le_trans h2a (mul_le_mul_of_nonneg_right h1 h2b)
    have hkey2 : (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) * (2 - 1 / (2 * (j : ℝ))) ≤ 2-1/(4*(j:ℝ)) := by
      have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hjid : (1 : ℝ) / (2 * (j : ℝ)) = 8 * (1 / (16 * (j : ℝ))) := by field_simp; ring
      rw [hjid,show (1:ℝ)/(4*(j:ℝ))=4*(1/(16*(j:ℝ))) by field_simp;ring]
      set t : ℝ := 1 / (16 * (j : ℝ))
      have ht : 0 < t := by positivity
      have hid : (1 + t) * (1 + t) * (2 - 8 * t) = 2 - 4 * t - 14 * t ^ 2 - 8 * t ^ 3 := by ring
      rw [hid]
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have ht3 : 0 ≤ t ^ 3 := by positivity
      linarith
    calc ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ))
        ≤ (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) * (2 - 1 / (2 * (j : ℝ))) := h2
      _ ≤ 2-1/(4*(j:ℝ)) := hkey2
  have hub : (sig n : ℝ)/(n:ℝ) < 2 := by
    have hh : (0:ℝ)<1/(4*(j:ℝ)) := by positivity
    linarith only [hubStrong,hh]
  have hlb : (2 - 1 / (j : ℝ)) < (sig n : ℝ) / (n : ℝ) := by
    rw [habund]
    have hPA' : (2 - 1 / (j : ℝ)) < (sigA : ℝ) / (mA : ℝ) := by rw [hPA]; exact hPlo
    have h2 : 1 ≤ ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) :=
      one_le_mul_of_one_le_of_one_le hE1' hG1
    have h1 : (sigA : ℝ) / (mA : ℝ) ≤
        ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) :=
      le_trans (le_of_eq (one_mul _).symm) (mul_le_mul_of_nonneg_right h2 hPA0)
    exact lt_of_lt_of_le hPA' h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hnne)
  have hsig_lt : sig n < 2 * n := by
    have h := (div_lt_iff₀ hn0).mp hub
    have h2 : (sig n : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; exact h
    exact_mod_cast h2
  have hsig_gt : n < sig n := by
    have h := (lt_div_iff₀ hn0).mp hlb
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hle : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one hj0]; exact hj1
    have hge1 : (1 : ℝ) ≤ 2 - 1 / (j : ℝ) := by
      have : 2 - 1 / (j : ℝ) = 1 + (1 - 1 / (j : ℝ)) := by ring
      rw [this]
      exact le_add_of_nonneg_right (sub_nonneg.mpr hle)
    have h1 : (n : ℝ) ≤ (2 - 1 / (j : ℝ)) * (n : ℝ) :=
      calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ (2 - 1 / (j : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hge1 hn0.le
    have h2 : (n : ℝ) < (sig n : ℝ) := lt_of_le_of_lt h1 h
    exact_mod_cast h2
  have hjdef : j * (2 * n - sig n) < n := by
    have h := (lt_div_iff₀ hn0).mp hlb
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h3 : (2 - 1 / (j : ℝ)) * (n : ℝ) < (sig n : ℝ) := h
    have h4 : (j : ℝ) * ((2 - 1 / (j : ℝ)) * (n : ℝ)) < (j : ℝ) * (sig n : ℝ) :=
      mul_lt_mul_of_pos_left h3 hj0
    have h5 : (j : ℝ) * ((2 - 1 / (j : ℝ)) * (n : ℝ)) = (2 * (j : ℝ) - 1) * (n : ℝ) := by
      field_simp
    rw [h5] at h4
    have h2 : (2 * (j : ℝ) - 1) * (n : ℝ) < (j : ℝ) * (sig n : ℝ) := h4
    have h6 : (2 * j - 1) * n < j * sig n := by
      have hc : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]
        push_cast
        ring
      have h2' : ((2 * j - 1 : ℕ) : ℝ) * (n : ℝ) < (j : ℝ) * (sig n : ℝ) := by
        rw [hc]
        exact h2
      exact_mod_cast h2'
    have h7 : (2 * j - 1) * n = 2 * j * n - n := by rw [Nat.sub_mul, one_mul]
    have h8 : j * (2 * n - sig n) = 2 * j * n - j * sig n := by
      rw [Nat.mul_sub_left_distrib]
      ring
    omega
  have hodd_n : Odd n := by
    dsimp only [n]
    exact (he_odd.mul hQodd.pow).mul (odd_prod fun p hp => (hAodd p hp).pow)
  have heuler : ∃ e' a s : ℕ, e'.Prime ∧ e' % 4 = 1 ∧ e'.Coprime s ∧ n = e' ^ (4 * a + 1) * s ^ 2 := by
    refine ⟨e, 0, Q ^ ((M - 1) / 2) * ∏ p ∈ A, p ^ ((L - 1) / 2), heprime, he4, ?_, ?_⟩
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
      have h1 : (M - 1) / 2 * 2 = M - 1 := by obtain ⟨k, hk⟩ := hMeven; omega
      have h2 : (L - 1) / 2 * 2 = L - 1 := by obtain ⟨k, hk⟩ := hL1even; omega
      have hs : (Q ^ ((M - 1) / 2) * ∏ p ∈ A, p ^ ((L - 1) / 2)) ^ 2 =
          Q ^ (M - 1) * ∏ p ∈ A, p ^ (L - 1) := by
        rw [mul_pow]
        have hA2 : (∏ p ∈ A, p ^ ((L - 1) / 2)) ^ 2 = ∏ p ∈ A, p ^ (L - 1) := by
          rw [← Finset.prod_pow]
          apply Finset.prod_congr rfl
          intro p hp
          rw [← pow_mul, h2]
        have hQ2 : (Q ^ ((M - 1) / 2)) ^ 2 = Q ^ (M - 1) := by rw [← pow_mul, h1]
        rw [hA2, hQ2]
      have he1 : e ^ (4 * 0 + 1) = e := by norm_num
      rw [hs, he1]
      ring
  have hjn : j < n := by
    have hpos : 0 < Q ^ (M - 1) * mA :=
      mul_pos (pow_pos (by have := hQprime.one_lt; omega) _) (Nat.pos_of_ne_zero hmAne)
    have h1 : e ≤ n := by
      dsimp only [n]
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right e hpos
    omega
  have hcapq : ∀ q ∈ n.primeFactors,
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
        ∃ h ∈ Finset.Icc 1 j, p ^ h % q = 1) → q = Q ∧ 2 ≤ j := by
    intro q hq ⟨p, hp, hpq, hdvd, ⟨h, hh, hord⟩⟩
    have hq' : q = e ∨ q = Q ∨ q ∈ A := by
      rw [hpf] at hq
      simpa using hq
    have hp' : p = e ∨ p = Q ∨ p ∈ A := by
      rw [hpf] at hp
      simpa using hp
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhj : h ≤ j := (Finset.mem_Icc.mp hh).2
    have hL_gt_h : h < L := by omega
    rcases hq' with hqe | hqQ | hqA
    · rw [hqe] at hdvd hord hpq
      rcases hp' with hpe | hpQ | hpA
      · rw [hpe] at hpq
        exact absurd rfl hpq
      · rw [hpQ] at hdvd hord hpq
        exfalso
        rw [hfac_Q] at hdvd
        rw [sig_prime_pow hQprime] at hdvd
        rw [Nat.sub_add_cancel hMpos] at hdvd
        have := Nat.le_of_dvd hsigQpos hdvd
        have : sigQ ≤ sigQ * sigA := Nat.le_mul_of_pos_right sigQ hsigApos
        omega
      · exfalso
        rw [hfac_p p hpA] at hdvd
        rw [sig_prime_pow (hAprime p hpA)] at hdvd
        rw [Nat.sub_add_cancel hLpos] at hdvd
        have hle1 : ∑ k ∈ Finset.range L, p ^ k ≤ sigA := by
          apply Finset.single_le_prod (f := fun q => ∑ k ∈ Finset.range L, q ^ k)
          · intro q _
            have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
            have := Finset.single_le_sum (f := fun k => q ^ k) (fun k _ => Nat.zero_le _) hmem
            simpa using this
          · exact hpA
        have hsumpos : 0 < ∑ k ∈ Finset.range L, p ^ k := by
          have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
          have := Finset.single_le_sum (f := fun k => p ^ k) (fun k _ => Nat.zero_le _) hmem
          have h1 : 1 ≤ ∑ k ∈ Finset.range L, p ^ k := by simpa using this
          omega
        have := Nat.le_of_dvd hsumpos hdvd
        have : sigA ≤ sigQ * sigA := by
          rw [mul_comm sigQ sigA]
          exact Nat.le_mul_of_pos_right sigA hsigQpos
        omega
    · rw [hqQ] at hdvd hord hpq
      rcases hp' with hpe | hpQ | hpA
      · rw [hpe] at hdvd hord hpq
        refine ⟨hqQ, ?_⟩
        by_contra hj1
        have hh1' : h = 1 := by omega
        rw [hfac_e] at hdvd
        rw [sig_prime_pow heprime] at hdvd
        have h1 : ∑ k ∈ Finset.range (1 + 1), e ^ k = e + 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
          ring
        rw [h1] at hdvd
        have hmod1 : e ≡ 1 [MOD Q] := by
          show e % Q = 1 % Q
          have h2 : e ^ h % Q = 1 := hord
          rw [hh1', pow_one] at h2
          rw [h2, Nat.mod_eq_of_lt (by have := hQgt2; omega)]
        have hmod2 : (e + 1) % Q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hmod3 : (e + 1) % Q = 2 % Q :=
          hmod1.add (Nat.ModEq.refl (1 : ℕ))
        have hmod4 : (2 : ℕ) % Q = 0 := by rw [← hmod3, hmod2]
        have h5 : Q ∣ 2 := Nat.dvd_of_mod_eq_zero hmod4
        have := Nat.le_of_dvd (by norm_num) h5
        omega
      · rw [hpQ] at hpq
        exact absurd rfl hpq
      · exfalso
        rw [hfac_p p hpA] at hdvd
        rw [sig_prime_pow (hAprime p hpA)] at hdvd
        rw [Nat.sub_add_cancel hLpos] at hdvd
        have hdvd2 : Q ∣ p ^ L - 1 :=
          dvd_pow_sub_one_of_dvd_geom (by have := hAgt2 p hpA; omega) hdvd
        have hmod1 : p ^ L ≡ 1 [MOD Q] :=
          modEq_one_of_dvd_sub (one_le_pow₀ (by have := hAgt2 p hpA; omega)) hdvd2
        have hmod2 : p ^ h ≡ 1 [MOD Q] := by
          show p ^ h % Q = 1 % Q
          rw [hord, Nat.mod_eq_of_lt (by have := hQgt2; omega)]
        have hp1 : p ≡ 1 [MOD Q] := pow_eq_one_modEq hLprime hh1 hL_gt_h hmod1 hmod2
        have hdvd3 : Q ∣ p - 1 := by
          have h0 : (p - 1) % Q = 0 := Nat.sub_mod_eq_zero_of_mod_eq hp1
          exact Nat.dvd_of_mod_eq_zero h0
        have := Nat.le_of_dvd (by have := hAgt2 p hpA; omega : 0 < p - 1) hdvd3
        have := hQgtA p hpA
        omega
    · rcases hp' with hpe | hpQ | hpA
      · rw [hpe] at hdvd hord hpq
        exfalso
        rw [hfac_e] at hdvd
        rw [sig_prime_pow heprime] at hdvd
        have h1 : ∑ k ∈ Finset.range (1 + 1), e ^ k = e + 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
          ring
        rw [h1] at hdvd
        have h2 : e ≡ 1 [MOD q] := he_modp q hqA
        have hmod2 : (e + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hmod3 : (e + 1) % q = 2 % q := h2.add (Nat.ModEq.refl (1 : ℕ))
        have hmod4 : (2 : ℕ) % q = 0 := by rw [← hmod3, hmod2]
        have h5 : q ∣ 2 := Nat.dvd_of_mod_eq_zero hmod4
        have := Nat.le_of_dvd (by norm_num) h5
        have := hAgt q hqA
        omega
      · rw [hpQ] at hdvd hord hpq
        exfalso
        exact hordQ q hqA h hh1 hhj hord
      · exfalso
        rw [hfac_p p hpA] at hdvd
        rw [sig_prime_pow (hAprime p hpA)] at hdvd
        rw [Nat.sub_add_cancel hLpos] at hdvd
        exact (noSmallCyclo (hAprime q hqA) hLprime ((hOldA q hqA).trans hOldL) (hAprime p hpA).pos) hdvd
  have hcapcard : captured j n ≤ 1 := by
    have hsub : (n.primeFactors.filter fun q =>
        ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
          ∃ h ∈ Finset.Icc 1 j, p ^ h % q = 1) ⊆ {Q} := by
      intro q hq
      simp only [Finset.mem_filter] at hq
      rw [Finset.mem_singleton]
      exact (hcapq q hq.1 hq.2).1
    calc captured j n = (n.primeFactors.filter fun q =>
          ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
            ∃ h ∈ Finset.Icc 1 j, p ^ h % q = 1).card := rfl
      _ ≤ ({Q} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton Q
  have hfinal : 2 * (j + 1) * (captured j n + 1) ≤ n.primeFactors.card := by
    rw [hpfcard]
    have h1 : 2 * (j + 1) * (captured j n + 1) ≤ 2 * (j + 1) * 2 := by
      apply Nat.mul_le_mul_left
      omega
    have h2 : 4 * (j + 1) ≤ A.card + 2 := by omega
    omega
  have hseed : seed j n e := by
    refine ⟨hjn, hodd_n, heuler, heprime, by omega, ?_, hndvd, hnndvd, hsig_gt, hsig_lt, hjdef, hfinal⟩
    rw [hn_eq]
    exact dvd_mul_right _ _
  have hmodEodd : Odd modE := hQodd.pow
  have ht2 : 2 ∣ t := by
    have heven : 2 ∣ modE*t := het ▸ (by omega : 2 ∣ e+1)
    exact (Nat.prime_two.dvd_mul.mp heven).resolve_left hmodEodd.not_two_dvd_nat
  obtain ⟨u,hu⟩ := ht2
  let s := u*w*sigA
  have hnDiv : n / e = modE*mA := by rw [hn_eq,Nat.mul_div_cancel_left _ heprime.pos]
  have heq : sig n = 2*(n/e)*s := by
    rw [hsig,hnDiv,het,hu,hw]
    dsimp only [s,modE]
    ring
  have hse : s < e := by
    rw [heq,hnDiv,hn_eq] at hsig_lt
    change 2*(modE*mA)*s < 2*(e*(modE*mA)) at hsig_lt
    by_contra! hes
    have hh := Nat.mul_le_mul_left (2*(modE*mA)) hes
    nlinarith only [hsig_lt,hh]
  have hsp : 0 < s := by
    by_contra! hz
    have hs0 : s = 0 := by omega
    rw [heq,hs0,mul_zero] at hsig_gt
    omega
  have hnu (q) (h : e ≡ 1 [MOD q]) (hq : 2 < q) : ¬ q ∣ u := by
    intro hd
    have hx : q ∣ e+1 := by rw [het,hu]; exact hd.trans ((dvd_mul_left u 2).trans (dvd_mul_left _ _))
    have hq2 := ((h.add_right 1).dvd_iff (dvd_refl _)).mp hx
    have := Nat.le_of_dvd (by decide : 0 < 1+1) hq2
    omega
  have hn2u : ¬ 2 ∣ u := by
    rintro ⟨b,hb⟩
    have ff : 4 ∣ e+1 := ⟨modE*b,by rw [het,hu,hb]; dsimp [modE]; ring⟩
    omega
  have hsn : s.Coprime n := by
    apply Nat.coprime_of_dvd
    intro q hp hqs hqn
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hqn,hnne⟩
    rw [hpf] at hmem
    simp only [mem_insert] at hmem
    rcases hmem with rfl | rfl | hpA
    · have := Nat.le_of_dvd hsp hqs; omega
    · rcases hp.dvd_mul.mp hqs with hh | hh
      · rcases hp.dvd_mul.mp hh with hd | hd
        · exact hQt (hu ▸ (hd.trans (dvd_mul_left u 2)))
        · exact hnq (hw ▸ (hd.trans (dvd_mul_left w mA)))
      · exact hnQA hh
    · rcases hp.dvd_mul.mp hqs with hh | hh
      · rcases hp.dvd_mul.mp hh with hd | hd
        · exact hnu _ (he_modp _ hpA) (hAgt2 _ hpA) hd
        · exact ha _ hpA hd
      · exact hnodA _ hp ((hOldA _ hpA).trans hOldL) hh
  have hu0 : u ≠ 0 := by rintro rfl; simp [s] at hsp
  have hue : e+1 = (modE*2)*u := by rw [het,hu,mul_assoc]
  have huf (q) (hqu : q ∈ u.primeFactors) (hqf : q ∉ f.primeFactors) : Z < q := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hqu
    by_contra! hle
    by_cases h2 : q = 2
    · exact hn2u (h2 ▸ hd)
    have hq2 : 2 < q := by have := hp.two_le; omega
    by_cases hfm : q ∣ fullMod
    · rcases hp.dvd_mul.mp hfm with hpow | hF
      · have h' := (hQprime.dvd_iff_eq hp.ne_one).mp (prime_dvd_pow_imp hp hpow)
        subst q; exact hQt (hu ▸ hd.trans (dvd_mul_left u 2))
      · exact hnu _ (hemodF.of_dvd hF) hq2 hd
    · exact hnu _ (havoidE q hp hle hfm hqf) hq2 hd
  have hsuf : s = u*f := by dsimp [s,f]; ring
  have hdn : 2 ∣ modF := ((by decide : 2∣4).trans (dvd_mul_right 4 P1)).trans (dvd_mul_right _ _)
  have hfde : f.Coprime (modE*2) := by
    exact hffull.coprime_dvd_right (Nat.mul_dvd_mul hdM hdn)
  let v := fun p : ℕ => if p=Q then M-1 else L-1
  have hnprod : n = e * ∏ p ∈ S, p^(v p) := by
    change n = e * ∏ p ∈ insert Q A, p^(v p)
    rw [prod_insert hQout]
    have hmA : (∏ p ∈ A, p^(v p)) = mA := by
      apply prod_congr rfl
      intro p hp
      simp [v, (hQgtA p hp).ne]
    rw [hmA]
    simpa [v, modE] using hn_eq
  have hold (p) (hp : p ∈ S) : p.Prime ∧ p % 3=2 ∧ p∣n := by
    have hpn : p ∈ n.primeFactors := by rw [hpf]; exact mem_insert_of_mem hp
    refine ⟨hSpr p hp,?_,Nat.dvd_of_mem_primeFactors hpn⟩
    rcases mem_insert.mp hp with rfl | h
    · exact hQ3
    · exact hAmod p h
  have hfinalAvoid := FirstRepairFinalAvoid.finish S v hnprod heprime he_odd hsuf hu0 hf0 hue
    (Nat.mul_ne_zero (pow_ne_zero _ hQprime.ne_zero) (by decide : 2≠0)) hfde hsn hold
    hevenH hdivH hvaluation hfixedSmall huf (by dsimp [B] at hZ; omega) hcube
  refine ⟨n,e,s,hseed,hsn,heq,?_,?_,?_,he3,hfinalAvoid⟩
  · intro q hq
    by_contra! hjq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hfac := Nat.dvd_factorial hp.pos hjq
    rcases hp.dvd_mul.mp hd with hh | hh
    · rcases hp.dvd_mul.mp hh with hv | hv
      · by_cases h2 : q = 2
        · exact hn2u (h2 ▸ hv)
        · exact hnu _ (hemodF.of_dvd (hfac.trans (dvd_mul_left _ _))) (by have := hp.two_le; omega) hv
      · have hdq : q ∣ sigQ := hw ▸ (hv.trans (dvd_mul_left w mA))
        have hnpaid : ¬ q ∣ paid := fun hd => by have := hAgt q (hdpaid q hp hd);omega
        exact oddGeom hModd hp (havoidQ q hp (by omega) hnpaid) hdq
    · exact hnodA _ hp (by omega) hh
  · have huu : u ≤ e+1 := Nat.le_of_dvd (Nat.succ_pos _) (hue ▸ dvd_mul_left _ _)
    have htail := FirstRepairTail.fixedAndFree hu0 hf0 huu huf hmassE
    have hww : w ≤ (Q+1)^M := by
      refine le_trans ?_ (geomSizePos Q M hQprime.pos)
      change w ≤ sigQ
      exact Nat.le_of_dvd hsigQpos (hw ▸ dvd_mul_left _ _)
    have hmw' := hmassQ w hmw hww (by
      intro q hq
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
      by_contra! hle
      by_cases hm : q ∣ paid
      · exact ha _ (hdpaid q hp hm) hd
      · have hh : q ∣ sigQ := hw ▸ (hd.trans (dvd_mul_left _ _))
        exact oddGeom hModd hp (havoidQ q hp hle hm) hh)
    have hfMass := mul_le_mul_of_nonneg_left (FirstRepairTail.massMul hmw hsigApos.ne')
      (show (0:ℝ) ≤ (1000*j:ℕ) by positivity)
    change ((1000*j:ℕ):ℝ)*FirstRepairTail.mass s ≤ 3
    rw [hsuf]
    change ((1000*j:ℕ):ℝ)*FirstRepairTail.mass sigA ≤ 1 at hmassA
    change ((1000*j:ℕ):ℝ)*FirstRepairTail.mass w ≤ 1 at hmw'
    change ((1000*j:ℕ):ℝ)*FirstRepairTail.mass (u*f) ≤ 3
    change ((1000*j:ℕ):ℝ)*FirstRepairTail.mass f ≤ _ at hfMass
    rw [mul_add] at hfMass
    linarith only [htail,hfMass,hmassA,hmw']
  · have hnQ : 0 < modE*mA := Nat.mul_pos (pow_pos hQprime.pos _) (Nat.pos_of_ne_zero hmAne)
    rw [heq,hnDiv,hn_eq] at hubStrong
    change ((2*(modE*mA)*s:ℕ):ℝ)/((e*(modE*mA):ℕ):ℝ) ≤ _ at hubStrong
    push_cast at hubStrong
    have hz : (0:ℝ) < (modE:ℝ)*mA := by exact_mod_cast hnQ
    have he : (0:ℝ) < e := by exact_mod_cast heprime.pos
    have hj' : (0:ℝ) < j := by exact_mod_cast hj
    have hm0 : (modE:ℝ) ≠ 0 := by exact_mod_cast (pow_ne_zero (M-1) hQprime.ne_zero)
    field_simp [hm0] at hubStrong
    exact_mod_cast (show 8*(j:ℝ)*s+e ≤ 8*j*e by linarith only [hubStrong])

end FirstRepairSeeds

theorem Conjectures.OddPerfect.RedAFirstRepairPrime : (by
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
          40*j*sigma v*s + s*v ≤ 40*j*r*v) := by
  classical
  dsimp only
  intro j hj
  obtain ⟨n,r,s,hseed,hcop,heq,hrough,hmass,hload,hmod,havoid⟩ :=
    FirstRepairSeeds.exactSeeds FirstRepairAnalytic.supply j hj
  have ⟨hjn,_,_,hr,_,hrn,_,_,hlt,_⟩ := hseed
  have hs : 0 < s := by
    by_contra! hz
    rw [show s = 0 by omega, Nat.mul_zero] at heq
    omega
  have hb := Conjectures.OddPerfect.BudgetEnd.squareBudget hj hmass hload
  exact ⟨n,r,s,hseed,hcop,heq,hrough,hb,
    (FirstRepairCriterion.repair_iff (hj.trans hjn).ne' hs hr hrn hb).mpr ⟨havoid,Or.inr hmod⟩⟩
