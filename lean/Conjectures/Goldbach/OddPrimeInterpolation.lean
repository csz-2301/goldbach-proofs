import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.PolynomialFourierTransference

/-!
A six-step difference of g is independent of its prime representation.
We repair its additive law outside a small exceptional set, then use
two residue classes modulo six to recover every individual value.

The analytic input is a comparison of three-point correlations on a
padded cyclic group. We compare the logarithmic prime measure, scaled
by the Euler density, to the indicator of integers free of small primes.
A finite CRT sieve controls three simultaneous translates. On minor arcs
we expand the sieve and bound the small divisors by a Type I estimate.

The class estimates and phase transport adapt GoldbachMajorArc.Polylog
and the finite lemmas in EstermannAlmostAllPolylog (including the credited
DFQDZZ and OAI estimates, Apache-2.0). The Fourier identities come from
PolynomialFourierTransference.
-/

section
open Finset
open scoped Classical
namespace OddRepair

variable {H : Type*} [AddCommGroup H]

def forbid (A : Finset ℕ) (a : ℕ) := A.image (fun z => z-a)

lemma forbid_le (A : Finset ℕ) (a : ℕ) : (forbid A a).card ≤ A.card :=
  Finset.card_image_le

lemma skip {A : Finset ℕ} {a t : ℕ} (h : t ∉ forbid A a) : a+t ∉ A := by
  intro ha
  exact h (mem_image.mpr ⟨a+t, ha, by omega⟩)

lemma escape4 (A B C D : Finset ℕ) (a b c d M : ℕ)
    (hm : A.card+B.card+C.card+D.card ≤ M) :
    ∃ t ≤ M, a+t ∉ A ∧ b+t ∉ B ∧ c+t ∉ C ∧ d+t ∉ D := by
  let S := (forbid A a ∪ forbid B b) ∪ (forbid C c ∪ forbid D d)
  have hs : S.card ≤ M := by
    have h₁ := card_union_le (forbid A a) (forbid B b)
    have h₂ := card_union_le (forbid C c) (forbid D d)
    have h₃ := card_union_le (forbid A a ∪ forbid B b) (forbid C c ∪ forbid D d)
    have := forbid_le A a
    have hb := forbid_le B b
    have hc := forbid_le C c
    have hd := forbid_le D d
    unfold S
    omega
  have ex : ∃ t ∈ range (M+1), t ∉ S := by
    by_contra! h
    have hsub : range (M+1) ⊆ S := fun t ht => h t ht
    have he := card_le_card hsub
    rw [card_range] at he
    omega
  obtain ⟨t,ht,hn⟩ := ex
  simp only [S, mem_union, not_or] at hn
  exact ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),skip hn.1.1,skip hn.1.2,
    skip hn.2.1,skip hn.2.2⟩

noncomputable def misses (f : ℕ → H) (N x : ℕ) :=
  (range (N+1)).filter (fun t => f (x+t) ≠ f x + f t)

noncomputable def bad (f : ℕ → H) (N : ℕ) :=
  (range (N+1)).filter (fun x => N/8 < (misses f N x).card)

lemma small_row (f : ℕ → H) {N x : ℕ} (hx : x ≤ N) (hg : x ∉ bad f N) :
    (misses f N x).card ≤ N/8 :=
  le_of_not_gt fun h => hg (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

lemma eval_row (f : ℕ → H) {N a t : ℕ} (ht : t ≤ N) (he : t ∉ misses f N a) :
    f (a+t) = f a + f t := by
  by_contra h
  exact he (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

lemma bad_size (f : ℕ → H) {N r : ℕ}
    (herr : (∑ a ∈ range (N+1), (misses f N a).card) ≤ N*r) :
    (bad f N).card ≤ 8*r := by
  have hb : (bad f N).card * (N/8+1) ≤ N*r := calc
    _ = ∑ _a ∈ bad f N, (N/8+1) := by simp
    _ ≤ ∑ a ∈ bad f N, (misses f N a).card :=
      sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ ≤ ∑ a ∈ range (N+1), (misses f N a).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := herr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N/8+1 by omega)
  calc
    _ ≤ N*r := hb
    _ ≤ (8*(N/8+1))*r := Nat.mul_le_mul_right r (by omega)
    _ = 8*r*(N/8+1) := by ring

lemma stable (f : ℕ → H) {N x u v : ℕ} (hx : x ≤ N/4) (hu : u ≤ N/2)
    (hv : v ≤ N/2) (hu₀ : u ∉ bad f N) (hxu : x+u ∉ bad f N)
    (hv₀ : v ∉ bad f N) (hxv : x+v ∉ bad f N) :
    f (x+u) - f u = f (x+v) - f v := by
  have h₁ := small_row f (N:=N) (x:=u) (by omega) hu₀
  have h₂ := small_row f (N:=N) (x:=v) (by omega) hv₀
  have h₃ := small_row f (N:=N) (x:=x+u) (by omega) hxu
  have h₄ := small_row f (N:=N) (x:=x+v) (by omega) hxv
  obtain ⟨t,ht,htv,htu,huv,hvu⟩ := escape4 (misses f N v) (misses f N u)
    (misses f N (x+u)) (misses f N (x+v)) 0 0 v u (N/2) (by omega)
  rw [zero_add] at htv htu
  have e : f (x+u) + (f v + f t) = f (x+v) + (f u + f t) := calc
    _ = f ((x+u)+(v+t)) := by
      rw [eval_row f (N:=N) (a:=x+u) (t:=v+t) (by omega) huv,
        eval_row f (N:=N) (a:=v) (t:=t) (by omega) htv]
    _ = f ((x+v)+(u+t)) := congrArg f (by omega)
    _ = _ := by
      rw [eval_row f (N:=N) (a:=x+v) (t:=u+t) (by omega) hvu,
        eval_row f (N:=N) (a:=u) (t:=t) (by omega) htu]
  calc
    _ = (f (x+u) + (f v + f t)) - (f u + f v + f t) := by abel
    _ = _ := by rw [e]; abel

theorem repair (f : ℕ → H) {N r : ℕ} (hr : 128*r ≤ N)
    (herr : (∑ a ∈ range (N+1), (misses f N a).card) ≤ N*r) :
    ∃ c : H, ∃ P : Finset ℕ, P.card ≤ 8*r ∧
      ∀ x ≤ N/4, x ∉ P → f x = x • c := by
  classical
  let P := bad f N
  have hp : P.card ≤ 8*r := bad_size f herr
  have pick (x : ℕ) : ∃ w : H, ∀ u : ℕ, x ≤ N/4 → u ≤ N/2 →
      u ∉ P → x+u ∉ P → f (x+u) - f u = w := by
    obtain ⟨v,hv,h₀,hxv,-,-⟩ := escape4 P P ∅ ∅ 0 x 0 0 (N/4)
      (by simp only [card_empty]; omega)
    rw [zero_add] at h₀
    refine ⟨f (x+v)-f v, ?_⟩
    intro u hx hu hu₀ hxu
    exact stable f (N:=N) (x:=x) (u:=u) (v:=v) hx hu (by omega) hu₀ hxu h₀ hxv
  choose g hg using pick
  have hadd (x y : ℕ) (hxy : x+y ≤ N/4) : g (x+y) = g x + g y := by
    obtain ⟨t,ht,h₀,hx,hxy',-⟩ := escape4 P P P ∅ 0 x (x+y) 0 (N/4)
      (by simp only [card_empty]; omega)
    rw [zero_add] at h₀
    have he : y+(x+t) = x+y+t := by omega
    have hy : y+(x+t) ∉ P := by rwa [he]
    rw [← hg (x+y) t hxy (by omega) h₀ hxy',
        ← hg x t (by omega) (by omega) h₀ hx,
        ← hg y (x+t) (by omega) (by omega) hx hy, he]
    abel
  have agree (x : ℕ) (hx : x ≤ N/4) (hx' : x ∉ P) : f x = g x := by
    have hrow := small_row f (N:=N) (x:=x) (by omega) hx'
    obtain ⟨t,ht,h₀,hxt,he,-⟩ := escape4 P P (misses f N x) ∅ 0 x 0 0 (N/4)
      (by simp only [card_empty]; omega)
    rw [zero_add] at h₀ he
    rw [← hg x t hx (by omega) h₀ hxt, eval_row f (N:=N) (a:=x) (t:=t) (by omega) he]
    abel
  have linear (x : ℕ) (hx : x ≤ N/4) : g x = x • g 1 := by
    induction x with
    | zero =>
      have h' : g 0 + g 0 = g 0 + 0 := by simpa using (hadd 0 0 (by omega)).symm
      have hz : g 0 = 0 := add_left_cancel h'
      simpa using hz
    | succ x ih =>
      rw [hadd x 1 hx, ih (by omega), add_nsmul, one_nsmul]
  exact ⟨g 1, P, hp, fun x hx hx' => (agree x hx hx').trans (linear x hx)⟩

end OddRepair
end

section
open Finset
open scoped Classical

namespace OddRepair

variable {H : Type*} [AddCommGroup H]

def OddP (p : ℕ) : Prop := Prime p ∧ Odd p

def Preserves (g : ℕ → H) : Prop :=
  ∀ a b c d : ℕ, Prime a → Prime b → Prime c → Prime d →
    Odd a → Odd b → Odd c → Odd d →
    a + b = c + d → g a + g b = g c + g d

def Triple (a b : ℕ) : Prop :=
  ∃ p : ℕ, OddP p ∧ OddP (p + 6*a) ∧ OddP (p + 6*(a+b))

noncomputable def noTripleRow (N a : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun b => ¬ Triple a b)

noncomputable def classPrimes (K N a : ℕ) : Finset ℕ :=
  (Icc K N).filter (fun t => Prime t ∧ t % 6 = a % 6)

def Supply : Prop :=
  ∀ K : ℕ, ∃ N r : ℕ, K ≤ N ∧ 128*r ≤ N ∧
    (∑ a ∈ range (N+1), (noTripleRow N a).card) ≤ N*r ∧
    16*r < (classPrimes K N 5).card ∧
    16*r < (classPrimes K N 7).card

noncomputable def diff6 (g : ℕ → H) (d : ℕ) : H :=
  if h : ∃ p : ℕ, OddP p ∧ OddP (p + 6*d) then
    g (Classical.choose h + 6*d) - g (Classical.choose h)
  else 0

lemma diff6_at (g : ℕ → H) (hg : Preserves g) {p d : ℕ}
    (hp : OddP p) (hq : OddP (p + 6*d)) :
    diff6 g d = g (p + 6*d) - g p := by
  classical
  have hw : ∃ z : ℕ, OddP z ∧ OddP (z + 6*d) := ⟨p,hp,hq⟩
  let z := Classical.choose hw
  have hz : OddP z ∧ OddP (z + 6*d) := Classical.choose_spec hw
  have he : g (z + 6*d) + g p = g (p + 6*d) + g z :=
    hg (z + 6*d) p (p + 6*d) z
      hz.2.1 hp.1 hq.1 hz.1.1
      hz.2.2 hp.2 hq.2 hz.1.2 (by omega)
  rw [diff6, dite_eq_left hw]
  change g (z + 6*d) - g z = g (p + 6*d) - g p
  calc
    _ = (g (z + 6*d) + g p) - (g z + g p) := by abel
    _ = _ := by rw [he]; abel

lemma diff6_add (g : ℕ → H) (hg : Preserves g) {a b : ℕ}
    (ht : Triple a b) :
    diff6 g (a+b) = diff6 g a + diff6 g b := by
  obtain ⟨p,hp,ha,hab⟩ := ht
  have he : p + 6*a + 6*b = p + 6*(a+b) := by omega
  have hb : OddP (p + 6*a + 6*b) := by rwa [he]
  rw [diff6_at g hg (p:=p) (d:=a+b) hp hab,
      diff6_at g hg (p:=p) (d:=a) hp ha,
      diff6_at g hg (p:=p+6*a) (d:=b) ha hb, he]
  abel

lemma repair_diff6 (g : ℕ → H) (hg : Preserves g) {N r : ℕ}
    (hr : 128*r ≤ N)
    (herr : (∑ a ∈ range (N+1), (noTripleRow N a).card) ≤ N*r) :
    ∃ c : H, ∃ P : Finset ℕ, P.card ≤ 8*r ∧
      ∀ x ≤ N/4, x ∉ P → diff6 g x = x • c := by
  classical
  apply repair (diff6 g) hr
  apply le_trans _ herr
  refine sum_le_sum ?_
  intro a _
  apply card_le_card
  intro b hb
  obtain ⟨hb,hne⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hb,fun ht => hne (diff6_add g hg ht)⟩

lemma walk6 (g : ℕ → H) (hg : Preserves g)
    {K N r : ℕ} {c : H} {P : Finset ℕ}
    (hP : P.card ≤ 8*r)
    (hlin : ∀ x ≤ N/4, x ∉ P → diff6 g x = x • c)
    (p a d : ℕ) (hp : OddP p) (ha : OddP a)
    (hpK : p ≤ K) (hpa : p = a + 6*d)
    (hmany : 16*r < (classPrimes K N a).card) :
    g p = g a + d • c := by
  classical
  let W : ℕ → Finset ℕ := fun x => P.image (fun i => x + 6*i)
  have hW (x : ℕ) : (W x).card ≤ P.card := card_image_le
  have ex : ∃ t ∈ classPrimes K N a, t ∉ W p ∪ W a := by
    by_contra! h
    have hsub : classPrimes K N a ⊆ W p ∪ W a := fun t ht => h t ht
    have hle := card_le_card hsub
    have huni := card_union_le (W p) (W a)
    have hp' := hW p
    have ha' := hW a
    omega
  obtain ⟨t,ht,htbad⟩ := ex
  obtain ⟨htI,htprime,htmod⟩ := mem_filter.mp ht
  obtain ⟨htK,htN⟩ := mem_Icc.mp htI
  let m := t/6 - (a/6+d)
  have htp : t = p + 6*m := by
    have hdivt := Nat.mod_add_div t 6
    have hdiva := Nat.mod_add_div a 6
    dsimp [m]
    omega
  have hta : t = a + 6*(d+m) := by omega
  have hto : Odd t := by
    obtain ⟨k,hk⟩ := hp.2
    exact ⟨k + 3*m, by omega⟩
  have htOP : OddP t := ⟨htprime,hto⟩
  have hmP : m ∉ P := by
    intro hm
    apply htbad
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨m,hm,htp.symm⟩))
  have hdmP : d+m ∉ P := by
    intro hdm
    apply htbad
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨d+m,hdm,hta.symm⟩))
  have hmt : OddP (p + 6*m) := by rwa [← htp]
  have hdmt : OddP (a + 6*(d+m)) := by rwa [← hta]
  have ep : g t - g p = m • c := by
    have e := diff6_at g hg (p:=p) (d:=m) hp hmt
    rw [← htp] at e
    exact e.symm.trans (hlin m (by omega) hmP)
  have ea : g t - g a = d • c + m • c := by
    have e := diff6_at g hg (p:=a) (d:=d+m) ha hdmt
    rw [← hta] at e
    rw [← e, hlin (d+m) (by omega) hdmP, add_nsmul]
  calc
    g p = g a + ((g t - g a) - (g t - g p)) := by abel
    _ = _ := by rw [ea,ep]; abel

lemma oddP_three : OddP 3 :=
  ⟨Nat.prime_iff.mp (by decide), ⟨1,rfl⟩⟩

lemma oddP_five : OddP 5 :=
  ⟨Nat.prime_iff.mp (by decide), ⟨2,rfl⟩⟩

lemma oddP_seven : OddP 7 :=
  ⟨Nat.prime_iff.mp (by decide), ⟨3,rfl⟩⟩

lemma oddP_eleven : OddP 11 :=
  ⟨Nat.prime_iff.mp (by decide), ⟨5,rfl⟩⟩

lemma step_constants (g : ℕ → H) (hg : Preserves g) (c : H)
    (h11 : g 11 = g 5 + c) :
    g 7 = g 3 + (2:ℕ) • (g 5 - g 3) ∧
    c = (3:ℕ) • (g 5 - g 3) := by
  have e7 : g 3 + g 7 = g 5 + g 5 :=
    hg 3 7 5 5
      oddP_three.1 oddP_seven.1 oddP_five.1 oddP_five.1
      oddP_three.2 oddP_seven.2 oddP_five.2 oddP_five.2 (by omega)
  have e11 : g 3 + g 11 = g 7 + g 7 :=
    hg 3 11 7 7
      oddP_three.1 oddP_eleven.1 oddP_seven.1 oddP_seven.1
      oddP_three.2 oddP_eleven.2 oddP_seven.2 oddP_seven.2 (by omega)
  have h7 : g 7 = g 3 + (2:ℕ) • (g 5 - g 3) := by
    calc
      g 7 = (g 3 + g 7) - g 3 := by abel
      _ = _ := by rw [e7]; abel
  refine ⟨h7, ?_⟩
  calc
    c = (g 3 + g 11) - (g 3 + g 5) := by rw [h11]; abel
    _ = _ := by rw [e11,h7]; abel

theorem interpolation_of_supply (hs : Supply) :
    ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
      (∀ a b c d : ℕ, Prime a → Prime b → Prime c → Prime d →
        Odd a → Odd b → Odd c → Odd d →
        a + b = c + d → g a + g b = g c + g d) →
      ∀ p : ℕ, Prime p → Odd p →
        g p = g 3 + (((p : ℤ) - 3) / 2) • (g 5 - g 3) := by
  classical
  intro G inst g hg p hp ho
  have hpOP : OddP p := ⟨hp,ho⟩
  by_cases heq : p = 3
  · subst p
    norm_num
  obtain ⟨N,r,hN,hr,herr,h5many,h7many⟩ := hs (p+11)
  obtain ⟨c,P,hP,hlin⟩ := repair_diff6 g hg hr herr
  have h11 : g 11 = g 5 + c := by
    simpa only [one_nsmul] using
      (walk6 g hg (K:=p+11) hP hlin 11 5 1
        oddP_eleven oddP_five (by omega) (by omega) h5many)
  obtain ⟨h7,hc⟩ := step_constants g hg c h11
  have hpNat : Nat.Prime p := Nat.prime_iff.mpr hp
  have hp2 := hpNat.two_le
  have hn3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hpNat).mp hd with h | h <;> omega
  have hmod3 : p % 3 ≠ 0 := by
    intro h
    exact hn3 (Nat.dvd_of_mod_eq_zero h)
  have hdiv := Nat.mod_add_div p 6
  have hclass : p % 6 = 5 ∨ p % 6 = 1 := by
    obtain ⟨k,hk⟩ := ho
    have hn : p % 6 ≠ 3 := by
      intro h
      exact hn3 ⟨2*(p/6)+1, by omega⟩
    omega
  rcases hclass with h5 | h1
  · let d := p/6
    have hpd : p = 5 + 6*d := by dsimp [d]; omega
    have hw : g p = g 5 + d • c :=
      walk6 g hg (K:=p+11) hP hlin p 5 d hpOP oddP_five
        (by omega) hpd h5many
    have he : ((p:ℤ)-3)/2 = ((1+3*d : ℕ) : ℤ) := by omega
    rw [he, natCast_zsmul, add_nsmul, one_nsmul, mul_nsmul, ← hc, hw]
    abel
  · let d := p/6-1
    have hpd : p = 7 + 6*d := by dsimp [d]; omega
    have hw : g p = g 7 + d • c :=
      walk6 g hg (K:=p+11) hP hlin p 7 d hpOP oddP_seven
        (by omega) hpd h7many
    have he : ((p:ℤ)-3)/2 = ((2+3*d : ℕ) : ℤ) := by omega
    rw [he, natCast_zsmul, add_nsmul, mul_nsmul, ← hc, hw, h7]
    abel

end OddRepair
end

section
open Finset PolynomialTransfer

noncomputable section

namespace OddPrimeTransfer

variable {N : ℕ} [NeZero N]

lemma err2 (b d : G N → ℝ) {ε : ℝ} (hd : ∀ r, ‖F d r‖ ≤ ε) :
    E (fun x => (corr b d x)^2) ≤ ε^2 * E (fun t => b t ^ 2) := by
  have he : E (fun x => (corr b d x)^2) = ∑ r, ‖coeff b d r‖^2 := by
    rw [← parseP]
    congr 1
    funext x
    rw [CorrP, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [he, ← parseF, mul_sum]
  apply sum_le_sum
  intro r _
  simp only [coeff, norm_mul, Complex.norm_conj, mul_pow]
  gcongr
  exact hd _

def tr3 (a b c : G N → ℝ) (x y : G N) : ℝ :=
  corr (fun t => a t * c (t-y)) b x

def mass3 (a b c : G N → ℝ) : ℝ :=
  E fun y => E fun x => tr3 a b c x y ^ 2

lemma mid (a b c : G N → ℝ) {ε : ℝ} (h : ∀ r, ‖F b r‖ ≤ ε) :
    mass3 a b c ≤ ε^2 *
      (E (fun t => a t ^ 2) * E (fun t => c t ^ 2)) := by
  unfold mass3 tr3
  refine (Emono (fun y => err2 (fun t => a t * c (t-y)) b h)).trans_eq ?_
  rw [Emul]
  simp only [mul_pow]
  exact congrArg (fun z : ℝ => ε^2 * z)
    (Ecorr (fun t => a t ^ 2) (fun t => c t ^ 2))

lemma mn (h : G N → ℝ) :
    E (fun x => h (-x)) = E h := by
  simpa only [zero_sub] using Eshift h 0

lemma mt' (h : G N → ℝ) (s : G N) :
    E (fun t => h (t-s)) = E h := by
  simpa only [neg_sub] using (Eshift (fun x => h (-x)) s).trans (mn h)

lemma mc (h : G N → G N → ℝ) :
    E (fun y => E (fun x => h x y)) =
      E (fun x => E (fun y => h x y)) := by
  simp only [E, ← sum_div]
  rw [sum_comm]

lemma tr12 (a b c : G N → ℝ) (x y : G N) :
    tr3 a b c x y = tr3 b a c (-x) (y-x) := by
  unfold tr3 corr
  refine Eq.trans ?_ (mt' (fun u => b u * c (u-(y-x)) * a (u- -x)) x)
  apply congrArg E
  funext t
  rw [show t-x-(y-x) = t-y by abel,
      show t-x- -x = t by abel]
  ring

lemma mass12 (a b c : G N → ℝ) :
    mass3 a b c = mass3 b a c := by
  unfold mass3
  refine (mc (fun x y => tr3 a b c x y ^ 2)).trans ?_
  refine Eq.trans ?_ (mc (fun x y => tr3 b a c x y ^ 2)).symm
  refine Eq.trans ?_ (mn (fun x => E (fun y => tr3 b a c x y ^ 2)))
  apply congrArg E
  funext x
  simp_rw [tr12 a b c x]
  exact mt' (fun y => tr3 b a c (-x) y ^ 2) x

lemma mass23 (a b c : G N → ℝ) :
    mass3 a b c = mass3 a c b := by
  unfold mass3
  refine (mc (fun x y => tr3 a b c x y ^ 2)).trans ?_
  have hh (x y : G N) : tr3 a b c x y = tr3 a c b y x := by
    unfold tr3 corr
    apply congrArg E
    funext t
    ring
  simp_rw [hh]

lemma transfer_exact (f g : G N → ℝ) {ε : ℝ}
    (h : ∀ r, ‖F f r - F g r‖ ≤ ε) :
    E (fun y => E (fun x =>
      (tr3 f f f x y - tr3 g g g x y)^2)) ≤
      3 * ε^2 *
        (E (fun t => f t ^ 2) * E (fun t => f t ^ 2) +
         E (fun t => g t ^ 2) * E (fun t => f t ^ 2) +
         E (fun t => g t ^ 2) * E (fun t => g t ^ 2)) := by
  let d := fun t => f t - g t
  have hd (r : G N) : ‖F d r‖ ≤ ε := by
    simpa only [d, Fsub] using h r
  have h₁ := (mass12 d f f).trans_le (mid f d f hd)
  have h₂ := mid g d f hd
  have h₃ := (mass23 g g d).trans_le (mid g d g hd)
  have step (x y : G N) :
      tr3 f f f x y - tr3 g g g x y =
        tr3 d f f x y + tr3 g d f x y + tr3 g g d x y := by
    unfold tr3 corr
    rw [← Esub, ← Eadd, ← Eadd]
    apply congrArg E
    funext t
    dsimp [d]
    ring
  have sc (u v w : ℝ) :
      (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
    nlinarith only [sq_nonneg (u-v), sq_nonneg (v-w), sq_nonneg (w-u)]
  simp_rw [step]
  refine (Emono (fun y => Emono (fun x =>
    sc (tr3 d f f x y) (tr3 g d f x y) (tr3 g g d x y)))).trans ?_
  simp only [Emul, Eadd]
  unfold mass3 at h₁ h₂ h₃
  linear_combination 3*h₁ + 3*h₂ + 3*h₃

lemma transfer_common (f g : G N → ℝ) {ε B : ℝ}
    (h : ∀ r, ‖F f r - F g r‖ ≤ ε)
    (hf : E (fun t => f t ^ 2) ≤ B)
    (hg : E (fun t => g t ^ 2) ≤ B) :
    E (fun y => E (fun x =>
      (tr3 f f f x y - tr3 g g g x y)^2)) ≤
      9 * ε^2 * B^2 := by
  have hf0 : 0 ≤ E (fun t => f t ^ 2) :=
    Enonneg (fun t => sq_nonneg (f t))
  have hg0 : 0 ≤ E (fun t => g t ^ 2) :=
    Enonneg (fun t => sq_nonneg (g t))
  have hB0 : 0 ≤ B := hf0.trans hf
  refine (transfer_exact f g h).trans ?_
  calc
    _ ≤ 3 * ε^2 * (B*B + B*B + B*B) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        (add_le_add (mul_le_mul hf hf hf0 hB0) (mul_le_mul hg hf hf0 hB0))
        (mul_le_mul hg hg hg0 hB0)
    _ = 9 * ε^2 * B^2 := by ring

def sam6 (M : ℕ) (p : ℕ × ℕ) : ZMod M × ZMod M :=
  (-((6*p.1 : ℕ) : ZMod M), -((6*(p.1+p.2) : ℕ) : ZMod M))

lemma inj6 (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, 6*(p.1+p.2) < N) :
    Set.InjOn (sam6 N) ↑S := by
  rintro ⟨i,j⟩ hi ⟨u,v⟩ hu he
  have h₁ := congrArg (fun z : ZMod N × ZMod N => (-z.1).val) he
  have h₂ := congrArg (fun z : ZMod N × ZMod N => (-z.2).val) he
  have hi' : 6*(i+j)<N := hs (i,j) hi
  have hu' : 6*(u+v)<N := hs (u,v) hu
  simp only [sam6, neg_neg] at h₁ h₂
  rw [ZMod.val_natCast_of_lt (show 6*i<N by omega),
      ZMod.val_natCast_of_lt (show 6*u<N by omega)] at h₁
  rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hu'] at h₂
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

lemma sample6_le (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, 6*(p.1+p.2) < N)
    (w : ZMod N × ZMod N → ℝ) (hw : ∀ q, 0 ≤ w q) :
    (∑ p ∈ S, w (sam6 N p)) ≤ ∑ q, w q := by
  classical
  rw [← sum_image (inj6 S hs)]
  exact sum_le_univ_sum_of_nonneg hw

lemma transfer_sample6 (f g : G N → ℝ) {ε B : ℝ}
    (h : ∀ r, ‖F f r - F g r‖ ≤ ε)
    (hf : E (fun t => f t ^ 2) ≤ B)
    (hg : E (fun t => g t ^ 2) ≤ B)
    (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, 6*(p.1+p.2) < N) :
    (∑ p ∈ S,
      (tr3 f f f (sam6 N p).1 (sam6 N p).2 -
       tr3 g g g (sam6 N p).1 (sam6 N p).2)^2) ≤
      9 * ε^2 * B^2 * (N : ℝ)^2 := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have he := transfer_common f g h hf hg
  simp only [E, ← sum_div] at he
  rw [div_le_iff₀ hpos, div_le_iff₀ hpos] at he
  refine (sample6_le S hs
    (fun q => (tr3 f f f q.1 q.2 - tr3 g g g q.1 q.2)^2)
    (fun _ => sq_nonneg _)).trans ?_
  rw [Fintype.sum_prod_type_right]
  exact he.trans_eq (by ring)

lemma lift_no_wrap (t : ZMod N) (d : ℕ) (h : t.val+d<N) :
    (t - -(d : ZMod N)).val = t.val+d := by
  rw [sub_neg_eq_add, ← ZMod.val_natCast_of_lt h,
      Nat.cast_add, ZMod.natCast_zmod_val]

end OddPrimeTransfer

end
end

section
open Finset PolynomialTransfer
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical

noncomputable section

namespace OddPrimeTransfer

def cut24 (N : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ 24*N then f k else 0

def pad24 (N : ℕ) (f : ℕ → ℝ) (t : ZMod (64*N+1)) : ℝ :=
  cut24 N f t.val

private lemma sum_zmod_range {R : Type*} [AddCommMonoid R]
    {M : ℕ} [NeZero M] (h : ZMod M → R) :
    (∑ t : ZMod M, h t) = ∑ k ∈ range M, h (k : ZMod M) := by
  symm
  apply Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod M))
  · intro k _
    exact mem_univ _
  · intro k hk l hl he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hk),
      ZMod.val_natCast_of_lt (mem_range.mp hl)] using congrArg ZMod.val he
  · intro t _
    exact ⟨t.val, mem_range.mpr t.val_lt, ZMod.natCast_zmod_val t⟩
  · intro k _
    rfl

private lemma sum_zmod_cut {R : Type*} [AddCommMonoid R]
    {M X : ℕ} [NeZero M] (hX : X < M) (h : ZMod M → R)
    (hs : ∀ t : ZMod M, X < t.val → h t = 0) :
    (∑ t : ZMod M, h t) = ∑ k ∈ range (X+1), h (k : ZMod M) := by
  rw [sum_zmod_range]
  symm
  refine Finset.sum_subset (range_mono (show X+1 ≤ M by omega)) ?_
  intro k hk hn
  apply hs
  rw [ZMod.val_natCast_of_lt (mem_range.mp hk)]
  have hn' : ¬ k < X+1 := fun hlt => hn (mem_range.mpr hlt)
  omega

private lemma ch_at_nat {M : ℕ} [NeZero M] (r : ZMod M) (k : ℕ) :
    ch r (k : ZMod M) =
      GoldbachMajorArc.phase ((k : ℝ) * (((-r).val : ℝ) / (M : ℝ))) := by
  have hz : -(r * (k : ZMod M)) =
      ((((-r).val * k : ℕ) : ℤ) : ZMod M) := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, neg_mul]
  unfold ch GoldbachMajorArc.phase
  rw [hz, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private lemma pad24_fourier_eq (N : ℕ) (f g : ℕ → ℝ)
    (r : ZMod (64*N+1)) :
    F (pad24 N f) r - F (pad24 N g) r =
      (∑ k ∈ range (24*N+1),
        ((f k - g k : ℝ) : ℂ) *
          GoldbachMajorArc.phase
            ((k : ℝ) * (((-r).val : ℝ) / ((64*N+1 : ℕ) : ℝ)))) /
        ((64*N+1 : ℕ) : ℂ) := by
  let B : ZMod (64*N+1) → ℂ := fun t =>
    ((pad24 N f t - pad24 N g t : ℝ) : ℂ) * ch r t
  have hs (t : ZMod (64*N+1)) (ht : 24*N < t.val) : B t = 0 := by
    simp [B, pad24, cut24, not_le.mpr ht]
  have he := sum_zmod_cut (M := 64*N+1) (X := 24*N)
    (by omega) B hs
  rw [← PolynomialTransfer.Fsub]
  change (∑ t : ZMod (64*N+1), B t) / ((64*N+1 : ℕ) : ℂ) = _
  rw [he]
  apply congrArg (fun z : ℂ => z / ((64*N+1 : ℕ) : ℂ))
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 24*N := Nat.le_of_lt_succ (mem_range.mp hk)
  have hkm : k < 64*N+1 := by omega
  simp only [B, pad24, cut24, ZMod.val_natCast_of_lt hkm, ite_eq_left hk',
    ch_at_nat]

theorem pad24_fourier_le (N : ℕ) (f g : ℕ → ℝ) {D : ℝ}
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ k ∈ range (24*N+1),
        ((f k - g k : ℝ) : ℂ) *
          GoldbachMajorArc.phase ((k : ℝ) * θ)‖ ≤ D) :
    ∀ r : ZMod (64*N+1),
      ‖F (pad24 N f) r - F (pad24 N g) r‖ ≤
        D / ((64*N+1 : ℕ) : ℝ) := by
  intro r
  have hm : 0 < ((64*N+1 : ℕ) : ℝ) := by positivity
  have hθ : ((-r).val : ℝ) / ((64*N+1 : ℕ) : ℝ) ∈
      Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hm.le
    · apply (div_le_iff₀ hm).mpr
      rw [one_mul]
      exact_mod_cast (-r).val_lt.le
  rw [pad24_fourier_eq, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (h _ hθ) hm.le

private lemma cut24_nonneg (N : ℕ) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (k : ℕ) :
    0 ≤ cut24 N g k := by
  unfold cut24
  split
  · exact hg k
  · exact le_rfl

lemma pad24_tr3_exact (N : ℕ) (f : ℕ → ℝ) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) :
    tr3 (pad24 N f) (pad24 N f) (pad24 N f)
      (sam6 (64*N+1) (a,b)).1 (sam6 (64*N+1) (a,b)).2 =
    (∑ k ∈ range (24*N+1),
      cut24 N f k * cut24 N f (k+6*a) *
        cut24 N f (k+6*(a+b))) / ((64*N+1 : ℕ) : ℝ) := by
  let T : ZMod (64*N+1) → ℝ := fun t =>
    pad24 N f t *
      pad24 N f (t - -((6*(a+b) : ℕ) : ZMod (64*N+1))) *
      pad24 N f (t - -((6*a : ℕ) : ZMod (64*N+1)))
  have hs (t : ZMod (64*N+1)) (ht : 24*N < t.val) : T t = 0 := by
    have hz : pad24 N f t = 0 := by
      simp [pad24, cut24, not_le.mpr ht]
    simp only [T, hz, zero_mul]
  have he := sum_zmod_cut (M := 64*N+1) (X := 24*N)
    (by omega) T hs
  change (∑ t : ZMod (64*N+1), T t) / ((64*N+1 : ℕ) : ℝ) = _
  rw [he]
  apply congrArg (fun z : ℝ => z / ((64*N+1 : ℕ) : ℝ))
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 24*N := Nat.le_of_lt_succ (mem_range.mp hk)
  have hkm : k < 64*N+1 := by omega
  have hv : (k : ZMod (64*N+1)).val = k :=
    ZMod.val_natCast_of_lt hkm
  have h₁ := lift_no_wrap (k : ZMod (64*N+1)) (6*a)
    (by rw [hv]; omega)
  have h₂ := lift_no_wrap (k : ZMod (64*N+1)) (6*(a+b))
    (by rw [hv]; omega)
  dsimp only [T, pad24]
  rw [h₁, h₂, hv]
  ring

theorem pad24_tr3_lower (N : ℕ) (g : ℕ → ℝ) {a b : ℕ} {A : ℝ}
    (ha : a ≤ N) (hb : b ≤ N)
    (hg : ∀ k, 0 ≤ g k)
    (hA : A ≤ ∑ k ∈ range N, g k * g (k+6*a) * g (k+6*(a+b))) :
    A / ((64*N+1 : ℕ) : ℝ) ≤
      tr3 (pad24 N g) (pad24 N g) (pad24 N g)
        (sam6 (64*N+1) (a,b)).1 (sam6 (64*N+1) (a,b)).2 := by
  rw [pad24_tr3_exact N g ha hb]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine hA.trans ?_
  calc
    _ = ∑ k ∈ range N, cut24 N g k * cut24 N g (k+6*a) *
          cut24 N g (k+6*(a+b)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have h₀ : k ≤ 24*N := by omega
      have h₁ : k+6*a ≤ 24*N := by omega
      have h₂ : k+6*(a+b) ≤ 24*N := by omega
      simp only [cut24, ite_eq_left h₀, ite_eq_left h₁, ite_eq_left h₂]
    _ ≤ ∑ k ∈ range (24*N+1), cut24 N g k * cut24 N g (k+6*a) *
          cut24 N g (k+6*(a+b)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (range_mono (show N ≤ 24*N+1 by omega))
      intro k _ _
      exact mul_nonneg
        (mul_nonneg (cut24_nonneg N g hg k)
          (cut24_nonneg N g hg (k+6*a)))
        (cut24_nonneg N g hg (k+6*(a+b)))

private lemma triple_of_three_primes {p a b : ℕ}
    (hp : Nat.Prime p)
    (hq : Nat.Prime (p+6*a))
    (hr : Nat.Prime (p+6*(a+b))) :
    OddRepair.Triple a b := by
  by_cases hp2 : p = 2
  · have hr' : p+6*(a+b) = 2 := hr.eq_two_or_odd.resolve_right (by omega)
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    exact ⟨3, OddRepair.oddP_three,
      by simpa using OddRepair.oddP_three,
      by simpa using OddRepair.oddP_three⟩
  · have hp' := hp.two_le
    have hq2 : p+6*a ≠ 2 := by omega
    have hr2 : p+6*(a+b) ≠ 2 := by omega
    exact ⟨p, ⟨hp.prime, hp.odd_of_ne_two hp2⟩,
      ⟨hq.prime, hq.odd_of_ne_two hq2⟩,
      ⟨hr.prime, hr.odd_of_ne_two hr2⟩⟩

private lemma cut24_prime (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, f k ≠ 0 → Nat.Prime k)
    {k : ℕ} (hk : cut24 N f k ≠ 0) :
    Nat.Prime k := by
  apply hf k
  intro he
  exact hk (by simp [cut24, he])

theorem pad24_tr3_zero (N : ℕ) (f : ℕ → ℝ) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N)
    (hf : ∀ k, f k ≠ 0 → Nat.Prime k)
    (ht : ¬ OddRepair.Triple a b) :
    tr3 (pad24 N f) (pad24 N f) (pad24 N f)
      (sam6 (64*N+1) (a,b)).1 (sam6 (64*N+1) (a,b)).2 = 0 := by
  rw [pad24_tr3_exact N f ha hb]
  have hz (k : ℕ) :
      cut24 N f k * cut24 N f (k+6*a) *
        cut24 N f (k+6*(a+b)) = 0 := by
    by_cases h₀ : cut24 N f k = 0
    · rw [h₀, zero_mul, zero_mul]
    by_cases h₁ : cut24 N f (k+6*a) = 0
    · rw [h₁, mul_zero, zero_mul]
    by_cases h₂ : cut24 N f (k+6*(a+b)) = 0
    · rw [h₂, mul_zero]
    exact (ht (triple_of_three_primes
      (cut24_prime N f hf h₀)
      (cut24_prime N f hf h₁)
      (cut24_prime N f hf h₂))).elim
  rw [Finset.sum_eq_zero (fun k _ => hz k), zero_div]

end OddPrimeTransfer

end
end

section
open Finset PolynomialTransfer
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical

noncomputable section

namespace OddPrimeTransfer

lemma pad24_square_bound (N : ℕ) (f : ℕ → ℝ) (L : ℝ)
    (hf : ∀ k ≤ 24*N, (f k)^2 ≤ L^2) :
    E (fun t => pad24 N f t ^ 2) ≤ L^2 := by
  rw [← Econst (N := 64*N+1) (L^2)]
  apply Emono
  intro t
  unfold pad24 cut24
  split
  · rename_i ht
    exact hf _ ht
  · simpa using sq_nonneg L

theorem noTripleRow_bound (N : ℕ) (f g : ℕ → ℝ) (D A L : ℝ)
    (hfourier : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ k ∈ range (24*N+1),
        ((f k - g k : ℝ) : ℂ) *
          GoldbachMajorArc.phase ((k : ℝ) * θ)‖ ≤ D)
    (hf : ∀ k, f k ≠ 0 → Nat.Prime k)
    (hg : ∀ k, 0 ≤ g k)
    (hf2 : ∀ k ≤ 24*N, (f k)^2 ≤ L^2)
    (hg2 : ∀ k ≤ 24*N, (g k)^2 ≤ L^2)
    (hmodel : ∀ a b : ℕ,
      A ≤ ∑ k ∈ range N, g k * g (k+6*a) * g (k+6*(a+b)))
    (hA : 0 ≤ A) :
    ((∑ a ∈ range (N+1),
        (OddRepair.noTripleRow N a).card : ℕ) : ℝ) *
      (A / ((64*N+1 : ℕ) : ℝ))^2 ≤
    9 * (D / ((64*N+1 : ℕ) : ℝ))^2 *
      (L^2)^2 * ((64*N+1 : ℕ) : ℝ)^2 := by
  have hs : ∀ p ∈ range (N+1) ×ˢ range (N+1),
      6*(p.1+p.2) < 64*N+1 := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have h₁ := mem_range.mp hp₁
    have h₂ := mem_range.mp hp₂
    omega
  have htr := transfer_sample6 (pad24 N f) (pad24 N g)
    (pad24_fourier_le N f g hfourier)
    (pad24_square_bound N f L hf2)
    (pad24_square_bound N g L hg2)
    (range (N+1) ×ˢ range (N+1)) hs
  refine le_trans ?_ htr
  rw [Finset.sum_product, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' : a ≤ N := Nat.le_of_lt_succ (mem_range.mp ha)
  calc
    _ = ∑ b ∈ range (N+1),
        if ¬ OddRepair.Triple a b then
          (A / ((64*N+1 : ℕ) : ℝ))^2 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb' : b ≤ N := Nat.le_of_lt_succ (mem_range.mp hb)
      split
      · rename_i ht
        rw [pad24_tr3_zero N f ha' hb' hf ht, zero_sub, neg_sq]
        exact pow_le_pow_left₀
          (div_nonneg hA (Nat.cast_nonneg _))
          (pad24_tr3_lower N g ha' hb' hg (hmodel a b)) 2
      · exact sq_nonneg _

end OddPrimeTransfer

end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace OddSieve


def ps (Q : ℕ) := (range (Q+1)).filter Nat.Prime
def rho (S : Finset ℕ) := ∏ p ∈ S, (1 - 1/(p:ℝ))
def cost (S : Finset ℕ) := ∏ p ∈ S, (1 + 3/(p:ℝ)^(255/256:ℝ))

lemma mem_ps {Q p : ℕ} : p ∈ ps Q ↔ p.Prime ∧ p ≤ Q := by
  simp [ps,and_comm]

lemma harm (S : Finset ℕ) {Q : ℕ} (sub : ∀ p ∈ S, 0 < p ∧ p ≤ Q) :
    ∑ p ∈ S, 1/(p:ℝ) ≤ 1 + Real.log Q := by
  refine le_trans ?_ (harmonic_le_one_add_log Q)
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  exact sum_le_sum_of_subset_of_nonneg
    (fun p h => mem_Icc.mpr (sub p h)) (by intros; positivity)

lemma cost_le {Q X : ℕ} (hQ : 1 ≤ Q) (hx : 0 < X)
    (big : 10^16 ≤ Real.log X) (hq : (Q:ℝ) ≤ (4*Real.log X)^64) :
    cost (ps Q) ≤ (X:ℝ)^(1/2048:ℝ) := by
  have hqr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hl := harm (ps Q) (Q:=Q) fun p h => ⟨(mem_ps.mp h).1.pos,(mem_ps.mp h).2⟩
  let t := (Q:ℝ)^(1/256:ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hqr (by norm_num)
  have ht0 : 0 < t := by linarith
  have hsum : ∑ p ∈ ps Q, 3/(p:ℝ)^(255/256:ℝ) ≤ (3*t)*(1+Real.log Q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    have hp : (0:ℝ) < p := by exact_mod_cast (mem_ps.mp h).1.pos
    have hpq : (p:ℝ)^(1/256:ℝ) ≤ t := Real.rpow_le_rpow hp.le
      (by exact_mod_cast (mem_ps.mp h).2) (by norm_num)
    have e : (p:ℝ)^(1/256:ℝ)*(p:ℝ)^(255/256:ℝ) = p := by
      rw [← Real.rpow_add hp]; norm_num
    have b := mul_le_mul_of_nonneg_right hpq (Real.rpow_nonneg hp.le (255/256))
    rw [e] at b
    field_simp
    nlinarith only [b]
  have small : 1+Real.log Q ≤ 257*t := by
    have hx' : (0:ℝ) < Q := by linarith
    have h := Real.log_le_rpow_div hx'.le (by norm_num : (0:ℝ)<1/256)
    change Real.log Q ≤ t / (1 / 256) at h
    linarith
  have hpow : (t^2)^2 ≤ 4 * Real.log X := by
    have hL : 0 ≤ Real.log X := by linarith
    have h : ((Q:ℝ)^(1/256:ℝ))^256 = Q := by
      rw [← Real.rpow_mul_natCast (by linarith : (0:ℝ) ≤ Q)]; norm_num
    apply le_of_pow_le_pow_left₀ (show (64:ℕ) ≠ 0 by decide) (by positivity)
    rw [← pow_mul, ← pow_mul]
    exact h.trans_le hq
  have hs : 771 * t ^ 2 ≤ Real.log X * (1/2048) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hpow, big, mul_nonneg (show 0 ≤ Real.log X by linarith)
      (show 0 ≤ Real.log X-10^16 by linarith)]
  calc
    _ ≤ ∏ p ∈ ps Q, Real.exp (3/(p:ℝ)^(255/256:ℝ)) := by
      unfold cost
      refine Finset.prod_le_prod₀ (fun p _ => by positivity) ?_
      intro p hp
      linarith [Real.add_one_le_exp (3/(p:ℝ)^(255/256:ℝ))]
    _ = Real.exp (∑ p ∈ ps Q, 3/(p:ℝ)^(255/256:ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < (X:ℝ))]
      exact Real.exp_le_exp.mpr (hsum.trans (by nlinarith only [hs,mul_le_mul_of_nonneg_left small ht0.le]))

end OddSieve
end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace OddSieve


lemma cost_pos (S : Finset ℕ) : 0 < cost S :=
  prod_pos fun i _ => by positivity

lemma rho_bound (Q : ℕ) : 0 < rho (ps Q) ∧ rho (ps Q) ≤ 1 := by
  have pp (p : ℕ) (hp : p ∈ ps Q) : 0 < 1 - 1/(p:ℝ) :=
    sub_pos.mpr ((div_lt_one (by exact_mod_cast (mem_ps.mp hp).1.pos)).mpr
    (by exact_mod_cast (mem_ps.mp hp).1.one_lt))
  exact ⟨prod_pos pp, prod_le_one₀ (fun i h => (pp i h).le)
    (fun i _ => sub_le_self _ (by positivity))⟩

def vol (t : Finset ℕ) := ∏ p ∈ t, p

lemma vol_pos {Q : ℕ} {t : Finset ℕ} (ht : t ∈ (ps Q).powerset) : 0 < vol t :=
  prod_pos fun p hp => (mem_ps.mp (mem_powerset.mp ht hp)).1.pos

lemma vol_inj {Q : ℕ} : Set.InjOn vol ↑(ps Q).powerset := by
  intro u hu v hv h
  exact (Nat.primeFactors_prod (s:=u) (fun p hp => (mem_ps.mp (mem_powerset.mp hu hp)).1)).symm.trans
    ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod
      (fun p hp => (mem_ps.mp (mem_powerset.mp hv hp)).1)))

lemma prod_rat (t : Finset ℕ) (s : ℝ) (hs : 0 < s) :
    (∏ p ∈ t,(p:ℝ))^s = ∏ p ∈ t,(p:ℝ)^s := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [prod_insert hp,prod_insert hp,Real.mul_rpow (by positivity) (by positivity),ih]

lemma norm_tail {Q X : ℕ} (hx : 1 ≤ X)
    (hc : cost (ps Q) ≤ (X:ℝ)^(1/2048:ℝ)) :
    ∏ p ∈ ps Q, (1+1/(p:ℝ)) ≤ 2+Real.log X := by
  let A := (ps Q).powerset
  let B := A.filter fun t => vol t ≤ X
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have low : ∑ t ∈ B, 1/(vol t:ℝ) ≤ 1+Real.log X := by
    rw [← sum_image (f:=fun p : ℕ => 1/(p:ℝ)) (vol_inj.mono (show ↑B ⊆ ↑(ps Q).powerset from
      fun t h => (mem_filter.mp h).1))]
    refine harm _ ?_
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    exact ⟨vol_pos (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have high : ∑ t ∈ A \ B, 1/(vol t:ℝ) ≤ 1 := by
    let c := fun t : Finset ℕ => ∏ p ∈ t, 3/(p:ℝ)^(255/256:ℝ)
    have hcost : ∑ t ∈ A, c t ≤ (X:ℝ)^(1/256:ℝ) := by
      unfold cost at hc
      rw [prod_one_add] at hc
      exact hc.trans (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num))
    apply le_of_mul_le_mul_left _ (show 0 < (X:ℝ)^(1/256:ℝ) by positivity)
    rw [mul_one,mul_sum]
    refine le_trans (b:=∑ t ∈ A \ B, c t) (sum_le_sum ?_)
      ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun t _ _ => by unfold c; positivity)).trans hcost)
    intro t ht
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
    have hu : X ≤ vol t := le_of_not_ge (fun hv => hb (mem_filter.mpr ⟨ha,hv⟩))
    have hv : (0:ℝ) < vol t := by exact_mod_cast vol_pos ha
    calc
      _ ≤ (vol t:ℝ)^(1/256:ℝ) * (1/(vol t:ℝ)) := by gcongr
      _ = 1 / (vol t:ℝ)^(255/256:ℝ) := by
        rw [mul_one_div,div_eq_div_iff hv.ne' (by positivity),← Real.rpow_add hv]
        norm_num
      _ = ∏ p ∈ t, 1/(p:ℝ)^(255/256:ℝ) := by
        unfold vol
        rw [Nat.cast_prod, prod_rat t _ (by norm_num),prod_div_distrib,prod_const_one]
      _ ≤ c t := Finset.prod_le_prod₀ (fun i _ => by positivity)
        (fun i _ => div_le_div_of_nonneg_right (by norm_num) (by positivity))
  rw [prod_one_add]
  have e : (∑ t ∈ A, ∏ p ∈ t, 1/(p:ℝ)) = ∑ t ∈ A, 1/(vol t:ℝ) := by
    simp [vol]
  rw [e, ← sum_sdiff (show B ⊆ A from filter_subset _ _)]
  linarith

lemma rho_large {Q X : ℕ} (hx : 1 ≤ X)
    (hc : cost (ps Q) ≤ (X:ℝ)^(1/2048:ℝ)) :
    1 ≤ rho (ps Q) * (2+Real.log X)^2 := by
  have h0 := (rho_bound Q).1
  refine le_trans (b:=rho (ps Q) * (∏ p ∈ ps Q, (1+1/(p:ℝ)))^2) ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (norm_tail hx hc) 2) h0.le)
  unfold rho
  rw [← prod_pow,← prod_mul_distrib]
  refine one_le_prod₀ ?_
  intro i hi
  have hi' : (2:ℝ) ≤ i := by exact_mod_cast (mem_ps.mp hi).1.two_le
  have hi0 : (0:ℝ) < i := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hi') hi0.le]

end OddSieve
end
end

section
open Finset
open scoped Classical

noncomputable section
namespace InterpSieve

def Valid (Q : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ p ≤ Q ∧ B p ⊆ range p ∧ (B p).card ≤ 3

def raw (B : ℕ → Finset ℕ) (S : Finset ℕ) (n m a : ℕ) : ℝ :=
  ∑ k ∈ range n,
    if k % m = a ∧ ∀ p ∈ S, k % p ∉ B p then (1 : ℝ) else 0

def model (B : ℕ → Finset ℕ) (S : Finset ℕ) (n m : ℕ) : ℝ :=
  (n : ℝ) / m * ∏ p ∈ S, (1 - ((B p).card : ℝ) / p)

def budget (X Q : ℕ) (s : ℝ) (S : Finset ℕ) (m : ℕ) : ℝ :=
  3 * (Q : ℝ) * ((X : ℝ) / m) ^ s *
    ∏ p ∈ S, (1 + 3 / (p : ℝ) ^ s)

theorem raw_card (B : ℕ → Finset ℕ) (S : Finset ℕ) (n m a : ℕ) :
    raw B S n m a =
      (((range n).filter
        (fun k => k % m = a ∧ ∀ p ∈ S, k % p ∉ B p)).card : ℝ) := by
  unfold raw
  rw [← Finset.sum_filter]
  simp

private lemma raw_small (B : ℕ → Finset ℕ) (S : Finset ℕ)
    {n m : ℕ} (a : ℕ) (hn : n ≤ m) :
    0 ≤ raw B S n m a ∧ raw B S n m a ≤ 1 := by
  unfold raw
  constructor
  · apply sum_nonneg
    intro k hk
    split <;> norm_num
  · calc
      _ ≤ ∑ k ∈ range n, if k = a then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro k hk
        rw [Nat.mod_eq_of_lt ((mem_range.mp hk).trans_le hn)]
        by_cases h : k = a
        · rw [ite_eq_left h]
          split <;> norm_num
        · simp [h]
      _ ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split <;> norm_num

private lemma model_small {Q n m : ℕ} {B : ℕ → Finset ℕ}
    {S : Finset ℕ} (hv : Valid Q B S) (hm : 0 < m) (hn : n ≤ m) :
    0 ≤ model B S n m ∧ model B S n m ≤ 1 := by
  have h0 : ∀ p ∈ S, 0 ≤ 1 - ((B p).card : ℝ) / p := by
    intro p hp
    obtain ⟨hpr, _, hsub, _⟩ := hv p hp
    have hc : (B p).card ≤ p := by
      simpa using card_le_card hsub
    exact sub_nonneg.mpr
      ((div_le_one (by exact_mod_cast hpr.pos : (0 : ℝ) < p)).mpr
        (by exact_mod_cast hc))
  have h1 : ∀ p ∈ S, 1 - ((B p).card : ℝ) / p ≤ 1 := by
    intro p hp
    exact sub_le_self _ (by positivity)
  have hn1 : (n : ℝ) / m ≤ 1 :=
    (div_le_one (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
      (by exact_mod_cast hn)
  unfold model
  constructor
  · exact mul_nonneg (by positivity) (prod_nonneg h0)
  · calc
      _ ≤ (n : ℝ) / m * 1 :=
        mul_le_mul_of_nonneg_left (prod_le_one₀ h0 h1) (by positivity)
      _ ≤ 1 := by simpa using hn1

private lemma short_error {Q n m : ℕ} {B : ℕ → Finset ℕ}
    {S : Finset ℕ} (hv : Valid Q B S) (a : ℕ)
    (hm : 0 < m) (hn : n ≤ m) :
    |raw B S n m a - model B S n m| ≤ 1 := by
  obtain ⟨hr0, hr1⟩ := raw_small B S a hn
  obtain ⟨he0, he1⟩ := model_small hv hm hn
  rw [abs_le]
  constructor <;> linarith only [hr0, hr1, he0, he1]

private lemma plain (B : ℕ → Finset ℕ) (n : ℕ)
    {m a : ℕ} (hm : 0 < m) (ha : a < m) :
    |raw B ∅ n m a - (n : ℝ) / m| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ m
    · have hv : Valid 1 B ∅ := by simp [Valid]
      simpa [model] using short_error hv a hm hn
    · let f : ℕ → ℝ := fun k => if k % m = a then 1 else 0
      have hc (t : ℕ) : raw B ∅ t m a = ∑ i ∈ range t, f i := by
        simp [raw, f]
      have head : ∑ i ∈ range m, f i = 1 := by
        calc
          _ = ∑ i ∈ range m, if i = a then (1 : ℝ) else 0 := by
            apply sum_congr rfl
            intro i hi
            simp [f, Nat.mod_eq_of_lt (mem_range.mp hi)]
          _ = 1 := by simp [ha]
      have hadd : raw B ∅ n m a = 1 + raw B ∅ (n - m) m a := by
        rw [hc n, hc (n - m)]
        conv_lhs => rw [← Nat.add_sub_of_le (show m ≤ n by omega)]
        rw [sum_range_add, head]
        apply congrArg (fun z : ℝ => 1 + z)
        apply sum_congr rfl
        intro i hi
        simp only [f, Nat.add_comm m i, Nat.add_mod_right]
      have hdiv : (n : ℝ) / m = 1 + ((n - m : ℕ) : ℝ) / m := by
        rw [Nat.cast_sub (show m ≤ n by omega)]
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        field_simp <;> ring
      rw [hadd, hdiv, add_sub_add_left_eq_sub]
      exact ih (n - m) (by omega)

private lemma budget_one {X Q m : ℕ} {s : ℝ}
    (hQ : 1 ≤ Q) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hm : 0 < m) (hmq : m ≤ X * Q) (S : Finset ℕ) :
    1 ≤ budget X Q s S m := by
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : 1 ≤ (Q : ℝ) * ((X : ℝ) / m) := by
    rw [← mul_div_assoc, one_le_div (by positivity), mul_comm]
    exact_mod_cast hmq
  have he := Real.one_le_rpow hx hs0
  rw [Real.mul_rpow (by positivity) (by positivity)] at he
  have hbase : 1 ≤ (Q : ℝ) * ((X : ℝ) / m) ^ s :=
    he.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le hQr hs1) (by positivity))
  have hprod : 1 ≤ ∏ p ∈ S, (1 + 3 / (p : ℝ) ^ s) := by
    apply Finset.one_le_prod₀
    intro p hp
    exact le_add_of_nonneg_right (by positivity)
  unfold budget
  rw [mul_assoc (3 : ℝ) (Q : ℝ) _]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hbase) hprod

/-- Split into the surviving old class minus the disjoint bad fibers. -/
private lemma raw_insert (B : ℕ → Finset ℕ) (S : Finset ℕ)
    (n m a p : ℕ) (z : ℕ → ℕ)
    (hz : ∀ b ∈ B p, ∀ k : ℕ,
      k % (m * p) = z b ↔ k % m = a ∧ k % p = b) :
    raw B (insert p S) n m a =
      raw B S n m a - ∑ b ∈ B p, raw B S n (m * p) (z b) := by
  unfold raw
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hinner :
      (∑ b ∈ B p,
        if k % (m * p) = z b ∧ ∀ r ∈ S, k % r ∉ B r
        then (1 : ℝ) else 0) =
      if k % p ∈ B p then
        (if k % m = a ∧ ∀ r ∈ S, k % r ∉ B r
          then (1 : ℝ) else 0)
      else 0 := by
    rw [← Finset.sum_ite_eq (B p) (k % p)
      (fun _ => if k % m = a ∧ ∀ r ∈ S, k % r ∉ B r
        then (1 : ℝ) else 0)]
    apply sum_congr rfl
    intro b hb
    simp only [hz b hb k]
    by_cases he : k % p = b <;> simp [he]
  rw [hinner]
  simp only [Finset.forall_mem_insert]
  by_cases he : k % p ∈ B p <;> simp [he]

private lemma crt_fiber {m p a b : ℕ}
    (hm : 0 < m) (hp : 0 < p) (ha : a < m) (hb : b < p)
    (co : m.Coprime p) (k : ℕ) :
    k % (m * p) = (Nat.chineseRemainder co a b).val ↔
      k % m = a ∧ k % p = b := by
  let z := Nat.chineseRemainder co a b
  have hz : z.val < m * p :=
    Nat.chineseRemainder_lt_mul co a b hm.ne' hp.ne'
  have hma : z.val % m = a % m := z.property.1
  have hpb : z.val % p = b % p := z.property.2
  have hk : k % (m * p) = z.val ↔ k ≡ z.val [MOD m * p] := by
    change _ ↔ k % (m * p) = z.val % (m * p)
    rw [Nat.mod_eq_of_lt hz]
  change k % (m * p) = z.val ↔ _
  rw [hk, ← Nat.modEq_and_modEq_iff_modEq_mul co]
  change k % m = z.val % m ∧ k % p = z.val % p ↔ _
  rw [hma, hpb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private lemma model_insert (B : ℕ → Finset ℕ) (S : Finset ℕ)
    (n m p : ℕ) (hp : p ∉ S) :
    model B (insert p S) n m =
      model B S n m - ∑ _b ∈ B p, model B S n (m * p) := by
  unfold model
  rw [prod_insert hp, sum_const, nsmul_eq_mul, Nat.cast_mul,
    div_mul_eq_div_div]
  ring

private lemma budget_insert (X Q : ℕ) (s : ℝ) (S : Finset ℕ)
    (m p : ℕ) (hp : p ∉ S) :
    budget X Q s (insert p S) m =
      budget X Q s S m + 3 * budget X Q s S (m * p) := by
  unfold budget
  rw [prod_insert hp, Nat.cast_mul, div_mul_eq_div_div,
    Real.div_rpow (by positivity : (0 : ℝ) ≤ (X : ℝ) / m)
      (Nat.cast_nonneg p) s]
  ring

theorem error_bound {X Q n : ℕ} {s : ℝ}
    (hQ : 1 ≤ Q) (_hQX : Q ≤ X) (hn : n ≤ X)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (B : ℕ → Finset ℕ) (S : Finset ℕ) :
    Valid Q B S →
    ∀ m a : ℕ, 0 < m → m ≤ X * Q → a < m →
      (∀ p ∈ S, m.Coprime p) →
      |raw B S n m a - model B S n m| ≤ budget X Q s S m := by
  induction S using Finset.induction_on with
  | empty =>
    intro hv m a hm hmq ha hco
    have h0 : |raw B ∅ n m a - model B ∅ n m| ≤ 1 := by
      simpa [model] using plain B n hm ha
    exact h0.trans (budget_one hQ hs0 hs1 hm hmq ∅)
  | @insert p S hp ih =>
    intro hv m a hm hmq ha hco
    by_cases hshort : n ≤ m
    · exact (short_error hv a hm hshort).trans
        (budget_one hQ hs0 hs1 hm hmq (insert p S))
    obtain ⟨hpr, hpQ, hsub, hcard⟩ := hv p (mem_insert_self _ _)
    have hv' : Valid Q B S :=
      fun r hr => hv r (mem_insert_of_mem hr)
    have hco' : ∀ r ∈ S, m.Coprime r :=
      fun r hr => hco r (mem_insert_of_mem hr)
    have co : m.Coprime p := hco p (mem_insert_self _ _)
    have hmX : m ≤ X := by omega
    have hmp : 0 < m * p := Nat.mul_pos hm hpr.pos
    have hmpQ : m * p ≤ X * Q := Nat.mul_le_mul hmX hpQ
    have hcop : ∀ r ∈ S, (m * p).Coprime r := by
      intro r hr
      have hne : p ≠ r := by
        intro he
        exact hp (he.symm ▸ hr)
      exact Nat.coprime_mul_iff_left.mpr
        ⟨hco' r hr, (Nat.coprime_primes hpr (hv' r hr).1).mpr hne⟩
    let z : ℕ → ℕ := fun b => (Nat.chineseRemainder co a b).val
    have hzl (b : ℕ) : z b < m * p :=
      Nat.chineseRemainder_lt_mul co a b hm.ne' hpr.ne_zero
    have hz : ∀ b ∈ B p, ∀ k : ℕ,
        k % (m * p) = z b ↔ k % m = a ∧ k % p = b := by
      intro b hb k
      exact crt_fiber hm hpr.pos ha (mem_range.mp (hsub hb)) co k
    have hold := ih hv' m a hm hmq ha hco'
    have heach (b : ℕ) :
        |raw B S n (m * p) (z b) - model B S n (m * p)| ≤
          budget X Q s S (m * p) :=
      ih hv' (m * p) (z b) hmp hmpQ (hzl b) hcop
    have hnonneg : 0 ≤ budget X Q s S (m * p) :=
      zero_le_one.trans (budget_one hQ hs0 hs1 hmp hmpQ S)
    have hbad :
        |∑ b ∈ B p, (raw B S n (m * p) (z b) - model B S n (m * p))| ≤
          3 * budget X Q s S (m * p) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _b ∈ B p, budget X Q s S (m * p) :=
          sum_le_sum fun b _ => heach b
        _ = ((B p).card : ℝ) * budget X Q s S (m * p) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ 3 * budget X Q s S (m * p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnonneg
    rw [raw_insert B S n m a p z hz, model_insert B S n m p hp,
      budget_insert X Q s S m p hp, sub_sub_sub_comm,
      ← Finset.sum_sub_distrib]
    rw [abs_le] at hold hbad ⊢
    constructor <;> linarith only [hold.1, hold.2, hbad.1, hbad.2]

end InterpSieve
end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace OddSieve


-- The rational approximation and uniform class estimates below specialize
-- EstermannAlmostAllPolylog (GoldbachMajorArc.Polylog and its minor arcs).
theorem log_le_dyadic {n : ℕ} (hn : 8 ≤ n) :
    Real.log n ≤ (Nat.log 2 (n + 2) : ℝ) := by
  let k := Nat.log 2 (n+2)
  have hk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow : n < 2 ^ (k+1) := by have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+2); dsimp [k]; omega
  have hl := Real.log_le_log hnpos (by exact_mod_cast hpow.le : (n:ℝ) ≤ 2^(k+1))
  rw [Real.log_pow] at hl
  push_cast at hl
  have hlog : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  change _ ≤ (k:ℝ)
  calc _ ≤ ((k:ℝ)+1)*Real.log 2 := hl
       _ ≤ (k+1)*(3/4:ℝ) := by gcongr
       _ ≤ k := by linarith

theorem minor_approximant (Q n : ℕ) (t : ℝ) (hQ : 1 ≤ Q) (hQn : Q ≤ n)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hminor : t ∉ {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t - a/(q:ℝ)| ≤ (Q:ℝ)/(q*n)}) :
    ∃ q a : ℕ, Q < q ∧ q ≤ n / Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t - a/(q:ℝ)| ≤ 1 / ((q:ℝ)*((n/Q : ℕ)+1 : ℝ)) := by
  let B := n / Q
  have hB : 0 < B := Nat.div_pos hQn hQ
  obtain ⟨s,hs,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  have hdpos : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hQB : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Rat.cast_def, mul_comm ((B : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * s.den - s.num| < 1 := by
    have h := (mul_le_mul_of_nonneg_right hs hdpos.le)
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos] at h
    rw [sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_lt.mp hclose
  have ht0 : 0 ≤ t * s.den := mul_nonneg ht.1 hdpos.le
  have ht1 : t * s.den ≤ s.den := by simpa using mul_le_mul_of_nonneg_right ht.2 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < s.num by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by exact_mod_cast (show (s.num : ℝ) < s.den + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs : ℝ) = s.num := by
    calc (s.num.natAbs : ℝ) = ((s.num.natAbs : ℤ) : ℝ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by exact_mod_cast (show (s.num.natAbs : ℤ) ≤ s.den by omega)
  rw [← hcast'] at hs
  refine ⟨s.den, s.num.natAbs, ?_, hd, hle, s.reduced, hs⟩
  by_contra! hsmall
  apply hminor
  refine ⟨s.den, s.num.natAbs, s.pos, hsmall, hle, s.reduced, hs.trans ?_⟩
  have hbound : (n : ℝ) < Q * ((B : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n hQ
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hbound.le hdpos.le]


private theorem nat_log_two_le {u : ℕ} (hu : 1 ≤ u) :
    (Nat.log 2 u : ℝ) ≤ 2 * Real.log u := by
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast hu)
  have h₂ := Real.log_two_gt_d9
  have h := Real.natLog_le_logb u 2
  simp only [Nat.cast_ofNat, Real.logb] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr ?_)
  nlinarith only [mul_nonneg hL (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]
private theorem class_error_trivial (u q b : ℕ) (hq : 0 < q) :
    |classError (u + 1) q b| ≤ (Real.log 4 + 1) * ((u : ℝ) + 1) := by
  have hw (k : ℕ) : 0 ≤ primeWeight k := by
    unfold primeWeight
    split_ifs with h
    · exact Real.log_nonneg (by exact_mod_cast h.one_le)
    · exact le_rfl
  have hmass : classMass (u + 1) q b ≤ Real.log 4 * u := by
    unfold classMass
    calc
      _ ≤ ∑ k ∈ range (u + 1), primeWeight k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => hw k)
      _ = Chebyshev.theta u := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, sum_filter]; rfl
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfrac : ((u + 1 : ℕ) : ℝ) / q.totient ≤ (u : ℝ) + 1 := by
    push_cast
    exact div_le_self (by positivity) hφ
  push_cast at hfrac
  have hm : 0 ≤ classMass (u + 1) q b := sum_nonneg (fun k _ => hw k)
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold classError
  split_ifs
  · apply abs_le.mpr
    constructor <;> push_cast <;> nlinarith [show 0 ≤ ((u : ℝ) + 1) / q.totient by positivity,
      mul_nonneg hlog (Nat.cast_nonneg (α := ℝ) u)]
  · rw [sub_zero, abs_of_nonneg hm]
    linarith [Nat.cast_nonneg (α := ℝ) u]
theorem uniform_classes (B K : ℕ) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ q b m : ℕ, 0 < q → q ≤ cutoff B n →
      b < q → m ≤ n + 1 → |classError m q b| ≤ errorEnvelope B K M n := by
  obtain ⟨M, hM, x₀, hx₀, hAP⟩ := all_class_error ((K+1 : ℕ) : ℝ) ((2*B : ℕ) : ℝ) (by positivity) (by positivity)
  refine ⟨M, hM, ?_⟩
  have hlim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hroot := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlim.eventually_ge_atTop 16,
    hroot.eventually_ge_atTop x₀] with n hn hL hrootN
  change (16 : ℝ) ≤ Real.log n at hL
  change x₀ ≤ Real.sqrt n at hrootN
  intro q b m hq hQ hb hm
  have hnL : 0 < Real.log n := by linarith
  have hQ' : (q : ℝ) ≤ (4 * Real.log n) ^ B :=
    (show (q : ℝ) ≤ cutoff B n by exact_mod_cast hQ).trans (cutoff_le_log B hn)
  have hconst : 0 < Real.log 4 + 1 := by positivity
  have henv : 0 ≤ errorEnvelope B K M n := by unfold errorEnvelope; positivity
  cases m with
  | zero => simpa [classError, classMass] using henv
  | succ u =>
    have hun : u ≤ n := by have := hm; omega
    have hun' : (u : ℝ) ≤ n := by exact_mod_cast hun
    by_cases hs : (u : ℝ) < Real.sqrt n
    · refine (class_error_trivial u q b hq).trans ?_
      have hsmall := mul_le_mul_of_nonneg_left (add_le_add hs.le (le_refl (1 : ℝ))) hconst.le
      unfold errorEnvelope
      linarith [show 0 ≤ M * 2 ^ (K+1) * n / (Real.log n) ^ (K+1) by positivity,
        show 0 ≤ (2 * 4 ^ B) * (Real.log n) ^ (B+1) by positivity, show 0 ≤ 2 * Real.sqrt n * Real.log n by positivity]
    · have hsu := le_of_not_gt hs
      have hux : x₀ ≤ (u : ℝ) := hrootN.trans hsu
      have hu1 : (1 : ℝ) < u := hx₀.trans_le hux
      have huL := Real.log_pos hu1
      have hhalf := Real.log_le_log (by linarith : 0 < Real.sqrt n) hsu
      rw [Real.log_sqrt (Nat.cast_nonneg n)] at hhalf
      have hupper := Real.log_le_log (by linarith : 0 < (u : ℝ)) hun'
      have hu8 : 8 ≤ Real.log u := by linarith
      have hbase : 4 * Real.log n ≤ (Real.log u) ^ 2 := by
        nlinarith only [hhalf, hu8, mul_nonneg huL.le (sub_nonneg.mpr hu8)]
      have hmod : (q : ℝ) ≤ (Real.log u) ^ (2*B : ℕ) := by
        rw [pow_mul]
        exact hQ'.trans (pow_le_pow_left₀ (by positivity) hbase B)
      have hraw := hAP u q b hux hq (by simpa only [Real.rpow_natCast] using hmod) hb
      have hrpow : (Real.log u) ^ (-((K+1 : ℕ) : ℝ)) = 1 / (Real.log u) ^ (K+1) := by
        rw [Real.rpow_neg huL.le, Real.rpow_natCast, one_div]
      rw [hrpow, ← div_eq_mul_one_div] at hraw
      have hpow := pow_le_pow_left₀ hnL.le (show Real.log n ≤ 2 * Real.log u by linarith) (K+1)
      rw [mul_pow] at hpow
      have hmain : M * (u : ℝ) / (Real.log u) ^ (K+1) ≤ M * 2 ^ (K+1) * n / (Real.log n) ^ (K+1) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        calc
          _ ≤ (M * n) * (2 ^ (K+1) * (Real.log u) ^ (K+1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hun' hM.le) hpow (by positivity) (by positivity)
          _ = _ := by ring
      have hNat := (nat_log_two_le (u := u) (by exact_mod_cast hu1.le)).trans
        (mul_le_mul_of_nonneg_left hupper (by norm_num : (0 : ℝ) ≤ 2))
      have hlogq : Real.log q ≤ (4 * Real.log n) ^ B :=
        (Real.log_le_self (Nat.cast_nonneg q)).trans hQ'
      have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
      have herr := mul_le_mul hNat hlogq hlogq0 (by positivity)
      have hsqrt := mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hun') (by norm_num : (0 : ℝ) ≤ 2))
        hupper huL.le (by positivity)
      have herr' : (Nat.log 2 u : ℝ) * Real.log q ≤ (2 * 4 ^ B) * (Real.log n) ^ (B+1) := by
        refine herr.trans_eq ?_
        rw [mul_pow, pow_succ]
        ring
      unfold errorEnvelope
      linarith only [hraw, hmain, herr', hsqrt,
        mul_nonneg hconst.le (show 0 ≤ Real.sqrt n + 1 by positivity)]

lemma absorb {a b n : ℝ} (hn : 0 < n) (hb : 0 < b) (h : b*a/n<1) : a ≤ n/b :=
  (le_div_iff₀ hb).mpr ((mul_comm _ _).trans_le ((div_lt_one hn).mp h).le)

lemma tiny_classes_general (B k : ℕ) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ q b m : ℕ, 0 < q → q ≤ cutoff B n →
      b < q → m ≤ n+1 → |classError m q b| ≤ (n:ℝ)/(Real.log n)^k := by
  obtain ⟨M,_,hu⟩ := uniform_classes B k hB
  filter_upwards [hu, (envelope_saving B k M).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop (2:ℕ)] with n hn hs hN
  intro q b m hq hc hb hm
  have h : (1:ℝ) < n := by exact_mod_cast hN
  have h' := Real.log_pos h
  have hn0 : (0:ℝ) < n := by linarith
  change (Real.log n)^k * errorEnvelope B k M n / n < 1 at hs
  apply le_trans (hn q b m hq hc hb hm)
  exact absorb (a:=errorEnvelope B k M n) hn0 (pow_pos h' k) hs

lemma tiny_classes (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q b m : ℕ, 0 < q → q ≤ cutoff 64 n →
      b < q → m ≤ n+1 → |classError m q b| ≤ (n:ℝ)/(Real.log n)^k :=
  tiny_classes_general 64 k (by decide)

end OddSieve
end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology

noncomputable section
namespace OddRepair

/-- Subtracting the initial segment ending just before K retains both K and N. -/
lemma classMass_interval (K N a : ℕ) (hKN : K ≤ N) :
    classMass (N+1) 6 (a % 6) - classMass K 6 (a % 6) =
      ∑ t ∈ classPrimes K N a, Real.log (t : ℝ) := by
  classical
  let F : ℕ → ℝ := fun t =>
    if t % 6 = a % 6 then primeWeight t else 0
  have he := Finset.sum_Ico_eq_sub F (show K ≤ N+1 by omega)
  rw [Finset.Ico_add_one_right_eq_Icc] at he
  calc
    _ = ∑ t ∈ Icc K N, F t := by
      simpa only [classMass, Finset.sum_filter, F] using he.symm
    _ = _ := by
      unfold classPrimes
      rw [Finset.sum_filter]
      refine sum_congr rfl ?_
      intro t _
      by_cases hp : Nat.Prime t <;>
        by_cases hm : t % 6 = a % 6 <;>
          simp [F, primeWeight, ← Nat.prime_iff, hp, hm]

lemma classMass_interval_le (K N a : ℕ) (hKN : K ≤ N) :
    classMass (N+1) 6 (a % 6) - classMass K 6 (a % 6) ≤
      ((classPrimes K N a).card : ℝ) * Real.log N := by
  rw [classMass_interval K N a hKN]
  calc
    _ ≤ ∑ _t ∈ classPrimes K N a, Real.log N := by
      refine sum_le_sum ?_
      intro t ht
      obtain ⟨htI,hp,_⟩ := mem_filter.mp ht
      have hpos : (0 : ℝ) < t :=
        Nat.cast_pos.mpr (Nat.prime_iff.mpr hp).pos
      exact Real.log_le_log hpos
        (by exact_mod_cast (mem_Icc.mp htI).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Both errors are measured against the same N, even for the short initial segment of length K. -/
lemma class_many6 {K N r a : ℕ}
    (hKN : 4*K ≤ N)
    (hn : (0 : ℝ) < N)
    (hL : 128 ≤ Real.log N)
    (hr : (r : ℝ) * (Real.log N)^2 ≤ N)
    (ha : (a % 6).Coprime 6)
    (hi : |classError (N+1) 6 (a % 6)| ≤
      (N : ℝ) / (Real.log N)^2)
    (lo : |classError K 6 (a % 6)| ≤
      (N : ℝ) / (Real.log N)^2) :
    16*r < (classPrimes K N a).card := by
  have hφ : (6 : ℕ).totient = 2 := by decide
  have hi' := (abs_le.mp hi).1
  have lo' := (abs_le.mp lo).2
  rw [classError, if_pos ha, hφ] at hi' lo'
  push_cast at hi' lo'
  have hL0 : 0 < Real.log N := by linarith
  have hKN' : (4 : ℝ)*K ≤ N := by exact_mod_cast hKN
  have hsq : (16 : ℝ) ≤ (Real.log N)^2 := by
    nlinarith only [hL, sq_nonneg (Real.log N - 128)]
  have herr : (N : ℝ)/(Real.log N)^2 ≤ (N : ℝ)/16 :=
    div_le_div_of_nonneg_left hn.le (by norm_num) hsq
  have hmass : (N : ℝ)/4 ≤
      classMass (N+1) 6 (a % 6) - classMass K 6 (a % 6) := by
    linarith only [hi',lo',hKN',herr]
  have hcount := hmass.trans (classMass_interval_le K N a (by omega))
  have hrL : 128 * ((r : ℝ) * Real.log N) ≤ N := by
    calc
      _ ≤ (r : ℝ) * (Real.log N)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hL
          (mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hL0.le)]
      _ ≤ _ := hr
  by_contra! h
  have h' : ((classPrimes K N a).card : ℝ) ≤ 16*(r : ℝ) := by
    exact_mod_cast h
  have hsmall := hcount.trans
    (mul_le_mul_of_nonneg_right h' hL0.le)
  linarith only [hsmall,hrL,hn]

/-- The fourth-power error fits the integer floor chosen at exponent two. -/
lemma floor_budget {N M : ℕ}
    (hn : (0 : ℝ) < N)
    (hL : 128 ≤ Real.log N)
    (hlarge : (Real.log N)^2 < (N : ℝ))
    (hb : (M : ℝ) ≤ (N : ℝ)^2 / (Real.log N)^4) :
    let r := ⌊(N : ℝ) / (Real.log N)^2⌋₊
    128*r ≤ N ∧ M ≤ N*r ∧
      (r : ℝ) * (Real.log N)^2 ≤ N := by
  let r := ⌊(N : ℝ) / (Real.log N)^2⌋₊
  change 128*r ≤ N ∧ M ≤ N*r ∧
    (r : ℝ) * (Real.log N)^2 ≤ N
  have hL0 : 0 < Real.log N := by linarith
  have hsq : (128 : ℝ) ≤ (Real.log N)^2 := by
    nlinarith only [hL, sq_nonneg (Real.log N - 128)]
  have hsq0 : 0 < (Real.log N)^2 := by positivity
  have hr0 : (r : ℝ) ≤ (N : ℝ)/(Real.log N)^2 :=
    Nat.floor_le (by positivity)
  have hr1 : (N : ℝ)/(Real.log N)^2 < (r : ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hrM : (r : ℝ) * (Real.log N)^2 ≤ N :=
    (le_div_iff₀ hsq0).mp hr0
  have hrpos : 1 ≤ r := by
    have h₁ : (1 : ℝ) < (N : ℝ)/(Real.log N)^2 :=
      (one_lt_div hsq0).mpr hlarge
    exact Nat.le_floor (by simpa using h₁.le)
  have hrpos' : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
  have h128 : 128*(r : ℝ) ≤ N := by
    nlinarith only [hrM, mul_le_mul_of_nonneg_left hsq
      (Nat.cast_nonneg (α:=ℝ) r)]
  have hfour : (N : ℝ)/(Real.log N)^4 ≤ r := by
    calc
      _ = ((N : ℝ)/(Real.log N)^2)/(Real.log N)^2 := by
        field_simp <;> ring
      _ ≤ _ := by
        apply (div_le_iff₀ hsq0).mpr
        nlinarith only [hr1,hrpos',mul_le_mul_of_nonneg_left hsq
          (Nat.cast_nonneg (α:=ℝ) r)]
  have hM : (M : ℝ) ≤ (N : ℝ)*(r : ℝ) := by
    calc
      _ ≤ (N : ℝ)^2 / (Real.log N)^4 := hb
      _ = (N : ℝ) * ((N : ℝ)/(Real.log N)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfour hn.le
  exact ⟨by exact_mod_cast h128, by exact_mod_cast hM, hrM⟩

lemma six_le_cutoff {N : ℕ} (hN : 8 ≤ N) :
    6 ≤ cutoff 64 N := by
  have hlog : 2 ≤ Nat.log 2 (N+2) :=
    Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
      (by norm_num <;> omega)
  unfold cutoff
  calc
    6 ≤ (2 : ℕ)^64 := by norm_num
    _ ≤ (Nat.log 2 (N+2))^64 := Nat.pow_le_pow_left hlog 64

/-- The only remaining input is the quantified missing-triple estimate. -/
theorem supply_of_missing
    (hbad : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (noTripleRow N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4) :
    Supply := by
  intro K
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hratio : Tendsto
      (fun N : ℕ => (Real.log N)^2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hsmall := hratio.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  suffices h : ∀ᶠ N : ℕ in atTop, ∃ r : ℕ, K ≤ N ∧ 128*r ≤ N ∧
      (∑ a ∈ range (N+1), (noTripleRow N a).card) ≤ N*r ∧
      16*r < (classPrimes K N 5).card ∧
      16*r < (classPrimes K N 7).card by
    exact h.exists
  filter_upwards [hbad, OddSieve.tiny_classes 2,
    eventually_ge_atTop (8 : ℕ), eventually_ge_atTop (4*K),
    hlog.eventually_ge_atTop 128, hsmall] with N hb hc h8 hK hL hs
  change (128 : ℝ) ≤ Real.log N at hL
  change (Real.log N)^2 / (N : ℝ) < 1 at hs
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlarge : (Real.log N)^2 < (N : ℝ) := (div_lt_one hn).mp hs
  let r := ⌊(N : ℝ)/(Real.log N)^2⌋₊
  have hb' : 128*r ≤ N ∧
      (∑ a ∈ range (N+1), (noTripleRow N a).card) ≤ N*r ∧
      (r : ℝ) * (Real.log N)^2 ≤ N :=
    floor_budget hn hL hlarge hb
  have hcut := six_le_cutoff h8
  have many (a : ℕ) (ha : (a % 6).Coprime 6) :
      16*r < (classPrimes K N a).card := by
    apply class_many6 (K:=K) (N:=N) (r:=r) (a:=a)
      hK hn hL hb'.2.2 ha
    · exact hc 6 (a % 6) (N+1) (by decide) hcut
        (Nat.mod_lt _ (by decide)) le_rfl
    · exact hc 6 (a % 6) K (by decide) hcut
        (Nat.mod_lt _ (by decide)) (by omega)
  exact ⟨r,by omega,hb'.1,hb'.2.1,
    many 5 (by decide),many 7 (by decide)⟩

theorem interpolation_of_missing
    (hbad : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (noTripleRow N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4) :
    ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
      (∀ a b c d : ℕ, Prime a → Prime b → Prime c → Prime d →
        Odd a → Odd b → Odd c → Odd d →
        a + b = c + d → g a + g b = g c + g d) →
      ∀ p : ℕ, Prime p → Odd p →
        g p = g 3 + (((p : ℤ) - 3) / 2) • (g 5 - g 3) :=
  interpolation_of_supply (supply_of_missing hbad)

end OddRepair
end
end

section
open Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337
open scoped Classical

noncomputable section

namespace OddPrimeSieve

def roll (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

private lemma roll_pos {S t : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (ht : t ∈ S.powerset) :
    0 < roll t := by
  exact Finset.prod_pos fun p hp => (hS p (mem_powerset.mp ht hp)).pos

private lemma roll_injective {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn roll (↑S.powerset : Set (Finset ℕ)) := by
  intro t ht u hu he
  have ht' : ∀ p ∈ t, p.Prime :=
    fun p hp => hS p (mem_powerset.mp ht hp)
  have hu' : ∀ p ∈ u, p.Prime :=
    fun p hp => hS p (mem_powerset.mp hu hp)
  exact (Nat.primeFactors_prod ht').symm.trans
    ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod hu'))

private lemma roll_dvd_iff {S t : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (ht : t ∈ S.powerset) (k : ℕ) :
    (∀ p ∈ t, p ∣ k) ↔ roll t ∣ k := by
  constructor
  · intro h
    exact Finset.prod_primes_dvd k
      (fun p hp => (hS p (mem_powerset.mp ht hp)).prime) h
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp) h

private lemma sieve_expand (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (k : ℕ) (z : ℂ) :
    (if ∀ p ∈ S, ¬ p ∣ k then z else 0) =
      ∑ t ∈ S.powerset,
        (-1 : ℂ)^t.card * (if roll t ∣ k then z else 0) := by
  let g : ℕ → ℂ := fun p => if p ∣ k then -1 else 0
  have he :
      (if ∀ p ∈ S, ¬ p ∣ k then z else 0) =
        (∏ p ∈ S, (1 + g p)) * z := by
    by_cases h : ∀ p ∈ S, ¬ p ∣ k
    · have hp : (∏ p ∈ S, (1 + g p)) = 1 :=
        Finset.prod_eq_one fun p hp => by simp [g, h p hp]
      rw [if_pos h, hp, one_mul]
    · rw [if_neg h]
      push Not at h
      obtain ⟨p, hp, hd⟩ := h
      have hz : 1 + g p = 0 := by simp [g, hd]
      rw [Finset.prod_eq_zero (f := fun p => 1 + g p) hp hz, zero_mul]
  rw [he, Finset.prod_one_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hd := roll_dvd_iff hS ht k
  simp only [g, Finset.prod_ite_zero, hd, Finset.prod_const,
    ite_mul, zero_mul, mul_ite, mul_zero]

private lemma multiples_Ioc (N d : ℕ) (hd : 0 < d) (f : ℕ → ℂ) :
    (∑ k ∈ Ioc 0 N, if d ∣ k then f k else 0) =
      ∑ b ∈ Ioc 0 (N/d), f (d*b) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_nbij' (fun b : ℕ => d*b) (fun k : ℕ => k/d)
  · intro b hb
    obtain ⟨hb0, hbN⟩ := mem_Ioc.mp hb
    have hle : d*b ≤ N := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hbN
    exact mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hb0, hle⟩, dvd_mul_right d b⟩
  · intro k hk
    obtain ⟨hkN, hdvd⟩ := mem_filter.mp hk
    obtain ⟨hk0, hkle⟩ := mem_Ioc.mp hkN
    exact mem_Ioc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hk0 hdvd) hd, Nat.div_le_div_right hkle⟩
  · intro b _
    exact Nat.mul_div_cancel_left b hd
  · intro k hk
    exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro b _
    rfl

def phaseBlock (θ : ℝ) (N d : ℕ) : ℂ :=
  ∑ b ∈ Ioc 0 (N/d), RealPhase.phase (θ * (d*b : ℕ))

private lemma sieve_blocks (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (θ : ℝ) (N : ℕ) :
    (∑ k ∈ Ioc 0 N,
      if ∀ p ∈ S, ¬ p ∣ k then RealPhase.phase (θ*k) else 0) =
      ∑ t ∈ S.powerset, (-1 : ℂ)^t.card * phaseBlock θ N (roll t) := by
  simp_rw [sieve_expand S hS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.mul_sum]
  exact congrArg (fun z : ℂ => (-1 : ℂ)^t.card * z)
    (multiples_Ioc N (roll t) (roll_pos hS ht)
      (fun k => RealPhase.phase (θ*k)))

private lemma phaseBlock_trivial (θ : ℝ) (N d : ℕ) :
    ‖phaseBlock θ N d‖ ≤ (N : ℝ) / d := by
  unfold phaseBlock
  calc
    _ ≤ ∑ b ∈ Ioc 0 (N/d),
          ‖RealPhase.phase (θ * (d*b : ℕ))‖ :=
      norm_sum_le _ _
    _ = ((N/d : ℕ) : ℝ) := by
      simp [RealPhase.norm_phase, Nat.card_Ioc]
    _ ≤ (N : ℝ) / d := Nat.cast_div_le

private lemma small_blocks (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (N A : ℕ) :
    (∑ t ∈ S.powerset.filter (fun t => roll t ≤ A),
      ‖phaseBlock θ N (roll t)‖) ≤
      RealTypeI.hyperbolicCost (N : ℝ) A q := by
  let T := S.powerset.filter (fun t => roll t ≤ A)
  have hi : Set.InjOn roll (↑T : Set (Finset ℕ)) := by
    intro t ht u hu he
    exact roll_injective hS
      (mem_filter.mp (show t ∈ T from ht)).1
      (mem_filter.mp (show u ∈ T from hu)).1 he
  have hs : T.image roll ⊆ Ioc 0 A := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    obtain ⟨htS, htA⟩ := mem_filter.mp ht
    exact mem_Ioc.mpr ⟨roll_pos hS htS, htA⟩
  calc
    _ = ∑ d ∈ T.image roll, ‖phaseBlock θ N d‖ := by
      rw [Finset.sum_image hi]
    _ ≤ ∑ d ∈ Ioc 0 A, ‖phaseBlock θ N d‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => norm_nonneg _)
    _ ≤ RealTypeI.hyperbolicCost (N : ℝ) A q := by
      refine le_trans ?_
        (VaughanHyperbolic.sum_variable_reciprocal_Ioc_le
          θ a q hq hcop happrox N A)
      exact Finset.sum_le_sum fun d _ =>
        VaughanHyperbolic.norm_phase_Ioc_mul_le_variable θ N d (N/d) le_rfl

private lemma roll_rank_factor (t : Finset ℕ) (s : ℝ) :
    1 / (roll t : ℝ)^s ≤ ∏ p ∈ t, 3 / (p : ℝ)^s := by
  induction t using Finset.induction_on with
  | empty => simp [roll]
  | @insert p t hp ih =>
    have he : roll (insert p t) = p * roll t := by
      simp only [roll, Finset.prod_insert hp]
    rw [Finset.prod_insert hp, he, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    calc
      _ = (1 / (p : ℝ)^s) * (1 / (roll t : ℝ)^s) := by
        rw [div_mul_div_comm, one_mul]
      _ ≤ _ := mul_le_mul
        (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 3)
          (by positivity))
        ih (by positivity) (by positivity)

private lemma rankin_tail (N A : ℕ) (hA : 0 < A)
    (s : ℝ) (hs : s < 1) (t : Finset ℕ) (ht : A < roll t) :
    (N : ℝ) / roll t ≤
      ((N : ℝ) / (A : ℝ)^(1-s)) * ∏ p ∈ t, 3 / (p : ℝ)^s := by
  have hd : 0 < (roll t : ℝ) := by
    exact_mod_cast hA.trans ht
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  have had : (A : ℝ) ≤ (roll t : ℝ) := by exact_mod_cast ht.le
  have hprod : (A : ℝ)^(1-s) * (roll t : ℝ)^s ≤ (roll t : ℝ) := by
    calc
      _ ≤ (roll t : ℝ)^(1-s) * (roll t : ℝ)^s :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hAr.le had (sub_nonneg.mpr hs.le))
          (by positivity)
      _ = (roll t : ℝ) := by
        rw [← Real.rpow_add hd, sub_add_cancel, Real.rpow_one]
  calc
    _ ≤ (N : ℝ) / ((A : ℝ)^(1-s) * (roll t : ℝ)^s) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ = ((N : ℝ) / (A : ℝ)^(1-s)) * (1 / (roll t : ℝ)^s) := by
      rw [div_mul_div_comm, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (roll_rank_factor t s) (by positivity)

theorem sieve_phase_minor (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (N A : ℕ) (_hN : 0 < N) (hA : 0 < A)
    (s : ℝ) (_hs0 : 0 < s) (hs1 : s < 1) :
    ‖∑ k ∈ Ioc 0 N,
      if ∀ p ∈ S, ¬ p ∣ k then RealPhase.phase (θ*k) else 0‖ ≤
      RealTypeI.hyperbolicCost (N : ℝ) A q +
        ((N : ℝ) / (A : ℝ)^(1-s)) *
          ∏ p ∈ S, (1 + 3 / (p : ℝ)^s) := by
  rw [sieve_blocks S hS θ N]
  calc
    _ ≤ ∑ t ∈ S.powerset, ‖phaseBlock θ N (roll t)‖ := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact le_rfl
    _ ≤ ∑ t ∈ S.powerset,
        ((if roll t ≤ A then ‖phaseBlock θ N (roll t)‖ else 0) +
          ((N : ℝ) / (A : ℝ)^(1-s)) * ∏ p ∈ t, 3 / (p : ℝ)^s) := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : roll t ≤ A
      · rw [if_pos ht]
        exact le_add_of_nonneg_right
          (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun _ _ => by positivity))
      · rw [if_neg ht, zero_add]
        exact (phaseBlock_trivial θ N (roll t)).trans
          (rankin_tail N A hA s hs1 t (lt_of_not_ge ht))
    _ = (∑ t ∈ S.powerset.filter (fun t => roll t ≤ A),
            ‖phaseBlock θ N (roll t)‖) +
          ((N : ℝ) / (A : ℝ)^(1-s)) *
            ∏ p ∈ S, (1 + 3 / (p : ℝ)^s) := by
      rw [Finset.sum_add_distrib, Finset.sum_filter,
        Finset.prod_one_add, Finset.mul_sum]
    _ ≤ _ := add_le_add_left
      (small_blocks S hS θ a q hq hcop happrox N A) _

end OddPrimeSieve

end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace OddSieve

open InterpSieve

def weight (Q k : ℕ) : ℝ := if ∀ p ∈ ps Q, ¬ p ∣ k then 1 else 0

def restP (Q q : ℕ) := ps Q \ q.primeFactors

lemma residue_eq {b q k p : ℕ} (he : k % q = b) (h : p ∣ q) : p ∣ k ↔ p ∣ b := by
  rw [← he]
  exact (Nat.dvd_mod_iff h).symm

lemma admitted {Q q : ℕ} (hq : 0 < q) (hQ : q ≤ Q) :
    q.primeFactors ⊆ ps Q := fun p h =>
  mem_ps.mpr ⟨Nat.prime_of_mem_primeFactors h,(Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors h)).trans hQ⟩

lemma ratio {Q q : ℕ} (hq : 0 < q) (hQ : q ≤ Q) (n : ℕ) :
    (n:ℝ)/q * rho (restP Q q) = rho (ps Q) * (n / (q.totient:ℝ)) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] at h
  have hh : (q.totient:ℝ) = q * rho q.primeFactors := by simpa only [rho,one_div] using h
  have hp : rho (ps Q) = rho (restP Q q) * rho q.primeFactors :=
    (prod_sdiff (admitted hq hQ)).symm
  have hn : (0:ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hf : (0:ℝ) < q := by positivity
  field_simp
  rw [hp,hh]
  ring

lemma kept_class {Q q b k : ℕ} (hq : 0 < q) (hc : b.Coprime q) (he : k % q = b) :
    (∀ p ∈ ps Q, ¬ p ∣ k) ↔ (∀ p ∈ restP Q q, k % p ∉ ({0} : Finset ℕ)) := by
  constructor
  · intro hh p h hz
    exact hh p (mem_sdiff.mp h).1 (Nat.dvd_of_mod_eq_zero (mem_singleton.mp hz))
  · intro hh p hp hd
    have hn : p ∉ q.primeFactors := by
      intro h
      have hdiv := Nat.dvd_of_mem_primeFactors h
      exact (mem_ps.mp hp).1.not_dvd_one
        (hc.gcd_eq_one ▸ Nat.dvd_gcd ((residue_eq he hdiv).mp hd) hdiv)
    exact hh p (mem_sdiff.mpr ⟨hp,hn⟩) (mem_singleton.mpr (Nat.mod_eq_zero_of_dvd hd))

lemma sieve_class {Q X n q b : ℕ} (hx : Q ≤ X) (hQ : q ≤ Q)
    (hq : 0 < q) (hb : b < q) (hn : n ≤ X+1) :
    |(∑ k ∈ (range n).filter (fun k => k % q = b), weight Q k) -
      rho (ps Q) * (if b.Coprime q then (n:ℝ) / q.totient else 0)| ≤
      3 * Q * ((X:ℝ)+1)^(255/256:ℝ) * cost (ps Q) := by
  have h0 := cost_pos (ps Q)
  by_cases hc : b.Coprime q
  · let B : ℕ → Finset ℕ := fun _ => {0}
    have v : Valid Q B (restP Q q) := by
      intro p hp
      have h := mem_ps.mp (mem_sdiff.mp hp).1
      exact ⟨h.1,h.2,by simp [B,h.1.pos],by simp [B]⟩
    have cop : ∀ p ∈ restP Q q, q.Coprime p := by
      intro p h
      have hs := mem_sdiff.mp h
      have hp := (mem_ps.mp hs.1).1
      exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
        hs.2 (Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩))).symm
    have hmq : q ≤ (X+1)*Q := hQ.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h := error_bound (X:=X+1) (Q:=Q) (s:=255/256) (by omega) (by omega) hn
      (by norm_num) (by norm_num) B _ v q b hq hmq hb cop
    have hr : (∑ k ∈ (range n).filter (fun k => k % q = b), weight Q k) =
         raw B (restP Q q) n q b := by
      rw [sum_filter,raw]
      refine sum_congr rfl fun k _ => ?_
      by_cases hkb : k % q = b
      · simp only [weight,B,hkb,ite_true,true_and,kept_class (Q:=Q) hq hc hkb]
      · simp [hkb]
    have hm : model B (restP Q q) n q = rho (ps Q) * ((n:ℝ)/q.totient) := by
      simpa only [model,B,rho,card_singleton,Nat.cast_one] using ratio hq hQ n
    rw [if_pos hc,hr,← hm]
    refine h.trans ?_
    unfold budget cost
    rw [Nat.cast_add,Nat.cast_one]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · gcongr
      exact div_le_self (by positivity) (by exact_mod_cast hq)
    · exact prod_le_prod_of_subset_of_one_le₀ sdiff_subset
        (fun i _ => by positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))
  · rw [if_neg hc, mul_zero, sum_eq_zero, sub_zero, abs_zero]
    · positivity
    intro k hk
    unfold weight
    refine if_neg (fun hw => hc (Nat.coprime_of_dvd fun p hp hpb hpq =>
      hw p (mem_ps.mpr ⟨hp,(Nat.le_of_dvd hq hpq).trans hQ⟩)
      ((residue_eq (mem_filter.mp hk).2 hpq).mpr hpb)))

end OddSieve
end
end

section
open Finset
open scoped Classical

noncomputable section
namespace OddSieve

private def shiftZero (p t : ℕ) : Finset ℕ :=
  (range p).filter (fun r => p ∣ r + t)

private def tripleBad (a b p : ℕ) : Finset ℕ :=
  (shiftZero p 0 ∪ shiftZero p (6*a)) ∪ shiftZero p (6*(a+b))

private lemma shiftZero_card (p t : ℕ) :
    (shiftZero p t).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi0, hid⟩ := mem_filter.mp hi
  obtain ⟨hj0, hjd⟩ := mem_filter.mp hj
  have hi' : i + t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hid
  have hj' : j + t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hjd
  have h : i ≡ j [MOD p] :=
    Nat.ModEq.add_right_cancel' t (hi'.trans hj'.symm)
  exact h.eq_of_lt_of_lt (mem_range.mp hi0) (mem_range.mp hj0)

private lemma shiftZero_mem {p : ℕ} (hp : 0 < p) (k t : ℕ) :
    k % p ∈ shiftZero p t ↔ p ∣ k + t := by
  have e : (k % p + t) % p = (k + t) % p :=
    (Nat.mod_modEq k p).add_right t
  unfold shiftZero
  rw [mem_filter, mem_range, and_iff_right (Nat.mod_lt k hp)]
  simp only [Nat.dvd_iff_mod_eq_zero, e]

private lemma tripleBad_card (a b p : ℕ) :
    (tripleBad a b p).card ≤ 3 := by
  unfold tripleBad
  calc
    _ ≤ (shiftZero p 0 ∪ shiftZero p (6*a)).card +
          (shiftZero p (6*(a+b))).card :=
      Finset.card_union_le _ _
    _ ≤ ((shiftZero p 0).card + (shiftZero p (6*a)).card) +
          (shiftZero p (6*(a+b))).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + 1 + 1 :=
      Nat.add_le_add
        (Nat.add_le_add (shiftZero_card _ _) (shiftZero_card _ _))
        (shiftZero_card _ _)
    _ = 3 := by norm_num

private lemma tripleBad_small (a b p : ℕ) (h6 : p ∣ 6) :
    (tripleBad a b p).card ≤ 1 := by
  have ha : p ∣ 6*a := dvd_mul_of_dvd_left h6 a
  have hb : p ∣ 6*(a+b) := dvd_mul_of_dvd_left h6 (a+b)
  have e : tripleBad a b p = shiftZero p 0 := by
    ext i
    simp only [tripleBad, shiftZero, mem_union, mem_filter, Nat.add_zero,
      Nat.dvd_add_left ha, Nat.dvd_add_left hb]
    tauto
  rw [e]
  exact shiftZero_card _ _

private lemma triple_valid (Q a b : ℕ) :
    InterpSieve.Valid Q (tripleBad a b) (ps Q) := by
  intro p hp
  obtain ⟨hpr, hpQ⟩ := mem_ps.mp hp
  refine ⟨hpr, hpQ, ?_, tripleBad_card a b p⟩
  unfold tripleBad shiftZero
  exact Finset.union_subset
    (Finset.union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)

private lemma tripleBad_mem {p : ℕ} (hp : 0 < p) (k a b : ℕ) :
    k % p ∈ tripleBad a b p ↔
      (p ∣ k ∨ p ∣ k + 6*a) ∨ p ∣ k + 6*(a+b) := by
  simp only [tripleBad, mem_union, shiftZero_mem hp, Nat.add_zero]

private lemma triple_pass (Q k a b : ℕ) :
    (∀ p ∈ ps Q, k % p ∉ tripleBad a b p) ↔
      (∀ p ∈ ps Q, ¬ p ∣ k) ∧
      (∀ p ∈ ps Q, ¬ p ∣ k + 6*a) ∧
      (∀ p ∈ ps Q, ¬ p ∣ k + 6*(a+b)) := by
  have hm (p : ℕ) (hp : p ∈ ps Q) :=
    tripleBad_mem (mem_ps.mp hp).1.pos k a b
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp ((hm p hp).mpr (Or.inl (Or.inl hd))),
      fun p hp hd => h p hp ((hm p hp).mpr (Or.inl (Or.inr hd))),
      fun p hp hd => h p hp ((hm p hp).mpr (Or.inr hd))⟩
  · rintro ⟨h₀, h₁, h₂⟩ p hp h
    rcases (hm p hp).mp h with (hd | hd) | hd
    · exact h₀ p hp hd
    · exact h₁ p hp hd
    · exact h₂ p hp hd

lemma triple_raw (Q N a b : ℕ) :
    InterpSieve.raw (tripleBad a b) (ps Q) N 1 0 =
      ∑ k ∈ range N,
        weight Q k * weight Q (k+6*a) * weight Q (k+6*(a+b)) := by
  unfold InterpSieve.raw
  apply sum_congr rfl
  intro k hk
  simp only [Nat.mod_one, true_and,
    triple_pass Q k a b, weight]
  split_ifs <;> first | norm_num1; done | exfalso; tauto

/-- The polynomial remainder is nonnegative on 0 ≤ u ≤ 1/5. -/
private lemma fifth_bound {u : ℝ} (h0 : 0 ≤ u) (h5 : 5*u ≤ 1) :
    (1-u)^5 ≤ 1-3*u := by
  have h₂ : 0 ≤ 10 - 5*u + u^2 := by
    linarith [sq_nonneg u]
  have h₃ : 0 ≤ 1 - 5*u := by linarith
  apply sub_nonneg.mp
  calc
    (0 : ℝ) ≤ u^3 * (10 - 5*u + u^2) + 2*u * (1 - 5*u) := by positivity
    _ = 1 - 3*u - (1-u)^5 := by ring

private lemma triple_factor (a b p : ℕ) (hp : p.Prime) :
    (1 - 1/(p : ℝ))^5 ≤
      1 - ((tripleBad a b p).card : ℝ) / p := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have h0 : 0 ≤ 1 - 1/(p : ℝ) :=
    sub_nonneg.mpr ((div_le_one hp0).mpr hp1)
  have h1 : 1 - 1/(p : ℝ) ≤ 1 :=
    sub_le_self _ (by positivity)
  by_cases h5 : 5 ≤ p
  · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
    have hu : 5 * (1/(p : ℝ)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hp0).mpr hp5
    have hc : ((tripleBad a b p).card : ℝ) ≤ 3 := by
      exact_mod_cast tripleBad_card a b p
    calc
      _ ≤ 1 - 3 * (1/(p : ℝ)) := fifth_bound (by positivity) hu
      _ = 1 - 3/(p : ℝ) := by rw [mul_one_div]
      _ ≤ _ := sub_le_sub_left
        (div_le_div_of_nonneg_right hc hp0.le) 1
  · have hp2 := hp.two_le
    have h4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    have h23 : p = 2 ∨ p = 3 := by omega
    have h6 : p ∣ 6 := by
      rcases h23 with rfl | rfl <;> decide
    have hc : ((tripleBad a b p).card : ℝ) ≤ 1 := by
      exact_mod_cast tripleBad_small a b p h6
    exact (pow_le_of_le_one h0 h1 (by decide : (5 : ℕ) ≠ 0)).trans
      (sub_le_sub_left (div_le_div_of_nonneg_right hc hp0.le) 1)

lemma triple_model_lower (Q N a b : ℕ) :
    (N : ℝ) * rho (ps Q)^5 ≤
      InterpSieve.model (tripleBad a b) (ps Q) N 1 := by
  unfold rho InterpSieve.model
  rw [Nat.cast_one, div_one, ← Finset.prod_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro p hp
    have hpr := (mem_ps.mp hp).1
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
    exact pow_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp1)) 5
  · intro p hp
    exact triple_factor a b p (mem_ps.mp hp).1

theorem triple_sieve {N Q X : ℕ} (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    (hNX : N ≤ X) (a b : ℕ) :
    (N : ℝ) * rho (ps Q)^5 ≤
      (∑ k ∈ range N,
        weight Q k * weight Q (k+6*a) * weight Q (k+6*(a+b))) +
      3 * (Q : ℝ) * (X : ℝ)^(255/256 : ℝ) * cost (ps Q) := by
  have hx : 0 < X := hQ.trans hQX
  have hmul : 1 ≤ X * Q := Nat.mul_pos hx hQ
  have he := InterpSieve.error_bound
    (X := X) (Q := Q) (n := N) (s := (255/256 : ℝ))
    hQ hQX hNX (by norm_num) (by norm_num)
    (tripleBad a b) (ps Q) (triple_valid Q a b)
    1 0 (by decide) hmul (by decide) (by simp)
  have hlo := (abs_le.mp he).1
  have hb :
      InterpSieve.budget X Q (255/256 : ℝ) (ps Q) 1 =
        3 * (Q : ℝ) * (X : ℝ)^(255/256 : ℝ) * cost (ps Q) := by
    simp only [InterpSieve.budget, cost, Nat.cast_one, div_one]
  rw [triple_raw, hb] at hlo
  exact (triple_model_lower Q N a b).trans (by linarith only [hlo])

theorem triple_sieve_24 {N Q : ℕ} (hQ : 1 ≤ Q) (hQX : Q ≤ 24*N)
    (a b : ℕ) :
    (N : ℝ) * rho (ps Q)^5 ≤
      (∑ k ∈ range N,
        weight Q k * weight Q (k+6*a) * weight Q (k+6*(a+b))) +
      3 * (Q : ℝ) * ((24*N : ℕ) : ℝ)^(255/256 : ℝ) * cost (ps Q) :=
  triple_sieve hQ hQX (by omega) a b


end OddSieve
end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace OddSieve


-- Adapt the finite phase and Abel transport in EstermannAlmostAllPolylog
-- to the difference of the prime and sieve measures.
private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring


private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem phase_step (k : ℕ) (β : ℝ) :
    ‖phase (((k + 1 : ℕ) : ℝ) * β) - phase ((k : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  have shift : ((k + 1 : ℕ) : ℝ) * β = k * β + β := by push_cast; ring
  rw [shift, phase_add, ← mul_sub_one, norm_mul, norm_phase, one_mul]
  unfold phase
  rw [mul_comm _ Complex.I]
  calc
    _ ≤ ‖2 * Real.pi * β‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
private theorem phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem phase_modulo {q : ℕ} (hq : 0 < q) (k a : ℕ) :
    phase ((k : ℝ) * ((a : ℝ) / q)) = phase (((k % q : ℕ) : ℝ) * ((a : ℝ) / q)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk : (k : ℝ) = ((k % q : ℕ) : ℝ) + q * ((k / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k q).symm
  have harg : (k : ℝ) * ((a : ℝ) / q) =
      ((k % q : ℕ) : ℝ) * ((a : ℝ) / q) + (((k / q * a : ℕ) : ℝ)) := by
    push_cast
    nth_rw 1 [hk]
    field_simp
  rw [harg, phase_add, phase_nat, mul_one]


def circle (w : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ range (n + 1), (w k : ℂ) * phase ((k : ℝ) * t)

def err (Q k : ℕ) := rho (ps Q) * primeWeight k - weight Q k

lemma transport (w : ℕ → ℝ) (n q a : ℕ) (hq : 0 < q)
    (β D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ b < q, ∀ m ≤ n+1, |∑ k ∈ (range m).filter (fun k => k % q = b), w k| ≤ D) :
    ‖circle w n ((a:ℝ)/q+β)‖ ≤ (q:ℝ)*D*(1+2*Real.pi*n*|β|) := by
  let r := (a:ℝ)/q
  let e := fun k : ℕ => phase ((k : ℝ) * r)
  let g := fun k : ℕ => (w k : ℂ)*e k
  let v := fun k : ℕ => phase ((k : ℝ) * β)
  have pref {m : ℕ} (hm : m ≤ n+1) : ‖∑ k ∈ range m, g k‖ ≤ (q:ℝ)*D := by
    have hf : (∑ k ∈ range m, g k) =
        ∑ b ∈ range q, ((∑ k ∈ (range m).filter (fun k => k % q = b), w k : ℝ):ℂ)*e b := by
      symm
      calc
        _ = ∑ b ∈ range q, ∑ k ∈ (range m).filter (fun k => k % q = b), g k := by
          refine sum_congr rfl fun b _ => ?_
          rw [Complex.ofReal_sum,sum_mul]
          refine sum_congr rfl fun k hk => ?_
          have he : e k = e b := by
            dsimp [e,r]
            rw [phase_modulo hq k a,(mem_filter.mp hk).2]
          simp only [g,he]
        _ = _ := sum_fiberwise_of_maps_to (fun k _ => mem_range.mpr (Nat.mod_lt k hq)) _
    rw [hf]
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (show (∑ b ∈ range q, ‖((∑ k ∈ (range m).filter (fun k => k % q = b), w k : ℝ):ℂ)*e b‖) ≤
        ∑ _b ∈ range q, D from sum_le_sum fun b hb => by
          rw [norm_mul,show ‖e b‖ = 1 from norm_phase _,mul_one,Complex.norm_real,Real.norm_eq_abs]
          exact hd b (mem_range.mp hb) m hm)
  have expand : circle w n ((a:ℝ)/q+β) = ∑ k ∈ range (n + 1), v k * g k := by
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add,phase_add]
    dsimp [g,e,v,r]
    ring
  have habel := Finset.sum_range_by_parts (M := ℂ) v g (n + 1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at habel
  have hfirst : ‖v n * ∑ k ∈ range (n + 1), g k‖ ≤ ((q:ℝ)*D) := by
    rw [norm_mul, show ‖v n‖ = 1 from norm_phase _, one_mul]
    exact pref le_rfl
  have htail : ‖∑ i ∈ range n, (v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖ ≤
      (n : ℝ) * (2 * Real.pi * |β| * ((q:ℝ)*D)) := by
    calc
      _ ≤ ∑ i ∈ range n, ‖(v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ range n, 2 * Real.pi * |β| * ((q:ℝ)*D) := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul (phase_step i β) (pref (by have := mem_range.mp hi; omega))
          (norm_nonneg _) (by positivity)
      _ = _ := by simp
  rw [expand, habel]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ((q:ℝ)*D) + n * (2 * Real.pi * |β| * ((q:ℝ)*D)) := add_le_add hfirst htail
    _ = _ := by ring

lemma major_finite {X Q q : ℕ} (a : ℕ) (hx : Q ≤ X) (hQ : q ≤ Q)
    (hq : 0 < q) (β D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ b < q, ∀ m ≤ X+1, |classError m q b| ≤ D)
    (hs : 3 * Q * ((X:ℝ)+1)^(255/256:ℝ) * cost (ps Q) ≤ D) :
    ‖circle (err Q) X ((a:ℝ)/q+β)‖ ≤ (q:ℝ)*(D+D)*(1+2*Real.pi*X*|β|) := by
  refine transport _ X q a hq β (D+D) (by positivity) ?_
  intro b hb m hm
  let u := if b.Coprime q then (m:ℝ)/(q.totient:ℝ) else 0
  have e : (∑ k ∈ (range m).filter (fun k => k % q = b), err Q k) =
      rho (ps Q) * classError m q b - ((∑ k ∈ (range m).filter (fun k => k % q = b),weight Q k) - rho (ps Q) * u) := by
    simp only [err,classError,classMass,u,sum_sub_distrib,← mul_sum]
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ ((sieve_class hx hQ hq hb hm).trans hs))
  rw [abs_mul,abs_of_pos (rho_bound Q).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (rho_bound Q).2).trans (hp b hb m hm)

end OddSieve
end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace OddSieve


def root (x : ℝ) := x^(1/2048:ℝ)

structure Room (X Q : ℕ) : Prop where
  big : 10^16 ≤ Real.log X
  eight : 8 ≤ X
  lo : Real.log X ^ 64 ≤ (Q:ℝ)
  hi : (Q:ℝ) ≤ Real.log X ^ 128
  lim : Real.log X ^ 300 ≤ root X
  sieve : cost (ps Q) ≤ root X

lemma room_at : ∀ᶠ X : ℕ in atTop, Room X (cutoff 64 X) := by
  have hlim := ((isLittleO_log_rpow_rpow_atTop (300:ℝ) (by norm_num : (0:ℝ)<1/2048)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound one_pos
  filter_upwards [hlim,eventually_ge_atTop (8:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (10^16)] with X h hn hb
  change 10^16 ≤ Real.log X at hb
  have hl : 4 ≤ Real.log X := by linarith
  have hp : 1 ≤ cutoff 64 X := Nat.one_le_pow _ _ (Nat.le_log_of_pow_le (by decide) (by simp))
  have hi := cutoff_le_log 64 (show 2 ≤ X by omega)
  refine ⟨hb,hn,?_,?_,?_,cost_le hp (by omega) hb hi⟩
  · simp only [cutoff,Nat.cast_pow]
    exact pow_le_pow_left₀ (by linarith) (log_le_dyadic hn) _
  · apply hi.trans
    rw [show 128 = 2 * 64 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hl, sq_nonneg (Real.log X - 4)]) _
  · change ‖(Real.log X)^((300:ℕ):ℝ)‖ ≤ 1 * ‖(X:ℝ)^(1/2048:ℝ)‖ at h
    unfold root
    simpa only [Real.rpow_natCast,one_mul,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ Real.log X ^ 300 by positivity),abs_of_nonneg
      (show 0 ≤ (X:ℝ)^(1/2048:ℝ) by positivity)] using h

namespace Room
variable {X Q : ℕ} (h : Room X Q)
include h

lemma large : 100000 ≤ Real.log X := by linarith only [h.big]
lemma hl : 1 ≤ Real.log X := by linarith only [h.big]
lemma pl : 0 < Real.log X := by linarith only [h.big]
lemma px : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by have := h.eight;omega)
lemma pq : 2 ≤ Q := by
  have he := le_trans (le_self_pow₀ h.hl (by decide : (64:ℕ) ≠ 0)) h.lo
  exact_mod_cast (show (2:ℝ) ≤ Q by linarith only [he,h.large])

lemma qr : (Q:ℝ) ≤ root X :=
  h.hi.trans ((pow_le_pow_right₀ h.hl (by decide : (128:ℕ) ≤ 300)).trans h.lim)
lemma qx2 : 4 * Q^2 ≤ X := by
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast h.pq
  have hr := h.qr
  have hx : (0:ℝ)<X := by linarith only [h.px]
  have hr4 : root X ^ 4 ≤ X := by
    rw [root,← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_self_of_one_le h.px (by norm_num)
  have ht : (4:ℝ)*Q^2 ≤ (Q:ℝ)^4 := by
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ (Q:ℝ)^2-4 by nlinarith only [hq,sq_nonneg ((Q:ℝ)-2)]) (sq_nonneg (Q:ℝ))]
  exact_mod_cast (ht.trans ((pow_le_pow_left₀ (by positivity) hr 4).trans hr4))

lemma qx : Q ≤ X := by nlinarith only [h.qx2,h.pq]

lemma cut : root X ^ 2 ≤ ((X/Q : ℕ):ℝ)^(1 - 255/256:ℝ) := by
  have pq' : 0 < Q := by have := h.pq;omega
  have pa : 0 < X/Q := Nat.div_pos h.qx pq'
  have hq : 2*Q ≤ X/Q := (Nat.le_div_iff_mul_le pq').mpr (by nlinarith [h.qx2])
  have haa : X ≤ (X/Q)^4 := calc
    _ ≤ Q * (X/Q+1) := (Nat.lt_mul_div_succ X pq').le
    _ ≤ (X/Q)^2 := by nlinarith [Nat.mul_le_mul hq (show X/Q+1 ≤ 2*(X/Q) by omega)]
    _ ≤ _ := Nat.pow_le_pow_right pa (by decide)
  rw [root,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have hb := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) X)
    (show (X:ℝ) ≤ ((X/Q:ℕ):ℝ)^4 by exact_mod_cast haa)
    (show (0:ℝ) ≤ 1/2048 * ((2:ℕ):ℝ) by norm_num)
  refine hb.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma error : 3 * Q * ((X:ℝ)+1)^(255/256:ℝ) * cost (ps Q) ≤
    (X:ℝ)/(Real.log X)^300 := by
  have hl0 := h.pl
  have hx : (0:ℝ)<X := by linarith only [h.px]
  have hr : 2 ≤ root X := le_trans (by exact_mod_cast h.pq : (2:ℝ) ≤ Q) h.qr
  have hp : 0 < root X := by linarith
  have hs : ((X:ℝ)+1)^(255/256:ℝ) ≤ 2*(X:ℝ)^(255/256:ℝ) := by
    calc
      _ ≤ (2*(X:ℝ))^(255/256:ℝ) := Real.rpow_le_rpow (by positivity)
        (by linarith only [h.px]) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hx.le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
          (by positivity)
  have hs2 : 6 * root X ^ 3 ≤ root X ^ 8 := by
    have h5 := pow_le_pow_left₀ (by norm_num) hr 5
    rw [show 8 = 5+3 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num at h5; linarith) (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ 3 * root X * (2*(X:ℝ)^(255/256:ℝ)) * root X * root X := by
      have := cost_pos (ps Q)
      gcongr
      · exact h.qr
      · exact h.sieve
      · exact h.lim
    _ = (6*root X^3) * (X:ℝ)^(255/256:ℝ) := by ring
    _ ≤ root X^8 * (X:ℝ)^(255/256:ℝ) := by gcongr
    _ = X := by
      rw [root,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
      norm_num

end Room
end OddSieve
end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace OddSieve


open OAI.Problem337

def arc (Q X : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t - a/(q:ℝ)| ≤ (Q:ℝ)/(q*X)}

lemma power_div {x L c : ℝ} (hx : 0 ≤ x) (hl : 1 ≤ L) {m n k : ℕ}
    (h : c ≤ L ^ k) (hk : n + k ≤ m) : c*(x / L^m) ≤ x / L^n := by
  have hh : 0 < L := by linarith
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : L^n * c ≤ L^m := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L^n)).trans
    ((pow_add L n k).symm.trans_le (pow_le_pow_right₀ hl hk))
  exact (show c*x*L^n = x*(L^n*c) by ring).trans_le (mul_le_mul_of_nonneg_left hs hx)

lemma major_limit {X Q : ℕ} (h : Room X Q)
    (hp : ∀ q b m : ℕ, 0 < q → q ≤ Q → b < q → m ≤ X+1 →
      |classError m q b| ≤ (X:ℝ)/(Real.log X)^300) (t : ℝ) (ht : t ∈ arc Q X) :
    ‖circle (err Q) X t‖ ≤ (X:ℝ)/(Real.log X)^20 := by
  obtain ⟨q,a,hq,hqQ,-,-,hs⟩ := ht
  let β := t - (a:ℝ)/q
  let D := (X:ℝ)/(Real.log X)^300
  have hq' : (0:ℝ) < q := by positivity
  have hx : (0:ℝ) < X := by linarith only [h.px]
  have hL := h.pl
  have hd : 0 ≤ D := by unfold D; positivity
  have hh := major_finite a h.qx hqQ hq β D hd (fun b hb m hm => hp q b m hq hqQ hb hm) h.error
  rw [show (a:ℝ)/q+β=t by unfold β; ring] at hh
  have hb : |β| * ((q:ℝ)*X) ≤ Q := (le_div_iff₀ (by positivity)).mp hs
  have hqhi : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
  have hs' : (q:ℝ)*(1+2*Real.pi*X*|β|) ≤ 9*(Q:ℝ) := by
    have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
        (show 0 ≤ |β| * ((q:ℝ)*X) by positivity)
    linarith only [hpi,hb,hqhi]
  refine hh.trans ?_
  have hb' : 18*(Q:ℝ) ≤ Real.log X ^ 129 := by
    rw [pow_succ]
    have h18 : 18 ≤ Real.log X := by linarith only [h.large]
    rw [mul_comm 18]
    exact mul_le_mul h.hi h18 (by norm_num) (by positivity)
  refine le_trans (b:=18*Q*D) ?_ (power_div (by positivity) h.hl hb' (by decide))
  linarith only [mul_le_mul_of_nonneg_right hs' hd]

lemma model_circle {Q X : ℕ} (h : Room X Q) (t : ℝ) :
    circle (weight Q) X t =
      ∑ k ∈ Ioc 0 X, if ∀ p ∈ ps Q, ¬ p ∣ k then RealPhase.phase (t*k) else 0 := by
  have hw : weight Q 0 = 0 := by
    simp only [weight]
    exact if_neg (fun v => v 2 (mem_ps.mpr ⟨Nat.prime_two,h.pq⟩) (dvd_zero _))
  rw [circle,Nat.range_succ_eq_Icc_zero,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le X),hw,
      Complex.ofReal_zero,zero_mul,zero_add]
  refine sum_congr rfl fun k hk => ?_
  unfold weight
  split
  · rw [Complex.ofReal_one,one_mul,phase,RealPhase.phase,mul_comm t (k:ℝ)]
    congr 1
    ring
  · simp

lemma type_bound {X Q q : ℕ} (h : Room X Q) (hq : Q < q) (hhi : q ≤ X/Q) :
    RealTypeI.hyperbolicCost X (X/Q) q ≤ (X:ℝ)/(Real.log X)^24 := by
  have hL := h.pl
  have hp : 0 < Q := by have := h.pq; omega
  have hp' : (0:ℝ) < Q := by positivity
  have hqx : q ≤ X := hhi.trans (Nat.div_le_self _ _)
  have hX : 1 ≤ X := by linarith only [h.eight]
  have hx : (0:ℝ) < X := by positivity
  have hb := VaughanHyperbolic.hyperbolicCost_min_le X (X/Q) q hX (by omega) hqx
  rw [min_eq_left (Nat.div_le_self _ _)] at hb
  have ha : ((X/Q:ℕ):ℝ) ≤ (X:ℝ)/Q := Nat.cast_div_le
  have hq' : (q:ℝ) ≤ (X:ℝ)/Q := le_trans (by exact_mod_cast hhi) ha
  have hxq : (X:ℝ)/q ≤ (X:ℝ)/Q :=
    div_le_div_of_nonneg_left hx.le hp' (by exact_mod_cast hq.le)
  have hlg : 1 + Real.log (2*(X:ℝ)) ≤ 2*Real.log X := by
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith only [h.large,Real.log_two_lt_d9]
  have hlg0 : 0 ≤ 1 + Real.log (2*(X:ℝ)) := by
    have := Real.log_nonneg (show 1 ≤ 2*(X:ℝ) by linarith only [h.px])
    linarith
  calc
    _ ≤ _ := hb
    _ ≤ 8*(3*((X:ℝ)/Q))*(2*Real.log X) :=
      mul_le_mul (by linarith only [hxq,ha,hq']) hlg hlg0 (by positivity)
    _ = (48*Real.log X)*((X:ℝ)/Q) := by ring
    _ ≤ (48*Real.log X)*((X:ℝ)/Real.log X^64) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx.le (by positivity) h.lo) (by positivity)
    _ ≤ _ := power_div hx.le h.hl (k:=2) (by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [h.large]) hL.le) (by decide)

lemma model_minor {X Q : ℕ} (h : Room X Q) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hn : t ∉ arc Q X) :
    ‖circle (weight Q) X t‖ ≤ 2*((X:ℝ)/(Real.log X)^24) := by
  have hp : 0 < Q := by have := h.pq; omega
  have hx : 0 < X := hp.trans_le h.qx
  obtain ⟨q,a,hlo,hhi,-,hcop,ha⟩ := minor_approximant Q X t hp h.qx ht hn
  have hq : 0 < q := by omega
  have hqr : (0:ℝ) < q := by positivity
  have hf : |t - ((a:ℤ):ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    push_cast
    apply ha.trans
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le hhi) hqr.le
  rw [model_circle h]
  have hs := OddPrimeSieve.sieve_phase_minor (ps Q) (fun p hp => (mem_ps.mp hp).1)
    t a q hq hcop.isCoprime hf X (X/Q) hx (Nat.div_pos h.qx hp) (255/256) (by norm_num) (by norm_num)
  rw [two_mul]
  apply hs.trans
  refine add_le_add (type_bound h hlo hhi) ?_
  have hr : 0 < root X := by unfold root; positivity
  have hr24 := (pow_le_pow_right₀ h.hl (by decide : (24:ℕ) ≤ 300)).trans h.lim
  calc
    _ ≤ (X:ℝ)/(root X)^2 * root X := mul_le_mul
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h.cut)
      h.sieve (cost_pos _).le (by positivity)
    _ = (X:ℝ)/root X := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos h.pl _) hr24

end OddSieve
end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace OddSieve



theorem all_circle : ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
    ‖circle (err (cutoff 64 X)) X t‖ ≤ (X:ℝ)/(Real.log X)^20 := by
  obtain ⟨X₀,hX₀⟩ := GoldbachEstermann.uniformMinorSum 24 (by norm_num)
  filter_upwards [eventually_ge_atTop X₀, room_at, tiny_classes 300] with X hX h hp
  intro t ht
  let Q := cutoff 64 X
  by_cases ha : t ∈ arc Q X
  · exact major_limit h hp t ha
  have hh : 2*⌈(24:ℝ)⌉₊+16 = 64 := by norm_num
  rw [hh] at hX₀
  have hw : ‖primeSum X t‖ ≤ (X:ℝ) * Real.log X ^ (-(24:ℝ)) :=
    (hX₀ X hX t ht ha).2
  have hl := h.pl
  rw [Real.rpow_neg hl.le,show Real.log X ^ (24:ℝ) = Real.log X ^ (24:ℕ) by norm_cast,← div_eq_mul_inv] at hw
  have he : circle (err Q) X t =
      ((rho (ps Q):ℝ):ℂ) * primeSum X t - circle (weight Q) X t := by
    rw [circle,primeSum,circle,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [err,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_bound Q).1]
  have hm := model_minor h t ht ha
  apply le_trans (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (rho_bound Q).2).trans hw) hm)
  rw [show (X:ℝ)/Real.log X^24 + 2*((X:ℝ)/Real.log X^24) = 3*((X:ℝ)/Real.log X^24) by ring]
  apply power_div (by positivity) h.hl (k:=1) _ (by decide)
  rw [pow_one]
  linarith only [h.large]

lemma three_mass {N Q : ℕ} (h : Room (24*N) Q) (a b : ℕ) :
    (N:ℝ) / (Real.log (↑(24*N:ℕ) : ℝ))^12 ≤
      ∑ k ∈ range N, weight Q k * weight Q (k+6*a) * weight Q (k+6*(a+b)) := by
  let L := Real.log (↑(24*N:ℕ) : ℝ)
  have hl : 100000 ≤ L := h.large
  have h0 : 0 < L := by linarith
  have h1 : 1 ≤ L := h.hl
  have ht := triple_sieve_24 (by have := h.pq; omega : 1 ≤ Q) h.qx a b
  have hn : 0 ≤ (N:ℝ) := by positivity
  have hc := cost_pos (ps Q)
  have he : 3*(Q:ℝ)*((24*N:ℕ):ℝ)^(255/256:ℝ)*cost (ps Q) ≤ (N:ℝ)/L^12 := by
    calc
      _ ≤ _ := le_trans (by
        apply mul_le_mul_of_nonneg_right _ hc.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_one) (by norm_num)) h.error
      _ = 24*((N:ℝ)/L^300) := by change ((24*N:ℕ):ℝ)/L^300 = _; rw [Nat.cast_mul,Nat.cast_ofNat];ring
      _ ≤ _ := power_div hn h1 (k:=1) (by rw [pow_one]; linarith) (by decide)
  have hd : 1 ≤ rho (ps Q) * (2+L)^2 := rho_large (by have := h.eight; omega) h.sieve
  have hr := (rho_bound Q).1
  have ht' : 1 ≤ rho (ps Q)^5 * (2+L)^10 := by
    have ha := one_le_pow₀ hd (n:=5)
    rw [mul_pow,← pow_mul] at ha
    exact ha
  have h2 : 2*(2+L)^10 ≤ L^12 := by
    calc
      _ ≤ 2*(2*L)^10 := by gcongr;linarith
      _ = 2048*L^10 := by ring
      _ ≤ L^2*L^10 := by gcongr; nlinarith only [hl,sq_nonneg (L-100000)]
      _ = _ := by ring
  have h3 : 2*((N:ℝ)/L^12) ≤ (N:ℝ)*rho (ps Q)^5 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hj : 2 ≤ rho (ps Q)^5 * L^12 := by
      linarith only [ht',mul_le_mul_of_nonneg_left h2 (pow_nonneg hr.le 5)]
    linarith only [mul_le_mul_of_nonneg_left hj hn]
  change (N:ℝ)/L^12 ≤ _
  linarith only [ht,he,h3]

end OddSieve
end
end

section
open Finset Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
namespace OddSieve


open OddRepair OddPrimeTransfer

lemma pay {A n L M : ℝ} (hn : 0 < n) (hM : 0 < M)
    (hm : M ≤ 65*n) (hl : 100000 ≤ L)
    (h : A*(n/L^12/M)^2 ≤ 9*(24*n/L^20/M)^2*(L^2)^2*M^2) :
    A ≤ n^2/L^4 := by
  have hl0 : 0 < L := by linarith
  have hb : 9*24^2*M^2 ≤ n^2*L^8 := by
    calc
      _ ≤ 9*24^2*(65*n)^2 := by gcongr
      _ = n^2 * 21902400 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact le_trans (by norm_num : (21902400:ℝ) ≤ 100000^8)
          (pow_le_pow_left₀ (by norm_num) hl 8)
  apply le_of_mul_le_mul_right _ (show 0 < (n/L^12/M)^2 by positivity)
  refine h.trans ?_
  calc
    _ = (9*24^2*M^2)*(n^2/(L^36*M^2)) := by field_simp
    _ ≤ (n^2*L^8)*(n^2/(L^36*M^2)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

theorem few_missing : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (noTripleRow N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4 := by
  have ht : Tendsto (fun N : ℕ => 24*N) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by dsimp;omega) tendsto_id
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually room_at,ht.eventually all_circle]
    with N hN h he
  let X := 24*N
  let Q := cutoff 64 X
  let L := Real.log X
  let f := fun k => rho (ps Q) * primeWeight k
  have hL : 1 ≤ L := h.hl
  have hl0 : 0 < L := h.pl
  have hn : (0:ℝ)<N := by positivity
  have f0 (k : ℕ) (hk : f k ≠ 0) : Nat.Prime k := by
    by_contra hnk
    exact hk (by simp [f,primeWeight,hnk])
  have g0 (k : ℕ) : 0 ≤ weight Q k := by unfold weight; split <;> norm_num
  have f2 (k : ℕ) (hk : k ≤ 24*N) : (f k)^2 ≤ L^2 := by
    by_cases hp : k.Prime
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hp.one_le
      have hk0 : (0:ℝ) < k := by linarith
      have hlog := Real.log_nonneg hk1
      simp only [f,primeWeight,hp,ite_true]
      apply pow_le_pow_left₀ (mul_nonneg (rho_bound Q).1.le hlog)
      exact (mul_le_of_le_one_left hlog (rho_bound Q).2).trans
        (Real.log_le_log hk0 (by exact_mod_cast hk))
    · simpa [f,primeWeight,hp] using sq_nonneg L
  have g2 (k : ℕ) (_ : k ≤ 24*N) : (weight Q k)^2 ≤ L^2 := by
    exact pow_le_pow_left₀ (g0 k) (le_trans (by unfold weight; split <;> norm_num) hL) _
  have hh := noTripleRow_bound N f (weight Q) ((X:ℝ)/L^20) ((N:ℝ)/L^12) L
    he f0 g0 f2 g2 (three_mass h) (by positivity)
  have hnlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hxlog : Real.log N ≤ L := Real.log_le_log hn
    (by exact_mod_cast (show N ≤ X by unfold X;omega))
  refine le_trans (b:=(N:ℝ)^2/L^4) ?_
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hnlog.le hxlog _))
  apply pay hn (M:=((64*N+1:ℕ):ℝ)) (by positivity) _ h.large
  · have e : (X:ℝ) = 24*(N:ℝ) := by simp [X]
    rw [e] at hh
    exact hh
  · exact_mod_cast (show 64*N+1 ≤ 65*N by omega)

end OddSieve
end
end

theorem Conjectures.Goldbach.OddPrimeInterpolation : (by
    classical
    exact ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
      (∀ a b c d : ℕ, Prime a → Prime b → Prime c → Prime d →
        Odd a → Odd b → Odd c → Odd d → a + b = c + d → g a + g b = g c + g d) →
      ∀ p : ℕ, Prime p → Odd p → g p = g 3 + (((p : ℤ) - 3) / 2) • (g 5 - g 3)) := by
  exact OddRepair.interpolation_of_missing OddSieve.few_missing
