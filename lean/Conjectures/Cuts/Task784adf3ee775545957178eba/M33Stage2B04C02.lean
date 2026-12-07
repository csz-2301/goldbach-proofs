import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M30Stage2B03C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M31Stage2B03C02

noncomputable section

namespace T784G4.Stage2
section Band2SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_c2h1_48_1_word :
    c2h1_48_1 = word (2 ^ 48) L2h (fun i => (poly2 T784G4.Stage1.splitMap).coeff (L2h + i)) :=
  (b2_c2h1_48_1_def.trans (b2_c2h1_word 1)).trans
    (b2_word_coeff_one (2 ^ 48) L2h (poly2 T784G4.Stage1.splitMap))

theorem b2_c2h1_48_2_word :
    c2h1_48_2 = word (2 ^ 48) L2h (fun i => (poly2 T784G4.Stage1.splitMap).coeff (2 * L2h + i)) :=
  b2_c2h1_48_2_def.trans (b2_c2h1_word 2)

theorem b2_c2h1_48_3_word :
    c2h1_48_3 = word (2 ^ 48) L2h (fun i => (poly2 T784G4.Stage1.splitMap).coeff (3 * L2h + i)) :=
  b2_c2h1_48_3_def.trans (b2_c2h1_word 3)

end Band2SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2ASec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem h1_36_0_word : h1_36_0 = word (2 ^ 36) L1h (fun i => (poly1 T784G4.Stage1.splitMap).coeff i) := by
  have h := h1_36_chunk_word 0 0 (by norm_num) (by norm_num)
  have hif : (if (0 : ℕ) = 0 then T784G4.Stage1.baseData.h1_0
      else if (0 : ℕ) = 1 then T784G4.Stage1.baseData.h1_1
      else T784G4.Stage1.baseData.h1_2) = T784G4.Stage1.baseData.h1_0 := ite_eq_left rfl
  rw [show h1_36_0 = expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_0 0) from rfl, ← hif, h]
  apply word_congr; intro i _; rw [b1_poly1_coeff_eq, show (2 * 0 + 0) * L1h + i = i by ring]

theorem h1_36_1_word : h1_36_1 = word (2 ^ 36) L1h (fun i => (poly1 T784G4.Stage1.splitMap).coeff (L1h + i)) := by
  have h := h1_36_chunk_word 0 1 (by norm_num) (by norm_num)
  have hif : (if (0 : ℕ) = 0 then T784G4.Stage1.baseData.h1_0
      else if (0 : ℕ) = 1 then T784G4.Stage1.baseData.h1_1
      else T784G4.Stage1.baseData.h1_2) = T784G4.Stage1.baseData.h1_0 := ite_eq_left rfl
  rw [show h1_36_1 = expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_0 1) from rfl, ← hif, h]
  apply word_congr; intro i _; rw [b1_poly1_coeff_eq, show (2 * 0 + 1) * L1h + i = L1h + i by ring]

theorem h1_36_2_word : h1_36_2 = word (2 ^ 36) L1h (fun i => (poly1 T784G4.Stage1.splitMap).coeff (2 * L1h + i)) := by
  have h := h1_36_chunk_word 1 0 (by norm_num) (by norm_num)
  have hif : (if (1 : ℕ) = 0 then T784G4.Stage1.baseData.h1_0
      else if (1 : ℕ) = 1 then T784G4.Stage1.baseData.h1_1
      else T784G4.Stage1.baseData.h1_2) = T784G4.Stage1.baseData.h1_1 := by
    rw [ite_eq_right (by norm_num), ite_eq_left rfl]
  rw [show h1_36_2 = expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_1 0) from rfl, ← hif, h]
  apply word_congr; intro i _; rw [b1_poly1_coeff_eq, show (2 * 1 + 0) * L1h + i = 2 * L1h + i by ring]

theorem h1_36_3_word : h1_36_3 = word (2 ^ 36) L1h (fun i => (poly1 T784G4.Stage1.splitMap).coeff (3 * L1h + i)) := by
  have h := h1_36_chunk_word 1 1 (by norm_num) (by norm_num)
  have hif : (if (1 : ℕ) = 0 then T784G4.Stage1.baseData.h1_0
      else if (1 : ℕ) = 1 then T784G4.Stage1.baseData.h1_1
      else T784G4.Stage1.baseData.h1_2) = T784G4.Stage1.baseData.h1_1 := by
    rw [ite_eq_right (by norm_num), ite_eq_left rfl]
  rw [show h1_36_3 = expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_1 1) from rfl, ← hif, h]
  apply word_congr; intro i _; rw [b1_poly1_coeff_eq, show (2 * 1 + 1) * L1h + i = 3 * L1h + i by ring]

theorem h1_36_4_word : h1_36_4 = word (2 ^ 36) L1h (fun i => (poly1 T784G4.Stage1.splitMap).coeff (4 * L1h + i)) := by
  have h := h1_36_chunk_word 2 0 (by norm_num) (by norm_num)
  have hif : (if (2 : ℕ) = 0 then T784G4.Stage1.baseData.h1_0
      else if (2 : ℕ) = 1 then T784G4.Stage1.baseData.h1_1
      else T784G4.Stage1.baseData.h1_2) = T784G4.Stage1.baseData.h1_2 := by
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  rw [show h1_36_4 = expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_2 0) from rfl, ← hif, h]
  apply word_congr; intro i _; rw [b1_poly1_coeff_eq, show (2 * 2 + 0) * L1h + i = 4 * L1h + i by ring]

theorem h1_36_5_word : h1_36_5 = word (2 ^ 36) L1h (fun i => (poly1 T784G4.Stage1.splitMap).coeff (5 * L1h + i)) := by
  have h := h1_36_chunk_word 2 1 (by norm_num) (by norm_num)
  have hif : (if (2 : ℕ) = 0 then T784G4.Stage1.baseData.h1_0
      else if (2 : ℕ) = 1 then T784G4.Stage1.baseData.h1_1
      else T784G4.Stage1.baseData.h1_2) = T784G4.Stage1.baseData.h1_2 := by
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  rw [show h1_36_5 = expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_2 1) from rfl, ← hif, h]
  apply word_congr; intro i _; rw [b1_poly1_coeff_eq, show (2 * 2 + 1) * L1h + i = 5 * L1h + i by ring]

end Band1K2ASec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2SpecSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem b1_add2W_of_cert (w rows L Na Nb : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hL : rows * R = L) (hNa : L ≤ Na) (hNb : L ≤ Nb)
    (fa fb : ℕ → ℕ) (hfa : ∀ i < Na, fa i < 2 ^ w) (hfb : ∀ i < Nb, fb i < 2 ^ w)
    (A B : ℕ) (hA : A = word (2 ^ w) Na fa) (hB : B = word (2 ^ w) Nb fb)
    (res : Bool × ℕ) (hres : res = certAdd2W w rows A B) (hok : res.1 = true) :
    (∀ i < L, fa i + 2 * fb i < 2 ^ w) ∧
    res.2 = word (2 ^ w) L (fun i => fa i + 2 * fb i) := by
  subst hL; subst hres
  exact certAdd2W_sound w rows hw hrows Na Nb hNa hNb fa fb hfa hfb A B hA hB hok

end Band1K2SpecSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2BSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_m2A_soundP_aux (P : ℕ[X])
    (hlt0 : ∀ i < L1h, P.coeff i < 2 ^ 36)
    (hlt1 : ∀ i < L1h, P.coeff (L1h + i) < 2 ^ 36)
    (hlt2 : ∀ i < L1h, P.coeff (2 * L1h + i) < 2 ^ 36)
    (hlt3 : ∀ i < L1h, P.coeff (3 * L1h + i) < 2 ^ 36)
    (hlt4 : ∀ i < L1h, P.coeff (4 * L1h + i) < 2 ^ 36)
    (hlt5 : ∀ i < L1h, P.coeff (5 * L1h + i) < 2 ^ 36)
    (x0 x1 x2 x3 x4 x5 : ℕ)
    (hx0 : x0 = word (2 ^ 36) L1h (fun i => P.coeff i))
    (hx1 : x1 = word (2 ^ 36) L1h (fun i => P.coeff (L1h + i)))
    (hx2 : x2 = word (2 ^ 36) L1h (fun i => P.coeff (2 * L1h + i)))
    (hx3 : x3 = word (2 ^ 36) L1h (fun i => P.coeff (3 * L1h + i)))
    (hx4 : x4 = word (2 ^ 36) L1h (fun i => P.coeff (4 * L1h + i)))
    (hx5 : x5 = word (2 ^ 36) L1h (fun i => P.coeff (5 * L1h + i)))
    (m00 m01 m02 m03 m04 m05 m11 m12 : Bool × ℕ × ℕ)
    (hm00 : m00 = certPair36 400 true x0 x0)
    (hm01 : m01 = certPair36 400 false x0 x1)
    (hm02 : m02 = certPair36 400 false x0 x2)
    (hm03 : m03 = certPair36 400 false x0 x3)
    (hm04 : m04 = certPair36 400 false x0 x4)
    (hm05 : m05 = certPair36 400 false x0 x5)
    (hm11 : m11 = certPair36 400 true x1 x1)
    (hm12 : m12 = certPair36 400 false x1 x2)
    (hok : (m00.1 && m01.1 && m02.1 && m03.1 && m04.1 && m05.1 && m11.1 && m12.1) = true) :
    M2ASpecP P (S2B1M2A.mk (m00.1 && m01.1 && m02.1 && m03.1 && m04.1 && m05.1 && m11.1 && m12.1)
      m00.2 m01.2 m02.2 m03.2 m04.2 m05.2 m11.2 m12.2) := by
  have ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := b1_and8 hok
  exact ⟨pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) true (fun u => P.coeff u) (fun u => P.coeff u) hlt0 hlt0 (fun _ => rfl) x0 x0 hx0 hx0 m00 hm00 k0,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff u) (fun u => P.coeff (L1h + u)) hlt0 hlt1 (fun h => Bool.noConfusion h) x0 x1 hx0 hx1 m01 hm01 k1,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff u) (fun u => P.coeff (2 * L1h + u)) hlt0 hlt2 (fun h => Bool.noConfusion h) x0 x2 hx0 hx2 m02 hm02 k2,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff u) (fun u => P.coeff (3 * L1h + u)) hlt0 hlt3 (fun h => Bool.noConfusion h) x0 x3 hx0 hx3 m03 hm03 k3,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff u) (fun u => P.coeff (4 * L1h + u)) hlt0 hlt4 (fun h => Bool.noConfusion h) x0 x4 hx0 hx4 m04 hm04 k4,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff u) (fun u => P.coeff (5 * L1h + u)) hlt0 hlt5 (fun h => Bool.noConfusion h) x0 x5 hx0 hx5 m05 hm05 k5,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) true (fun u => P.coeff (L1h + u)) (fun u => P.coeff (L1h + u)) hlt1 hlt1 (fun _ => rfl) x1 x1 hx1 hx1 m11 hm11 k6,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff (L1h + u)) (fun u => P.coeff (2 * L1h + u)) hlt1 hlt2 (fun h => Bool.noConfusion h) x1 x2 hx1 hx2 m12 hm12 k7⟩

theorem computeBand1_m2B_soundP_aux (P : ℕ[X])
    (hlt1 : ∀ i < L1h, P.coeff (L1h + i) < 2 ^ 36)
    (hlt2 : ∀ i < L1h, P.coeff (2 * L1h + i) < 2 ^ 36)
    (hlt3 : ∀ i < L1h, P.coeff (3 * L1h + i) < 2 ^ 36)
    (hlt4 : ∀ i < L1h, P.coeff (4 * L1h + i) < 2 ^ 36)
    (hlt5 : ∀ i < L1h, P.coeff (5 * L1h + i) < 2 ^ 36)
    (x1 x2 x3 x4 x5 : ℕ)
    (hx1 : x1 = word (2 ^ 36) L1h (fun i => P.coeff (L1h + i)))
    (hx2 : x2 = word (2 ^ 36) L1h (fun i => P.coeff (2 * L1h + i)))
    (hx3 : x3 = word (2 ^ 36) L1h (fun i => P.coeff (3 * L1h + i)))
    (hx4 : x4 = word (2 ^ 36) L1h (fun i => P.coeff (4 * L1h + i)))
    (hx5 : x5 = word (2 ^ 36) L1h (fun i => P.coeff (5 * L1h + i)))
    (m13 m14 m15 m22 m23 m24 m25 m33 m34 : Bool × ℕ × ℕ)
    (hm13 : m13 = certPair36 400 false x1 x3)
    (hm14 : m14 = certPair36 400 false x1 x4)
    (hm15 : m15 = certPair36 400 false x1 x5)
    (hm22 : m22 = certPair36 400 true x2 x2)
    (hm23 : m23 = certPair36 400 false x2 x3)
    (hm24 : m24 = certPair36 400 false x2 x4)
    (hm25 : m25 = certPair36 353 false x2 x5)
    (hm33 : m33 = certPair36 400 true x3 x3)
    (hm34 : m34 = certPair36 353 false x3 x4)
    (hok : (m13.1 && m14.1 && m15.1 && m22.1 && m23.1 && m24.1 && m25.1 && m33.1 && m34.1) = true) :
    M2BSpecP P (S2B1M2B.mk (m13.1 && m14.1 && m15.1 && m22.1 && m23.1 && m24.1 && m25.1 && m33.1 && m34.1)
      m13.2 m14.2 m15.2 m22.2 m23.2 m24.2 m25.2 m33.2 m34.2) := by
  have h353 : 353 * R ≤ L1h := Nat.mul_le_mul_right R (by norm_num)
  have ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8⟩ := b1_and9 hok
  exact ⟨pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff (L1h + u)) (fun u => P.coeff (3 * L1h + u)) hlt1 hlt3 (fun h => Bool.noConfusion h) x1 x3 hx1 hx3 m13 hm13 k0,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff (L1h + u)) (fun u => P.coeff (4 * L1h + u)) hlt1 hlt4 (fun h => Bool.noConfusion h) x1 x4 hx1 hx4 m14 hm14 k1,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff (L1h + u)) (fun u => P.coeff (5 * L1h + u)) hlt1 hlt5 (fun h => Bool.noConfusion h) x1 x5 hx1 hx5 m15 hm15 k2,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) true (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) hlt2 hlt2 (fun _ => rfl) x2 x2 hx2 hx2 m22 hm22 k3,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) hlt2 hlt3 (fun h => Bool.noConfusion h) x2 x3 hx2 hx3 m23 hm23 k4,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (4 * L1h + u)) hlt2 hlt4 (fun h => Bool.noConfusion h) x2 x4 hx2 hx4 m24 hm24 k5,
    pairSpec36_of_cert 353 (353 * R) L1h (by norm_num) rfl h353 false (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (5 * L1h + u)) hlt2 hlt5 (fun h => Bool.noConfusion h) x2 x5 hx2 hx5 m25 hm25 k6,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) true (fun u => P.coeff (3 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) hlt3 hlt3 (fun _ => rfl) x3 x3 hx3 hx3 m33 hm33 k7,
    pairSpec36_of_cert 353 (353 * R) L1h (by norm_num) rfl h353 false (fun u => P.coeff (3 * L1h + u)) (fun u => P.coeff (4 * L1h + u)) hlt3 hlt4 (fun h => Bool.noConfusion h) x3 x4 hx3 hx4 m34 hm34 k8⟩

end Band1K2BSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A2
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_h3_4_soundP (P : ℕ[X]) (a : S2B1M3A) (ha : M3ASpecP P a)
    (hok : (computeBand1_h3_4 a).1 = true) :
    (∀ i < L1h, f34P P i < 2 ^ 36) ∧ (computeBand1_h3_4 a).2 = word (2 ^ 36) L1h (f34P P) := by
  revert hok
  refine computeBand1_h3_4_elim a (fun s => s.1 = true →
    (∀ i < L1h, f34P P i < 2 ^ 36) ∧ s.2 = word (2 ^ 36) L1h (f34P P)) ?_
  intro s4a s4b s4c s4d hs4a hs4b hs4c hs4d hok'
  rcases ha with ⟨s04, s13, s22, s31, s40, _, _, _⟩
  have ⟨k1, k2, k3, k4⟩ := b1_and4 hok'
  have h400 : 400 * R = L1h := rfl
  have a4a := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    (fun i hi => s04.1 i (by omega)) (fun i hi => s13.1 i (by omega)) a.k04.1 a.k13.1 s04.2.1 s13.2.1 s4a hs4a k1
  have a4b := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a4a.1 (fun i hi => s22.1 i (by omega)) s4a.2 a.k22.1 a4a.2 s22.2.1 s4b hs4b k2
  have a4c := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a4b.1 (fun i hi => s31.1 i (by omega)) s4b.2 a.k31.1 a4b.2 s31.2.1 s4c hs4c k3
  have a4d := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a4c.1 (fun i hi => s40.1 i (by omega)) s4c.2 a.k40.1 a4c.2 s40.2.1 s4d hs4d k4
  exact ⟨fun i hi => a4d.1 i hi, by dsimp only; rw [a4d.2]; apply word_congr; intro i _; rfl⟩

end Band1K3A2
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem oddStep_word_lt (k cNum shFinal U0 : ℕ)
    (hk8 : k ≤ 8) (hsh : shFinal ≤ 96) (hcNum : cNum ≤ 782936746) (hcSh : cNum ≤ 2 ^ shFinal)
    (h6 : 6 ≤ U0) (hU0_hi : U0 + 65536 ≤ 137390000)
    (rf : ℕ → ℕ) (hrf : ∀ pos, rf pos < 2 ^ 36)
    (pW pXW W prevM : ℕ)
    (hpW : pW = word (2 ^ 96) 5 (fun i => rf (U0 - 5 + i)))
    (hpXW : pXW = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)))
    (hW : W = word (2 ^ 96) 65536 (fun u => rf (U0 + u)))
    (hprevM : prevM = (65536 * (∑ d ∈ range 6, (U0 - 1 - d) * rf (U0 - 1 - d)) -
        2049 * k * (∑ d ∈ range 6, rf (U0 - 1 - d))) / 65536) :
    ∃ fO : ℕ → ℕ, oddMainStep96 mkS2FusionCtx k cNum shFinal U0 pW pXW W prevM = word (2 ^ 96) 65536 fO ∧
      ∀ i < 65536, fO i < 2 ^ 92 :=
  ⟨_, oddMainStep96_word k cNum shFinal U0 hk8 hsh hcNum h6 hU0_hi rf hrf pW pXW W prevM hpW hpXW hW hprevM,
    oddStep_lane_lt92 U0 cNum shFinal k rf hU0_hi hcSh hk8 hrf⟩

end TeleStepA
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem evenStep_word_lt (k cNum shFinal U0 : ℕ)
    (hk8 : k ≤ 8) (hsh : shFinal ≤ 38) (hcNum : cNum ≤ 391468374) (hcSh : cNum ≤ 2 ^ shFinal)
    (h6 : 6 ≤ U0) (hU0_hi : U0 + 65536 ≤ 137390000)
    (rf : ℕ → ℕ) (hrf : ∀ pos, rf pos < 2 ^ 36)
    (pW pXW W nextM : ℕ)
    (hpW : pW = word (2 ^ 96) 5 (fun i => rf (U0 - 5 + i)))
    (hpXW : pXW = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)))
    (hW : W = word (2 ^ 96) 65536 (fun u => rf (U0 + u)))
    (hnextM : nextM = (65536 * (∑ d ∈ range 6, (U0 + 65536 - d) * rf (U0 + 65536 - d)) +
        2049 * k * (∑ d ∈ range 6, rf (U0 + 65536 - d)) + 65535) / 65536) :
    ∃ fE : ℕ → ℕ, evenMainStep96 mkS2FusionCtx k cNum shFinal U0 pW pXW W nextM = word (2 ^ 96) 65536 fE ∧
      ∀ i < 65536, fE i < 2 ^ 92 :=
  ⟨_, evenMainStep96_word k cNum shFinal U0 hk8 hsh hcNum h6 hU0_hi rf hrf pW pXW W nextM hpW hpXW hW hnextM,
    evenStep_lane_lt92 U0 cNum shFinal k rf hU0_hi hcSh hk8 hsh hrf⟩

end TeleStepB
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepB1
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem blk_penCur_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (b : ℕ) (hb : b < nStreamBlks) :
    let w := buildDeltaWins mkS2FusionCtx b1 b2 b4 b
    let p := buildDeltaPrevs b1 b2 b4 b
    buildDeltaPenCur mkS2FusionCtx b1 b2 b4 w p =
      word (2 ^ 96) 65536 (fun i => scalarPenAt b1 b2 b4 (w.U0 + i)) := by
  unfold buildDeltaWins buildDeltaPrevs buildDeltaPenCur; dsimp only
  set r0 := Nat.mul 65536 b; set U0 := Nat.add jMin r0; set base := Nat.sub jMin 48
  set idx1 := Nat.add r0 48; set c2 := Nat.add (Nat.shiftRight r0 1) 24; set c4 := Nat.add (Nat.shiftRight r0 2) 12
  set W2 := sliceFine32To96 mkS2FusionCtx.ms32to96_16 idx1 b1.w2; set W3 := sliceFine36To96 mkS2FusionCtx.ms36to96_16 idx1 b1.w3
  set W4 := sliceS2To96 mkS2FusionCtx c2 b2.w4; set W5 := sliceS2To96 mkS2FusionCtx c2 b2.w5
  set W6 := sliceS4_36To96 mkS2FusionCtx.ms36to96_14 mkS2FusionCtx.msUp4 c4 b4.w6
  set W7 := sliceS4_32To96 mkS2FusionCtx.ms32to96_14 mkS2FusionCtx.msUp4 c4 b4.w7; set W8 := sliceK8To96 mkS2FusionCtx U0 b4.w8
  set p2 := prev5Fine 32 idx1 U0 b1.w2; set p4 := prev5S2 c2 U0 b2.w4; set p6 := prev5S4 36 c4 U0 b4.w6
  set p8 := if Nat.ble 136052740 U0 then prev5S4 32 (Nat.shiftRight (Nat.sub U0 136052736) 2) U0 b4.w8 else (0, 0)
  have h48 : 48 ≤ U0 := by have : 48 ≤ jMin := (by decide); dsimp [U0]; omega
  have hU0_hi : U0 + 65536 ≤ 137390000 := by change jMin + 65536 * b + 65536 ≤ 137390000; exact blk_U0_hi b hb
  have hsl := blk_slices_eq b1 b2 b4 b hb; have hpr := blk_prev5_eq b1 b2 b4 b hb
  have hbase_eq : base = jMin - 48 := rfl
  rw [hbase_eq]
  rw [penEvenBand96_word 35 8 1 32 (jMin - 48) U0 p2.1 W2 b1.w2 [3, 44] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) h48 hU0_hi hpr.1.1 hsl.1,
    penOddBand96_word 12 0 1 36 (jMin - 48) U0 W3 b1.w3 [43] [5] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) h48 hU0_hi hsl.2.1,
    penEvenBand96_word 140 12 2 36 (jMin - 48) U0 p4.1 W4 b2.w4 [6, 48, 79, 37] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) h48 hU0_hi hpr.2.2.1.1 hsl.2.2.1,
    penOddBand96_word 13 84 2 36 (jMin - 48) U0 W5 b2.w5 [36, 78] [49, 7] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) h48 hU0_hi hsl.2.2.2.1,
    penEvenBand96_word 560 14 4 36 (jMin - 48) U0 p6.1 W6 b4.w6 [8, 48, 88, 128, 153, 113, 73, 33] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) h48 hU0_hi hpr.2.2.2.2.1.1 hsl.2.2.2.2.1,
    penOddBand96_word 16 160 4 32 (jMin - 48) U0 W7 b4.w7 [32, 72, 112, 152] [129, 89, 49, 9] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) h48 hU0_hi hsl.2.2.2.2.2.1,
    penEvenBand96_word 560 16 4 32 136052736 U0 p8.1 W8 b4.w8 [10, 49, 88, 127, 146, 107, 69, 30] (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) h48 hU0_hi hpr.2.2.2.2.2.2.1 hsl.2.2.2.2.2.2]
  change word (2 ^ 96) 65536 _ + (word (2 ^ 96) 65536 _ + (word (2 ^ 96) 65536 _ + (word (2 ^ 96) 65536 _ +
    (word (2 ^ 96) 65536 _ + (word (2 ^ 96) 65536 _ + word (2 ^ 96) 65536 _))))) = _
  simp only [word_add]
  apply word_congr; intro i _
  have hshr : ∀ a b : ℕ, Nat.shiftRight a b = a / 2 ^ b := fun a b => by
    change a >>> b = a / 2 ^ b; exact Nat.shiftRight_eq_div_pow a b
  have hshl1 : ∀ b : ℕ, Nat.shiftLeft 1 b = 2 ^ b := fun b => by
    change 1 <<< b = 2 ^ b; exact Nat.one_shiftLeft b
  have hsub_n : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul_n : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have hadd_n : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold scalarPenAt; dsimp only
  simp only [hshr, hshl1, hsub_n, hmul_n, hadd_n, List.cons_append, List.nil_append]

end TeleStepB1
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
def buildDeltaPenCurFast (fctx : S2FastCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (w : S2BlkWins) (p : S2BlkPrevs) : ℕ :=
  Nat.add (penEvenBand96Fast fctx 35 8 1 32 w.base w.U0 p.p2.1 w.W2 b1.w2 [3, 44])
    (Nat.add (penOddBand96Fast fctx 12 0 1 36 w.base w.U0 w.W3 b1.w3 [43] [5])
      (Nat.add (penEvenBand96Fast fctx 140 12 2 36 w.base w.U0 p.p4.1 w.W4 b2.w4 [6, 48, 79, 37])
        (Nat.add (penOddBand96Fast fctx 13 84 2 36 w.base w.U0 w.W5 b2.w5 [36, 78] [49, 7])
          (Nat.add (penEvenBand96Fast fctx 560 14 4 36 w.base w.U0 p.p6.1 w.W6 b4.w6 [8, 48, 88, 128, 153, 113, 73, 33])
            (Nat.add (penOddBand96Fast fctx 16 160 4 32 w.base w.U0 w.W7 b4.w7 [32, 72, 112, 152] [129, 89, 49, 9])
              (penEvenBand96Fast fctx 560 16 4 32 136052736 w.U0 p.p8.1 w.W8 b4.w8 [10, 49, 88, 127, 146, 107, 69, 30]))))))

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem scalarSumLenWin_go_eq (s w idxBase posMin posMax win U : ℕ) :
    ∀ d acc : ℕ, Nat.add posMin d ≤ Nat.add U 1 → U ≤ posMax →
      scalarSumLenWin.go s w idxBase (posToC s idxBase posMin) U
        (sliceWinPos s w idxBase posMin posMax win) d acc =
      scalarSumLen.go s w idxBase U win d acc := by
  intro d
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro acc h1 h2
    unfold scalarSumLenWin.go scalarSumLen.go
    have hlo : posMin ≤ Nat.sub U d := by simp only [nadd_eq, nsub_eq] at h1 ⊢; omega
    have hhi : Nat.sub U d ≤ posMax := by simp only [nsub_eq]; omega
    have h1' : Nat.add posMin d ≤ Nat.add U 1 := by simp only [nadd_eq] at h1 ⊢; omega
    rw [readFineWin_sliceWinPos_eq s w idxBase posMin posMax win (Nat.sub U d) hlo hhi]
    exact ih _ h1' h2

theorem swarShiftPrevWFast_eq (s w idxBase b U0 W win k : ℕ)
    (hU0 : b ≤ U0) (hk : k ≤ b) :
    swarShiftPrevWFast mkS2FastCtx.maskAll
      (fun pos => readFineWin s w idxBase (posToC s idxBase (Nat.sub U0 b))
        (sliceWinPos s w idxBase (Nat.sub U0 b) (Nat.sub U0 1) win) pos) U0 W k =
      swarShiftPrevW (fun pos => readFineAt s w idxBase pos win) U0 W k := by
  unfold swarShiftPrevWFast swarShiftPrevW
  split_ifs with h0
  · rfl
  · have hpk : packSeq96
        (fun pos => readFineWin s w idxBase (posToC s idxBase (Nat.sub U0 b))
          (sliceWinPos s w idxBase (Nat.sub U0 b) (Nat.sub U0 1) win) pos)
        (Nat.sub U0 k) k =
        packSeq96 (fun pos => readFineAt s w idxBase pos win) (Nat.sub U0 k) k :=
      packSeq96_congr _ _ _ k fun i hi =>
        let r := sub_add_le_sub hU0 hk (le_refl k) hi
        readFineWin_sliceWinPos_eq s w idxBase _ _ win _ r.1 r.2
    rw [hpk, shiftPrevK_96_fast_eq]

theorem swarShiftNextWFast_eq (s w idxBase U0 W win k : ℕ) (hk : k ≤ 4) :
    swarShiftNextWFast
      (fun pos => readFineWin s w idxBase (posToC s idxBase (Nat.add U0 65536))
        (sliceWinPos s w idxBase (Nat.add U0 65536) (Nat.add U0 65539) win) pos) U0 W k =
      swarShiftNextW (fun pos => readFineAt s w idxBase pos win) U0 W k := by
  unfold swarShiftNextWFast swarShiftNextW
  split_ifs with h0
  · rfl
  · have hpk : packSeq96
        (fun pos => readFineWin s w idxBase (posToC s idxBase (Nat.add U0 65536))
          (sliceWinPos s w idxBase (Nat.add U0 65536) (Nat.add U0 65539) win) pos)
        (Nat.add U0 65536) k =
        packSeq96 (fun pos => readFineAt s w idxBase pos win) (Nat.add U0 65536) k :=
      packSeq96_congr _ _ _ k fun i hi =>
        let r := r_next_range hk hi
        readFineWin_sliceWinPos_eq s w idxBase _ _ win _ r.1 r.2
    rw [hpk, shiftNextK_96_fast_eq]

theorem scalarWDownWin_eq (s w idxBase posMin posMax win : ℕ) :
    ∀ (cs : List ℕ) (startPos : ℕ),
      Nat.add posMin cs.length ≤ Nat.add startPos 1 → startPos ≤ posMax →
      scalarWDownWin s w idxBase (posToC s idxBase posMin) startPos
        (sliceWinPos s w idxBase posMin posMax win) cs =
      scalarWDown s w idxBase startPos win cs := by
  intro cs
  induction cs with
  | nil => intro _ _ _; rfl
  | cons c rest ih =>
    intro startPos hlo hhi
    simp only [List.length_cons, nadd_eq] at hlo
    unfold scalarWDownWin scalarWDown
    have h1 := readFineWin_sliceWinPos_eq s w idxBase posMin posMax win startPos (by omega) hhi
    have h2 := ih (Nat.sub startPos 1) (by simp only [nadd_eq, nsub_eq]; omega) (by simp only [nsub_eq]; omega)
    rw [h1, h2]

theorem scalarEvenMCurFast_go_eq (s w idxBase U win : ℕ) (hU : 5 ≤ U) :
    ∀ d sXW sW : ℕ, d ≤ 6 →
      scalarEvenMCurFast.go s w idxBase U (posToC s idxBase (Nat.sub U 5))
        (sliceWinPos s w idxBase (Nat.sub U 5) U win) d sXW sW =
      scalarEvenMCur.go s w idxBase U win d sXW sW := by
  intro d
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro sXW sW hd
    unfold scalarEvenMCurFast.go scalarEvenMCur.go
    have hbd := even_mcur_bounds hU hd
    have h1 := readFineWin_sliceWinPos_eq s w idxBase (Nat.sub U 5) U win (Nat.sub U d) hbd.1 hbd.2
    have h2 : readFineAt s w idxBase (Nat.sub U d) win =
        if Nat.beq (Nat.land (Nat.sub U d) (Nat.sub s 1)) 0 then
          if Nat.blt (Nat.sub U d) idxBase then 0
          else
            let rel := Nat.sub (Nat.sub U d) idxBase
            let c := if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2
            getLaneW w c win
        else 0 := rfl
    simp only [h1, ← h2]
    exact ih _ _ (Nat.le_of_succ_le hd)

theorem buildDeltaOddMainFast_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (b : ℕ)
    (p : S2BlkPrevs) :
    buildDeltaOddMainFast mkS2FastCtx b1 b2 b4 (buildDeltaWins mkS2FusionCtx b1 b2 b4 b) p =
      buildDeltaOddMain mkS2FusionCtx b1 b2 b4 (buildDeltaWins mkS2FusionCtx b1 b2 b4 b) p := by
  have hge : Nat.add (buildDeltaWins mkS2FusionCtx b1 b2 b4 b).base 5 ≤
      Nat.sub (buildDeltaWins mkS2FusionCtx b1 b2 b4 b).U0 1 := (blk_idx_bounds b).2.2.2.1
  unfold buildDeltaOddMainFast buildDeltaOddMain
  simp only [scalarOddMCurFast_eq 3 1 36 _ _ b1.w3 hge,
    scalarOddMCurFast_eq 5 2 36 _ _ b2.w5 hge,
    scalarOddMCurFast_eq 7 4 32 _ _ b4.w7 hge,
    oddMainStep96Fast_eq]

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem lorExpand_eq_mulCert (S w d x : ℕ) (hw : 0 < w) (h2w : 2 * w ≤ S)
    (hx : x < 2 ^ (w * 2 ^ d)) :
    expandLor (mkLorMasks S w d 0) x =
      T784G4.Stage2.MulCert.expandM S w d (T784G4.Stage2.MulCert.mkMasks S w d 0) x := by
  have hwS : w ≤ S := Nat.le_trans (Nat.le_mul_of_pos_left w (by norm_num)) h2w
  let f : ℕ → ℕ := fun i => HatBase.lane w i x
  have hf : ∀ i < 2 ^ d, f i < 2 ^ w := fun i _ => Nat.mod_lt _ (Nat.two_pow_pos w)
  have hx_w : HatBase.word (2 ^ w) (2 ^ d) f = x := word_lane_of_lt w (2 ^ d) x hx
  rw [← hx_w, lorExpand_word S w d hw h2w f hf]
  exact (T784G4.Stage2.MulCert.expandM_word S w d hw hwS f hf).symm

end BandFastA2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA4
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem c4h1_chunk60Fast_eq (cIdx : ℕ) :
    c4h1_chunk60Fast (HatBase.rep2T 24 19 (onesMask 12)) (HatBase.rep2T 48 18 (onesMask 24))
      (masks48to60 18) (onesMask (Nat.mul 12 1048576)) (onesMask (Nat.mul 60 L4h))
      T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2 cIdx =
    c4h1_chunk60 cIdx := by
  unfold c4h1_chunk60Fast c4h1_chunk60
  dsimp only
  let startFine := Nat.mul (Nat.mul 4 L4h) cIdx
  have hraw : concatTree 15728640
      (c4h1_sub60 (HatBase.rep2T 24 19 (onesMask 12)) (HatBase.rep2T 48 18 (onesMask 24))
        (masks48to60 18) (onesMask (Nat.mul 12 1048576))
        T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2
        startFine) 6 0 17 =
      hat4Chunked20Aux (masks12to60 20) (mkHatEvenMask2T 60 19) (mkHatMasks 60 19)
        (mkHatEvenMask2T 60 18) (mkHatMasks 60 18) 17 startFine 0 0 := by
    rw [concatTree_eq_linAux 15728640 _ 5 0 17 (by norm_num)]
    have h0 := hat4Chunked20Aux_eq_linAux startFine 17 0 0 0
    rw [show Nat.add startFine (Nat.mul 0 1048576) = startFine from Nat.add_zero startFine] at h0
    exact h0.symm
  exact congrArg (fun z => Nat.land z (onesMask (Nat.mul 60 L4h))) hraw

end BandFastA4
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem mkPairD_spec (w rows A : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400) :
    let cm := mkCertMask w rows
    let p := mkPairD w cm A
    p.1 = Nat.land A cm.maskM ∧ p.1 < 2 ^ cm.bits ∧ p.2 = dsum0 (2 ^ w) (rows * R) p.1 := by
  dsimp only [mkPairD]
  have hlt : Nat.land A (mkCertMask w rows).maskM < 2 ^ (mkCertMask w rows).bits :=
    land_onesMask_lt_a5 A (mkCertMask w rows).bits
  exact ⟨rfl, hlt, cm_dsum2_eq_dsum0 w rows _ hw hrows hlt⟩

end BandFastA5
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5B
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem certPairFull_spec_gen (w rows : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (isSqr : Bool) (A B X dX Y dY : ℕ)
    (hX : X = Nat.land A (mkCertMask w rows).maskM) (hdX : dX = dsum0 (2 ^ w) (rows * R) X)
    (hY : Y = Nat.land B (mkCertMask w rows).maskM) (hdY : dY = dsum0 (2 ^ w) (rows * R) Y)
    (hSqr : isSqr = true → X = Y ∧ dX = dY) :
    let cm := mkCertMask w rows
    let r := certPairFull w cm isSqr X dX Y dY
    let ref := certPairRef w rows isSqr A B
    r.1 = ref.1 ∧ r.2.1 = ref.2.1 ∧ r.2.1 < 2 ^ cm.bits ∧
    r.2.2.1 = dsum0 (2 ^ w) (rows * R) r.2.1 ∧
    r.2.2.2.1 = ref.2.2 ∧ r.2.2.2.1 < 2 ^ cm.bits ∧
    r.2.2.2.2 = dsum0 (2 ^ w) (rows * R) r.2.2.2.1 := by
  set cm := mkCertMask w rows
  have hXlt : X < 2 ^ cm.bits := hX ▸ land_onesMask_lt_a5 A cm.bits
  have hYlt : Y < 2 ^ cm.bits := hY ▸ land_onesMask_lt_a5 B cm.bits
  have hdX4 : dsumChunk4 w cm.m4 cm.d4 X = dX := by rw [cm_dsum4_eq_dsum0 w rows X hw hrows hXlt, hdX]
  have hdY4 : dsumChunk4 w cm.m4 cm.d4 Y = dY := by rw [cm_dsum4_eq_dsum0 w rows Y hw hrows hYlt, hdY]
  cases isSqr with
  | true =>
    obtain ⟨hXY, hdXY⟩ := hSqr rfl; subst hXY; subst hdXY
    have hp_lt : Nat.pow X 2 < 2 ^ cm.bits * 2 ^ cm.bits := by
      change X ^ 2 < _; rw [sq]; exact Nat.mul_lt_mul'' hXlt hXlt
    have hlo_lt : Nat.land (Nat.pow X 2) cm.maskM < 2 ^ cm.bits := land_onesMask_lt_a5 _ cm.bits
    have hhi_lt : Nat.shiftRight (Nat.pow X 2) cm.bits < 2 ^ cm.bits := by
      change (Nat.pow X 2) >>> cm.bits < _; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul hp_lt
    unfold certPairFull certPairRef sqrCert4; simp only [↓reduceIte]
    rw [← hX, hdX4,
      cm_dsum2_eq_dsum0 w rows (Nat.land (Nat.pow X 2) cm.maskM) hw hrows hlo_lt,
      cm_dsum2_eq_dsum0 w rows (Nat.shiftRight (Nat.pow X 2) cm.bits) hw hrows hhi_lt,
      cm_dsum4_eq_dsum0 w rows (Nat.land (Nat.pow X 2) cm.maskM) hw hrows hlo_lt,
      cm_dsum4_eq_dsum0 w rows (Nat.shiftRight (Nat.pow X 2) cm.bits) hw hrows hhi_lt,
      show Nat.pow dX 2 = Nat.mul dX dX by change dX ^ 2 = dX * dX; ring]
    exact ⟨rfl, rfl, hlo_lt, rfl, rfl, hhi_lt, rfl⟩
  | false =>
    have hp_lt : Nat.mul X Y < 2 ^ cm.bits * 2 ^ cm.bits := Nat.mul_lt_mul'' hXlt hYlt
    have hlo_lt : Nat.land (Nat.mul X Y) cm.maskM < 2 ^ cm.bits := land_onesMask_lt_a5 _ cm.bits
    have hhi_lt : Nat.shiftRight (Nat.mul X Y) cm.bits < 2 ^ cm.bits := by
      change (Nat.mul X Y) >>> cm.bits < _; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul hp_lt
    unfold certPairFull certPairRef mulCert4; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hX, ← hY, hdX4, hdY4,
      cm_dsum2_eq_dsum0 w rows (Nat.land (Nat.mul X Y) cm.maskM) hw hrows hlo_lt,
      cm_dsum2_eq_dsum0 w rows (Nat.shiftRight (Nat.mul X Y) cm.bits) hw hrows hhi_lt,
      cm_dsum4_eq_dsum0 w rows (Nat.land (Nat.mul X Y) cm.maskM) hw hrows hlo_lt,
      cm_dsum4_eq_dsum0 w rows (Nat.shiftRight (Nat.mul X Y) cm.bits) hw hrows hhi_lt]
    exact ⟨rfl, rfl, hlo_lt, rfl, rfl, hhi_lt, rfl⟩

end BandFastA5B
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b4_packBaseFast_eq (y : S2B4C678) (okPrev : Bool) :
    computeBand4_packBaseFast (mkCertMask 60 135) y okPrev =
      computeBand4_packBase y okPrev := by
  unfold computeBand4_packBaseFast computeBand4_packBase
  simp only [pqWordWH_60_135, baseRamp48_land49_eq,
    packWin16Tree_eq 60 36 22 true winLen4 _ (by decide),
    packWin16Tree_eq 60 32 26 false winLen4 _ (by decide),
    packWin16Tree_eq 60 32 32 true winLen8 _ (by decide)]

end BandFastB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1Fast_aux (h0 h1 h2_1 h3 h4 h5 : ℕ) : S2Band1Out :=
  let cm400 := mkCertMask 36 400
  let cm353 := mkCertMask 36 353
  let cm234 := mkCertMask 36 234
  let m2w234 := repBin 72 (Nat.mul 234 R) (onesMask 36)
  let d4 := mkB1H1_400 cm400 h0 h1 h2_1 h3 h4 h5
  let dr := mkB1H1_rem cm353 cm234 h0 h1 h2_1 h3 h4 h5
  let h2o := computeBand1_k2Fast cm400 cm353 d4 dr
  let h2d := mkB1H2DFrom cm234 h2o
  let m3A := computeBand1_m3AFast cm400 h2d d4
  let m3B := computeBand1_m3BFast cm400 cm234 m2w234 h2d d4 dr
  let h3_4 := computeBand1_h3_4Fast cm400 m3A
  let h3_5 := computeBand1_h3_5Fast cm400 m3A m3B
  let h3_6 := computeBand1_h3_6Fast cm234 m3A m3B
  computeBand1_finFast cm400 h0 h1 h2_1 h3 h2o.base m3A m3B h3_4 h3_5 h3_6

def computeBand1_k2Pack (h0 h1 h2_1 h3 h4 h5 : ℕ) : S2B1H2DOut :=
  let cm400 := mkCertMask 36 400
  let cm353 := mkCertMask 36 353
  let dr353 : S2B1H1_rem :=
    { d2_353 := mkPairD 36 cm353 h2_1, d3_353 := mkPairD 36 cm353 h3
      d4_353 := mkPairD 36 cm353 h4, d5_353 := mkPairD 36 cm353 h5
      d0_234 := (0, 0), d1_234 := (0, 0), d2_234 := (0, 0)
      d3_234 := (0, 0), d4_234 := (0, 0), d5_234 := (0, 0) }
  computeBand1_k2Fast cm400 cm353 (mkB1H1_400 cm400 h0 h1 h2_1 h3 h4 h5) dr353

end BandFastD
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def c4h1_0_sync : PLift (Nat.beq (Nat.land c4h1_0_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

def c4h1_1_sync : PLift (Nat.beq (Nat.land c4h1_1_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def b4_pack : { o : S2Band4Out // o = gatedVal True.intro (computeBand4Fast c4h1_0_pack.val c4h1_1_pack.val) } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

def b2_k2_sync : PLift (b2_k2_pack.val.base.ok = true) :=
  ⟨by decide +kernel⟩

theorem b2_k2_pack_eq : b2_k2_pack.val = computeBand2_k2Pack c2h1_0_pack.val c2h1_1_pack.val c2h1_2_pack.val c2h1_3_pack.val :=
  b2_k2_pack.property.trans (gatedVal_eq True.intro (computeBand2_k2Pack c2h1_0_pack.val c2h1_1_pack.val c2h1_2_pack.val c2h1_3_pack.val))

set_option maxHeartbeats 0 in
def b2_k4_pack : { o : S2B2C4D // o = gatedVal True.intro (computeBand2_k4Pack b2_k2_pack.val) } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

end ExecMat
end T784G4.Stage2

end
