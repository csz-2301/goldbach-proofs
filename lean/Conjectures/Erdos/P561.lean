import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M54
import Conjectures.Erdos.P561.M57

/-
Adapted from github.com/rleshner/erdos-561 (commit 1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc).
MIT License - Copyright (c) 2026 Robert Leshner.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:
The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.
THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section Mod378
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem shiftFam_step3_k0
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0))) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  obtain ⟨a_top, b_top, hmem, hsum, ha2, haD, hb2, hbD, hW_cg, hW_tau⟩ :=
    exists_top_layer_achiever_fam hD hF_val hG hell hdeg
  by_cases ha3 : 3 ≤ a_top[0]'(isValidSeq_length_pos (hF_val _ hmem).1) ∧
      3 ≤ b_top[0]'(isValidSeq_length_pos (hF_val _ hmem).2)
  · have hDne4 : D ≠ 4 := fun h4 =>
      no_b1_D3_D4_of_arrows_fam (Or.inr h4) hG hdeg (a_top, b_top) hmem
        (isValidSeq_length_pos (hF_val _ hmem).1)
        (isValidSeq_length_pos (hF_val _ hmem).2) hsum ha3
    have hD5 : 5 ≤ D := by omega
    exact pureBranchI_residual_shift hD5 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
      ha3.1 ha3.2 hsum hW_tau
  · by_cases hb_eq2 : b_top[0]'(isValidSeq_length_pos (hF_val _ hmem).2) = 2
    · have ha_eqD : a_top[0]'(isValidSeq_length_pos (hF_val _ hmem).1) = D := by omega
      have hW_cg' : layerW (shiftFam n m d S 0) (D + 1) ≤ countGe a_top D + countGe b_top 2 - 1 := by
        simpa [ha_eqD, hb_eq2] using hW_cg
      have hW_tau' : layerW (shiftFam n m d S 0) (D + 1) ≤ tauAB G 1 (D - 1) := by
        rw [tauAB_comm]; simpa [ha_eqD, hb_eq2] using hW_tau
      exact gap3_nonshift_k0 hD hdeg hn hm hS hG hell hnu hIH
        a_top b_top hmem ha_eqD hb_eq2 hW_cg' hW_tau'
    · have ha_eq2 : a_top[0]'(isValidSeq_length_pos (hF_val _ hmem).1) = 2 := by omega
      have hb_eqD : b_top[0]'(isValidSeq_length_pos (hF_val _ hmem).2) = D := by omega
      have hS_sw : ∀ x ∈ S.image (fun y => d - y), x ≤ d := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
      have hG_sw : ArrowsFam G (shiftFam m n d (S.image (fun y => d - y)) 0) := by
        rw [shiftFam_swap hS]; exact arrowsFam_image_swap hG
      have hell_sw : ellFam (shiftFam m n d (S.image (fun y => d - y)) 0) 2 = D + 1 := by
        rw [shiftFam_swap hS, ellFam_image_swap]; exact hell
      have hnu_sw : matchingNum G ≤ lenFam (shiftFam m n d (S.image (fun y => d - y)) 0) - 1 := by
        rw [shiftFam_swap hS, lenFam_image_swap]; exact hnu
      have hIH_sw : IH_shift_k0 (targetLFam (shiftFam m n d (S.image (fun y => d - y)) 0)) := by
        rw [shiftFam_swap hS, targetLFam_image_swap]; exact hIH
      have hmem_sw : (b_top, a_top) ∈ shiftFam m n d (S.image (fun y => d - y)) 0 := by
        rw [shiftFam_swap hS]; exact Finset.mem_image.mpr ⟨(a_top, b_top), hmem, rfl⟩
      have hW_cg_sw : layerW (shiftFam m n d (S.image (fun y => d - y)) 0) (D + 1) ≤
          countGe b_top D + countGe a_top 2 - 1 := by
        rw [shiftFam_swap hS, layerW_image_swap]
        have h1 : layerW (shiftFam n m d S 0) (D + 1) ≤ countGe a_top 2 + countGe b_top D - 1 := by
          simpa [ha_eq2, hb_eqD] using hW_cg
        omega
      have hW_tau_sw : layerW (shiftFam m n d (S.image (fun y => d - y)) 0) (D + 1) ≤ tauAB G 1 (D - 1) := by
        rw [shiftFam_swap hS, layerW_image_swap]
        simpa [ha_eq2, hb_eqD] using hW_tau
      have hres := gap3_nonshift_k0 hD hdeg hm hn hS_sw hG_sw hell_sw hnu_sw hIH_sw
        b_top a_top hmem_sw hb_eqD ha_eq2 hW_cg_sw hW_tau_sw
      rw [shiftFam_swap hS, targetLFam_image_swap] at hres
      exact hres
theorem erdos_561 :
    ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sizeRamsey
        (fromRel (fun (u v : Σ i : Fin s, Fin (n i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧
            (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0)))
        (fromRel (fun (u v : Σ i : Fin t, Fin (m i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧
            (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0))) =
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
              (fun p ↦ n p.1 + m p.2 - 1) := by
  intro s t hs ht n m hn hm hn1 hm1
  apply sizeRamsey_eq_of_dkFam_zero hs ht hn hm hn1 hm1
  intro N G hArr
  rw [← shiftFam_range_eq_dkFam] at hArr ⊢
  exact shiftFam_k0_edge_lower_bound_of_step3
    (fun _ hIH {N D} hD {G n' m'} hn' hm' {d S} hS hG hell hL hdeg hnu => by
      subst hL
      exact shiftFam_step3_k0 hD hn' hm' hS hG hell hdeg hnu hIH)
    (isValidSeq_ofFn hs hn hn1) (isValidSeq_ofFn ht hm hm1)
    (fun x hx => Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hArr
end Erdos561
end Mod378

theorem Conjectures.Erdos.P561 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let sr {V W : Type} (G : SimpleGraph V) (J : SimpleGraph W) := sInf {m : ℕ |
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.edgeSet.ncard = m ∧
    ∀ R : SimpleGraph (Fin n), R ≤ H → G.IsContained R ∨ J.IsContained (H \ R)};
let forest {s : ℕ} (n : Fin s → ℕ) := SimpleGraph.fromRel (fun u v : Σ i : Fin s, Fin (n i + 1) =>
  u.1 = v.1 ∧ (u.2.val = 0 ∨ v.2.val = 0));
(∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sr (forest n) (forest m) =
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
              (fun p ↦ n p.1 + m p.2 - 1))
) := by
  dsimp only
  intro s t hs ht n m hn hm hn1 hm1
  convert Erdos561.erdos_561 s t hs ht n m hn hm hn1 hm1 using 1
  · rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
