import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M40
import Conjectures.Erdos.P561.M44
import Conjectures.Erdos.P561.M46
import Conjectures.Erdos.P561.M47
import Conjectures.Erdos.P561.M48
import Conjectures.Erdos.P561.M49
import Conjectures.Erdos.P561.M52
import Conjectures.Erdos.P561.M55
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod359
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private theorem br2a_exception_blue_witness
    {N D d H h : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hH : 3 ≤ H) (hHh : H < h) (hhD : h ≤ D)
    (hanch : layerW (shiftFam n m d S 0) H ≤ countGe a H + b.length - 1)
    (hpos : b.length < layerW (shiftFam n m d S 0) h)
    (hexc : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) <
      layerW (shiftFam n m d S 0) h) :
    ∃ x₀ x, a = n.drop x₀ ∧ b = m.drop (d - x₀) ∧ x₀ < x ∧ x ∈ S ∧
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧ 0 < countGe (m.drop (d - x)) h ∧
      layerW (shiftFam n m d S 0) h = (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hab := w1_matching_at_anchor hf (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have e := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hab
  have ea := two_three_le_excess a
  obtain ⟨x₀, hx₀, hax, hbx, x, hx, u, v, hlt, hp', hu, hv, huv, hru, hbv, hw, hblue,
    hrlen, hcgu, hcap, hblen, hbcount⟩ :=
    chit_achiever_props hD hn hm hS hp haD hb2 (mem_Icc.mpr ⟨by omega, hhD⟩) hexc
  have hu2 : u ≤ 2 := by
    by_contra! hh
    have := ns_countGe_antitone a (show 3 ≤ u by omega)
    omega
  have hmpos := hbv.trans (ns_countGe_antitone (m.drop (d - x)) (show H ≤ v by omega))
  have ha' : IsValidSeq (n.drop x) := (hf _ hp').1
  have hb' : IsValidSeq (m.drop (d - x)) := (hf _ hp').2
  have hEndpoint := layerW_ge_countGe_add_of_mem hf hp' (h := H) (u := 1) (v := H) (by omega)
    (by rw [ns_countGe_one_eq_length ha']; exact isValidSeq_length_pos ha') hmpos
  rw [ns_countGe_one_eq_length ha'] at hEndpoint
  have hH3 := ns_countGe_antitone a hH
  have cb : 1 ≤ countGe b 2 :=
    (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hc : countGe a 2 < b.length := by
    by_contra! hbnd
    have hl := w1_length_of_excess hD hdeg ha hb (hG _ hp) hab (by omega)
    have hpair : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
    have he' : countGe (m.drop (d - x)) 2 ≤ excessSum (m.drop (d - x)) := by
      simpa using (mul_countGe_le_excessSum hb' (by decide : 2 ≤ 2))
    have hl' := w1_length_of_excess hD hdeg hb' ha' (arrows_symm (hG _ hp')) hpair (by omega)
    omega
  have hu1 : u = 1 := by
    by_contra! hnot
    have := ns_countGe_antitone a (show 2 ≤ u by omega)
    omega
  subst u
  have hvh : v = h := by omega
  subst v
  rw [ns_countGe_one_eq_length ha'] at hw
  have hlow := layerW_ge_countGe_add_of_mem hf hp' (h := h) (u := 1) (v := h) (by omega) hru hbv
  rw [ns_countGe_one_eq_length ha'] at hlow
  exact ⟨x₀, x, hax, hbx, hlt, hx, hp', hbv, le_antisymm hw hlow⟩
private theorem br2a_short_blue_le_anchor {N D d Δ c h x₀ x : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hab : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hxd : x ≤ d) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀)) (hlt : x₀ < x)
    (hp : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hc : 3 ≤ c) (hbudget : Δ + 1 ≤ countGe a c + b.length - 1)
    (hsmall : 2 * (n.drop x).length ≤ Δ) (hh : 4 ≤ h) (hq : 0 < countGe (m.drop (d - x)) h) :
    (n.drop x).length + countGe (m.drop (d - x)) h ≤ b.length := by
  have val := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (val _ hab).1
  have hb : IsValidSeq b := (val _ hab).2
  have hl : IsValidSeq (n.drop x) := (val _ hp).1
  have hz : IsValidSeq (m.drop (d - x)) := (val _ hp).2
  have hnuA := w1_matching_at_anchor val (shiftFam_layerW_upper_k0 hD hn hm hS hab haD hb2).1 hnu
  have aT := w1_excess_after_twos hD hdeg ha hb (hG _ hab) hnuA
  have ea := two_three_le_excess a
  have ac3 := ns_countGe_antitone a hc
  have ac2 := ns_countGe_antitone a (show 2 ≤ c by omega)
  have hbpos := isValidSeq_length_pos hb
  have hlpos := isValidSeq_length_pos hl
  have hs : (n.drop x).length + (x - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at hlpos
    omega
  have ht : (m.drop (d - x)).length = b.length + (x - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hbpos
    omega
  have hnuB : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
  have b2pos : 1 ≤ countGe b 2 :=
    (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have zb2 : x - x₀ ≤ countGe (m.drop (d - x)) 2 := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at b2pos
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  have bh0 : countGe b h = 0 := by
    by_contra! hpos
    have := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) h).mpr (show 0 < countGe b h by omega)
    omega
  have hqδ : countGe (m.drop (d - x)) h ≤ x - x₀ := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at bh0
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  have hzsum (z : List ℕ) : countGe z 2 + 2 * countGe z h ≤ excessSum z := by
    rw [countGe_eq_card_fin, countGe_eq_card_fin, excessSum]
    simp only [Finset.card_filter, two_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    split <;> split <;> omega
  have hblueCost := hzsum (m.drop (d - x))
  have hredExcess : excessSum a < b.length := by
    by_contra! hnlt
    have hlen := w1_length_of_excess hD hdeg ha hb (hG _ hab) hnuA hnlt
    have hlen' := w1_length_of_excess hD hdeg hz hl (arrows_symm (hG _ hp)) hnuB (by omega)
    omega
  by_cases es : (n.drop x).length ≤ excessSum (m.drop (d - x))
  · have hlen' := w1_length_of_excess hD hdeg hz hl (arrows_symm (hG _ hp)) hnuB es
    omega
  · omega
private lemma br2a_red_count_cost (a : List ℕ) :
    countGe a 2 + countGe a 3 + countGe a 4 ≤ excessSum a := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin, countGe_eq_card_fin, excessSum]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split <;> split <;> split <;> omega
theorem br2a_half_mass_preserves_rows {N D d H Δ mass : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hH : 3 ≤ H) (ht : b.length ≤ Δ)
    (hanch : layerW (shiftFam n m d S 0) H ≤ countGe a H + b.length - 1)
    (hbig : Δ + countGe b 2 ≤ layerW (shiftFam n m d S 0) H)
    {P : List (Finset (Fin N))} (hnd : P.Nodup) (hodd : ∀ K ∈ P, Odd K.card)
    (hmass : (P.map (fun K => (K.card - 1) / 2)).sum = mass) (hhalf : 2 * mass ≤ Δ) :
    ∀ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h ≤ mass +
      layerW (shiftFam n m (d + mass) (finsetAdd S (achievableSet P ∅)) 0) h := by
  let F := shiftFam n m d S 0
  let F' := shiftFam n m (d + mass) (finsetAdd S (achievableSet P ∅)) 0
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hab := w1_matching_at_anchor hf (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have hpaD : 0 < countGe a D :=
    (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hredExcess := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hab
  have hredCost := br2a_red_count_cost a
  have hblueTop : 0 < countGe b 2 :=
    (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hcH := ns_countGe_antitone a hH
  have hblueLen : mass < b.length := by omega
  have wt : (P.map (fun K => K.card / 2)).sum = mass := by
    convert hmass using 1
    congr 1
    exact List.map_congr_left fun K hK => by obtain ⟨k, hk⟩ := hodd K hK; omega
  have zeroA : 0 ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by simp, by simp⟩
  have fullA : mass ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr ⟨P.toFinset, Subset.rfl, 0, by simp, by rw [List.sum_toFinset _ hnd, wt]; omega⟩
  have transfer {r z : List ℕ} (hr : (r, z) ∈ F) {h u v k : ℕ} (hk : k ∈ achievableSet P (∅ : Finset (Fin N)))
      (hh : 1 ≤ h) (huv : h + 1 ≤ u + v) (hku : k < countGe r u) (hkv : mass - k < countGe z v) :
      countGe r u + countGe z v - 1 ≤ mass + layerW F' h := by
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hr hnd hodd hk hh huv hku
      (by simpa only [card_empty, Nat.add_zero, hmass] using hkv)
    simpa only [card_empty, Nat.add_zero, hmass, F'] using hdrop
  intro h hh
  change layerW F h ≤ mass + layerW F' h
  have hhI := mem_Icc.mp hh
  by_cases high : Δ ≤ layerW F h
  · by_cases hzero : layerW F h = 0
    · omega
    obtain ⟨z, _, u, v, hr, hu, hv, hs, hau, hbv, hw⟩ := layerW_achieved_pair_k0 hn hm hhI.1
      (by omega : 1 ≤ layerW F h)
    change layerW F h ≤ _ at hw
    by_cases hu' : mass < countGe (n.drop z) u
    · exact hw.trans (transfer hr fullA hhI.1 hs.ge hu' (by omega))
    · exact hw.trans (transfer hr zeroA hhI.1 hs.ge hau (by omega))
  have hgt : H < h := by
    by_contra! hle
    have := layerW_antitone_h F hle
    change Δ + countGe b 2 ≤ layerW F H at hbig
    omega
  have ha_h : 0 < countGe a h := hpaD.trans_le (ns_countGe_antitone _ hhI.2)
  have red := transfer hp zeroA hhI.1 (u := h) (v := 1) (by omega) ha_h
    (by rw [ns_countGe_one_eq_length hb]; omega)
  rw [ns_countGe_one_eq_length hb] at red
  by_contra! fail
  have secondary : countGe a (h - 1) + countGe b 2 - 1 < layerW F h := by
    by_cases hsec : mass < countGe a (h - 1)
    · have bound := transfer hp fullA hhI.1 (u := h - 1) (v := 2) (by omega) hsec (by omega)
      omega
    · by_cases heq : h - 1 = H
      · rw [heq] at hsec ⊢
        omega
      · have ha4 := ns_countGe_antitone a (show 4 ≤ h - 1 by omega)
        omega
  have exception : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) < layerW F h := by omega
  have hrow : b.length < layerW F h := by omega
  obtain ⟨x₀, x, hax, hbx, hlt, hx, hpx, hxb, hw⟩ := br2a_exception_blue_witness
    hD hdeg hn hm hS hG hnu hp haD hb2 hH hgt hhI.2 hanch hrow exception
  have haxv := (hf _ hpx).1
  by_cases hl : mass < (n.drop x).length
  · have hxpay := transfer hpx fullA hhI.1 (u := 1) (v := h) (by omega)
      (by rwa [ns_countGe_one_eq_length haxv]) (by omega)
    rw [ns_countGe_one_eq_length haxv] at hxpay
    change (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ mass + layerW F' h at hxpay
    change layerW F h = _ at hw
    omega
  · have hlow := br2a_short_blue_le_anchor (Δ := Δ) hD hdeg hn hm hS hG hnu hp haD hb2
        (hS x hx) hax hbx hlt hpx hH (by omega) (by omega) (by omega : 4 ≤ h) hxb
    change layerW F h = _ at hw
    omega
end Erdos561
end Mod359
section Mod360
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem split_at_credit {α : Type*} (f : α → ℕ) {cap : ℕ} (K : List α)
    (hf : ∀ a ∈ K, f a ≤ cap) {W : ℕ} (hW : 1 ≤ W) (hpay : W ≤ (K.map f).sum) :
    ∃ P Q, K = P ++ Q ∧ W ≤ (P.map f).sum ∧ (P.map f).sum < W + cap := by
  induction K generalizing W with
  | nil => simp at hpay; omega
  | cons a L ih =>
    have ha := hf a (by simp)
    simp only [List.map_cons, List.sum_cons] at hpay
    by_cases h : W ≤ f a
    · exact ⟨[a], L, rfl, by simpa using h, by simp; omega⟩
    · obtain ⟨P, Q, hPQ, hlo, hhi⟩ := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
        (W := W - f a) (by omega) (by omega)
      exact ⟨a :: P, Q, by simp [hPQ], by simp; omega, by simp; omega⟩
theorem gap3_exists_affordable_half_mass {N D W : ℕ} (hD : 5 ≤ D) (hW : 2 ≤ W)
    {G : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))}
    (hfund : D * W ≤ 2 * prefixCredit G D Ks) :
    ∃ P : List (Finset (Fin N)), P.Sublist Ks ∧ P ≠ [] ∧
      W ≤ prefixCredit G D P ∧ 2 * prefixMass P ≤ prefixMass Ks := by
  have enough : 2 * W + D / 2 ≤ prefixCredit G D Ks + 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hD
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hW
    simp only [Nat.add_mul, Nat.mul_add] at hfund
    omega
  obtain ⟨P, Q, hPQ, hP, hcap⟩ := split_at_credit (fun K : Finset (Fin N) => (D - bdryDef G D K) / 2)
    (cap := D / 2) Ks (fun K _ => by omega) (W := W) (by omega)
    (by change W ≤ prefixCredit G D Ks; omega)
  change W ≤ prefixCredit G D P at hP
  change prefixCredit G D P < W + D / 2 at hcap
  have es : prefixCredit G D Ks = prefixCredit G D P + prefixCredit G D Q := by
    simp [hPQ, prefixCredit]
  have ws : prefixMass Ks = prefixMass P + prefixMass Q := by simp [hPQ, prefixMass]
  have nonempty {L : List (Finset (Fin N))} (hL : W ≤ prefixCredit G D L) : L ≠ [] := by
    intro h; simp [h, prefixCredit] at hL; omega
  have hQ : W ≤ prefixCredit G D Q := by omega
  rcases le_total (prefixMass P) (prefixMass Q) with h | h
  · exact ⟨P, hPQ ▸ List.sublist_append_left .., nonempty hP, hP, by omega⟩
  · exact ⟨Q, hPQ ▸ List.sublist_append_right .., nonempty hQ, hQ, by omega⟩
theorem component_mass_eq_prefixMass
    {N D : ℕ} {G : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))}
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) :
    (Ks.map (fun K => (K.card - 1) / 2)).sum = prefixMass Ks :=
  congrArg List.sum (List.map_congr_left fun K hK => by
    have := oddDegDComp_card_eq (hcomp K hK)
    omega)
theorem gap3_affordable_component_drop_close
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks P : List (Finset (Fin N))} (hnod : Ks.Nodup) (hdis : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hP : P.Sublist Ks) (hne : P ≠ []) :
    let F := shiftFam n m d S 0
    let w := prefixMass P
    layerW F (D + 1) ≤ prefixCredit G D P →
    (∀ h ∈ Icc 1 D, layerW F h ≤ w +
        layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet P ∅)) 0) h) →
    targetLFam F ≤ G.edgeSet.ncard := by
  intro F w hcredit hdrop
  have hcompP (K) (hK : K ∈ P) := hcomp K (hP.subset hK)
  have mass : (P.map (fun K => (K.card - 1) / 2)).sum = w := component_mass_eq_prefixMass hcompP
  apply gap3_case0_close hD hn hm hS hG hell ih P (hnod.sublist hP) (hdis.sublist hP)
    hne hcompP ∅ (by simp [deleteVertsEdges_empty]) hcredit
  simpa only [mass, card_empty, add_zero] using hdrop
theorem gap3_br2a_anchor_close
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hfund : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * prefixCredit G D Ks)
    {Δ c : ℕ} (hmass : prefixMass Ks ≤ Δ) (hc : 3 ≤ c)
    (ht : b.length ≤ Δ)
    (hanch : layerW (shiftFam n m d S 0) c ≤ countGe a c + b.length - 1)
    (hbig : Δ + layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) c) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  obtain ⟨P, hP, hne, hcredit, hhalf⟩ := gap3_exists_affordable_half_mass hD hW hfund
  apply gap3_affordable_component_drop_close (by omega) hn hm hS hG hell hIH hnd hdisj hcomp
    hP hne hcredit
  have hf := isValidFam_shiftFam hn hm d S 0 _ hab
  have hDpos : 0 < countGe a D :=
    (getElem_ge_iff_lt_countGe hf.1.2.2 (isValidSeq_length_pos hf.1) D).mp haD.ge
  have htop := (shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hab haD hb2).2.2.2
  have hcompP (K) (hK : K ∈ P) := hcomp K (hP.subset hK)
  exact br2a_half_mass_preserves_rows (by omega) hdeg hn hm hS hG hnu hab haD hb2 hc ht hanch
    (by omega) (hnd.sublist hP) (fun K hK => (hcompP K hK).hodd)
    (component_mass_eq_prefixMass hcompP) (hhalf.trans hmass)
section
variable
    {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hhmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h_min <
      layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) h_min)
    (hnoChit_min : layerW (shiftFam n m d S 0) h_min ≤
      max (countGe a_top h_min + b_top.length - 1) (countGe a_top (h_min - 1) + countGe b_top 2 - 1))
    (hbr2A : countGe a_top (h_min - 1) + countGe b_top 2 - 1 ≤
      countGe a_top h_min + b_top.length - 1)
include hD hdeg hn hm hS hG hell hnu hIH hmem haD hb2 hW2 hnd hdisj hK2 hcomp hnuK
  he_del hWtop_2e hHdeg he_X h1_hit hWD_bd hEr hhmin_I hhmin_lt hlo_drop hWhmin_ge hnoChit_min hbr2A
lemma chit_hmin_noChit_br2A_close
    (hJmulti : (Finset.Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≠ {D}) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hf := isValidFam_shiftFam hn hm d S 0 _ hmem
  have hpos : 0 < countGe a_top D :=
    (getElem_ge_iff_lt_countGe hf.1.2.2 (isValidSeq_length_pos hf.1) D).mp haD.ge
  have hbpos := isValidSeq_length_pos hf.2
  have hlast := layerW_ge_countGe_add_of_mem (isValidFam_shiftFam hn hm d S 0) hmem
    (h := D) (u := D) (v := 1) (by omega) hpos
    (by rw [ns_countGe_one_eq_length hf.2]; exact hbpos)
  rw [ns_countGe_one_eq_length hf.2] at hlast
  change countGe a_top D + b_top.length - 1 ≤ layerW (shiftFam n m d S 0) D at hlast
  rw [max_eq_left hbr2A] at hnoChit_min
  exact gap3_br2a_anchor_close hD hdeg hn hm hS hG hell hnu hIH hmem haD hb2 hW2 hnd hdisj
    hcomp hWtop_2e (by rw [← component_mass_eq_prefixMass hcomp]; exact Nat.le_add_right _ _) (mem_Icc.mp hhmin_I).1
    (by omega) hnoChit_min hWhmin_ge
end
end Erdos561
end Mod360
section Mod361
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
theorem mixed_split_double_credit {N D W : ℕ} (hD : 5 ≤ D) (hW : 2 ≤ W)
    {G : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))}
    (hfund : D * W ≤ 2 * prefixCredit G D Ks) (hcase : 7 ≤ D ∨ W = 2) :
    ∃ P Q, (Ks = P ++ Q ∨ Ks = Q ++ P) ∧
      W ≤ prefixCredit G D P ∧ 2 * W - 1 ≤ prefixCredit G D Q := by
  have htwoBlocks : 2 * W + D / 2 ≤ prefixCredit G D Ks + 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hD
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hW
    simp only [Nat.add_mul, Nat.mul_add] at hfund
    omega
  obtain ⟨P, Q, hPQ, hP, hcap⟩ := split_at_credit (fun K : Finset (Fin N) => (D - bdryDef G D K) / 2)
    (cap := D / 2) Ks (fun K _ => by omega) (W := W) (by omega)
    (by change W ≤ prefixCredit G D Ks; omega)
  change W ≤ prefixCredit G D P at hP
  change prefixCredit G D P < W + D / 2 at hcap
  have hcredits : prefixCredit G D Ks = prefixCredit G D P + prefixCredit G D Q := by
    simp [hPQ, prefixCredit]
  rcases hcase with h7 | rfl
  · have hricherBlock : 3 * W + D / 2 ≤ prefixCredit G D Ks + 2 := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h7
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hW
      simp only [Nat.add_mul, Nat.mul_add] at hfund
      omega
    exact ⟨P, Q, Or.inl hPQ, hP, by omega⟩
  · by_cases h3 : 3 ≤ prefixCredit G D Q
    · exact ⟨P, Q, Or.inl hPQ, hP, h3⟩
    · exact ⟨Q, P, Or.inr hPQ, by omega, by omega⟩
theorem mixed_wide_low_degree_close {N D c : ℕ} (hD : 5 ≤ D) (hDmax : D ≤ 6)
    {G : SimpleGraph (Fin N)} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a, b) ∈ shiftFam n m d S 0)
    (ha : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hlen : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X A : Finset (Fin N)}
    (hA : A ∈ Ks) (hmax : ∀ K ∈ Ks, K.card / 2 ≤ A.card / 2)
    (hedge : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        prefixCredit G D Ks + (delIntEdgesList G Ks).edgeSet.ncard)
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) (hi : c ∈ Icc 3 (D - 1)) :
    let F := shiftFam n m d S 0
    let row := layerW F
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let post := layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0)
    3 ≤ row (D + 1) → D * row (D + 1) ≤ 2 * prefixCredit G D Ks →
    (∀ h ∈ Icc 1 (c - 1), row h ≤ Δ + post h) → Δ + post c < row c → Δ + row (D + 1) ≤ row c →
    (Icc 1 D).filter (fun h => row h < Δ) ≠ {D} →
    targetLFam F ≤ G.edgeSet.ncard := by
  intro F row Δ post hW hE hlo htrap hwide hmulti
  by_contra hfail
  have hslack := gap3_bottom_slack hD hn hm hS hG hell ih hnd hd hlen hcomp heX hE
    (show 1 ≤ row (D + 1) by omega) hfail hA (Or.inl hW)
  change row D + A.card / 2 < Δ at hslack
  have hpay : row (D + 1) ≤ prefixCredit G D Ks := by
    have := Nat.mul_le_mul_right (row (D + 1)) (show 2 ≤ D by omega)
    omega
  apply hfail
  rcases (show D = 5 ∨ D = 6 by omega) with rfl | rfl
  · have h4 : row 4 < Δ := by
      by_contra! hhi
      apply hmulti
      ext i
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨_, h5⟩, hlt⟩
        by_contra! hne
        have hanti := layerW_antitone_h F (show i ≤ 4 by omega)
        change row 4 ≤ row i at hanti
        omega
      · rintro rfl
        exact ⟨by decide, by omega⟩
    have hc : c = 3 := by
      have := mem_Icc.mp hi
      by_contra! hne
      have hanti := layerW_antitone_h F (show 4 ≤ c by omega)
      change row c ≤ row 4 at hanti
      omega
    have hpos : 1 ≤ Δ := by omega
    apply gap3_single_trap_slack_close (by decide : 3 ≤ 5) hn hm hS hG hell ih hnd hd hcomp heX
      (h0 := c) (M := A.card / 2) hpos hpay (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) _ _ hslack.le
    · intro j hj hne
      by_cases hlow : j < c
      · exact hlo j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩)
      · have hanti := layerW_antitone_h F (show 4 ≤ j by omega)
        change row j ≤ row 4 at hanti
        change row j ≤ Δ + post j
        omega
    · obtain ⟨K, hK, _, hbnd⟩ := trapped_layer_gap_ub hn hm hS ⟨_, hab⟩ hnd
        (fun K hK => (hcomp K hK).hodd) (by omega : 1 ≤ c) htrap
      change row c + X.card + 1 ≤ Δ + K.card / 2 at hbnd
      have := hmax K hK
      change row c ≤ Δ + A.card / 2
      omega
  · exact gap3_six_layers hn hm hS hG hell ih hab ha hb hnd hd hcomp hmax hedge heX hi hlo htrap
      hwide hslack hmulti hpay
end Erdos561
end Mod361
section Mod362
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem mixed_rows_blue_right_long
    {N D d x₀ y : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b) (hm : IsValidSeq m)
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hy : y ≤ d) (hx₀y : x₀ < y)
    (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hb2 : 0 < countGe b 2)
    (ha' : IsValidSeq (n.drop y)) (hb' : IsValidSeq (m.drop (d - y)))
    (harr : Arrows G (starForestL a) (starForestL b))
    (harr' : Arrows G (starForestL (n.drop y)) (starForestL (m.drop (d - y))))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    (he : b.length ≤ excessSum a) : excessSum a + 1 < (n.drop y).length := by
  have ha'pos := isValidSeq_length_pos ha'
  have hbpos := isValidSeq_length_pos hb
  have hr : (n.drop y).length + (y - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at ha'pos
    omega
  have hb'len : (m.drop (d - y)).length = b.length + (y - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hbpos
    omega
  have hb'two : y - x₀ < countGe (m.drop (d - y)) 2 := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hb2
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  have e : countGe (m.drop (d - y)) 2 ≤ excessSum (m.drop (d - y)) := by
    simpa using mul_countGe_le_excessSum hb' (by decide : 2 ≤ 2)
  have hlen := w1_length_of_excess hD hdeg ha hb harr hnu he
  by_contra! hsmall
  have hnu' : matchingNum G ≤ (m.drop (d - y)).length + (n.drop y).length - 2 := by omega
  have hlen' := w1_length_of_excess hD hdeg hb' ha' (arrows_symm harr') hnu' (by omega)
  omega
theorem mixed_rows_exception_shape
    {N D d h : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hh : h ∈ Icc 3 D)
    (hexc : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) <
      layerW (shiftFam n m d S 0) h) :
    (∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        0 < countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h = (n.drop x).length + countGe (m.drop (d - x)) h - 1) ∨
    (∃ x₀ ∈ S, a = n.drop x₀ ∧ b = m.drop (d - x₀) ∧
        W1TransitionHeight n m d S x₀ h ∧ 4 ≤ h ∧ b.length < countGe a 2 ∧
        layerW (shiftFam n m d S 0) h < countGe a 2) := by
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hab := w1_matching_at_anchor hf (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have htop := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hhI := mem_Icc.mp hh
  have hapos := ns_countGe_antitone a hhI.2
  have hbpos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have excess := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hab
  have el := two_three_le_excess a
  obtain ⟨x₀, hx₀, hax, hbx, x, hx, u, v, hlt, hp', hu, hv, huv, hru, hbv, hw, hblue,
    hrlen, hcgu, hcap, hblen, hbcount⟩ :=
    chit_achiever_props hD hn hm hS hp haD hb2 hh hexc
  have hu2 : u ≤ 2 := by
    by_contra! h
    have := ns_countGe_antitone a (show 3 ≤ u by omega)
    omega
  have hlow := layerW_ge_countGe_add_of_mem hf hp' (h := h) (u := u) (v := v) (by omega) hru hbv
  change _ ≤ layerW (shiftFam n m d S 0) h at hlow
  by_cases hu1 : u = 1
  · subst u
    have hvh : v = h := by omega
    subst v
    rw [ns_countGe_one_eq_length (hf _ hp').1] at hw hlow
    exact Or.inl ⟨x, hx, hp', hbv, le_antisymm hw hlow⟩
  right
  have hueq : u = 2 := by omega
  subst u
  have hvh : v = h - 1 := by omega
  subst v
  have hcap' : layerW (shiftFam n m d S 0) h < countGe a 2 := by omega
  have ht : b.length < countGe a 2 := by omega
  refine ⟨x₀, hx₀, hax, hbx, ⟨⟨x, hx, hlt, hp', hbv, hru, le_antisymm hw hlow⟩, ?_⟩,
    by omega, ht, hcap'⟩
  intro y hy hlt' hp''
  by_contra! hbluePos
  have hlong := mixed_rows_blue_right_long ha hb hm hD hdeg (hS _ hy) hlt' hax hbx hbpos
    (hf _ hp'').1 (hf _ hp'').2 (hG _ hp) (hG _ hp'') hab (by omega)
  have hyu := ns_countGe_one_eq_length (hf _ hp'').1
  have hyp := isValidSeq_length_pos (hf _ hp'').1
  have he := layerW_ge_countGe_add_of_mem hf hp'' (h := h) (u := 1) (v := h) (by omega)
    (by rw [hyu]; exact hyp) (by omega)
  rw [hyu] at he
  change (n.drop y).length + countGe (m.drop (d - y)) h - 1 ≤ layerW (shiftFam n m d S 0) h at he
  omega
theorem mixed_rows_transition
    {N D d g x₀ : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hbig : b.length < countGe a 2) (hg : g ∈ Icc 4 D) (htr : W1TransitionHeight n m d S x₀ g) :
    let F := shiftFam n m d S 0
    ∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧
      2 * countGe a 2 < (n.drop x).length ∧
      0 < countGe (n.drop x) 2 ∧ 0 < countGe (m.drop (d - x)) (g - 1) ∧
      layerW F g = countGe (n.drop x) 2 + countGe (m.drop (d - x)) (g - 1) - 1 ∧
      (∀ h ∈ Icc 1 (g - 1), 0 < countGe (m.drop (d - x)) h ∧
        layerW F h = (n.drop x).length + countGe (m.drop (d - x)) h - 1) ∧
      (∀ h ∈ Icc (g + 1) D, countGe a h ≤ b.length ∧ countGe a (h - 1) ≤ b.length ∧
        layerW F h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1)) ∧
      (g < D → layerW F D ≤ b.length + layerW F (D + 1) - 1) := by
  intro F
  have val := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (val _ hp).1
  have hb : IsValidSeq b := (val _ hp).2
  have hlayers := shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2
  have hab := w1_matching_at_anchor val hlayers.1 hnu
  have htop := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hthree := ns_countGe_antitone a hD
  have hbpos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have eb := two_three_le_excess a
  have er := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hab
  obtain ⟨⟨x, hx, hlt, hpair, hq, hr, hwg⟩, hnone⟩ := htr
  have hlen3 := w1_red_length_three_counts hD hdeg ha hb (by omega) hbig (hG _ hp) hab
  have hl := w1_mixed_red_prefix_length hn hax hlt.le hr (by omega)
  have hgI := mem_Icc.mp hg
  have upper (h) (hi : h ∈ Icc (g + 1) D) :
      countGe a h ≤ b.length ∧ countGe a (h - 1) ≤ b.length ∧
      layerW F h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) := by
    have hh := mem_Icc.mp hi
    have hh3 := ns_countGe_antitone a (show 3 ≤ h by omega)
    have hpred := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
    refine ⟨by omega, by omega, ?_⟩
    by_contra! hfail
    obtain ⟨y₀, hy₀, hyax, hybx, y, hy, u, v, hylt, hyp, hu, hv, huv, hyu, hyv, hw, hblue,
      hrlen, hcgu, hcap, hblen, hbcount⟩ :=
      chit_achiever_props hD hn hm hS hp haD hb2 (h := h) (mem_Icc.mpr ⟨by omega, hh.2⟩) hfail
    change layerW F h ≤ _ at hcap
    have haDpos := ns_countGe_antitone a hh.2
    have hu2 : u ≤ 2 := by
      by_contra! hu3
      have := ns_countGe_antitone a (show 3 ≤ u by omega)
      omega
    have hy₀eq : y₀ = x₀ := by
      have hlen := congrArg List.length (hyax.symm.trans hax)
      have hpos := isValidSeq_length_pos ha
      rw [hax, List.length_drop] at hpos
      rw [List.length_drop, List.length_drop] at hlen
      omega
    subst y₀
    have hz := hnone y hy hylt hyp
    have hanti := ns_countGe_antitone (m.drop (d - y)) (show g ≤ v by omega)
    omega
  have last (hd : g < D) : layerW F D ≤ b.length + layerW F (D + 1) - 1 := by
    obtain ⟨_, hpred, H⟩ := upper D (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have htopWidth := hlayers.2.2.2
    change countGe a D + countGe b 2 - 1 ≤ layerW F (D + 1) at htopWidth
    omega
  refine ⟨x, hx, hlt, hpair, hl, hr, hq, hwg, ?_, upper, last⟩
  intro h hi
  have hh := mem_Icc.mp hi
  have hqh := hq.trans_le (ns_countGe_antitone _ hh.2)
  have hlpos := isValidSeq_length_pos (val _ hpair).1
  have hxD := hS _ hx
  have hx0D := hS _ hx₀
  have hb'pos := isValidSeq_length_pos hb
  have hlen : (n.drop x).length + (x - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    change 0 < (n.drop x).length at hlpos
    rw [List.length_drop] at hlpos
    omega
  have hb'len : (m.drop (d - x)).length = b.length + (x - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hb'pos
    omega
  have ht2 : countGe (m.drop (d - x)) 2 = countGe b 2 + (x - x₀) := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbpos ⊢
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  refine ⟨hqh, ?_⟩
  by_cases h1 : h = 1
  · subst h
    rw [ns_countGe_one_eq_length (val _ hpair).2]
    change layerW (shiftFam n m d S 0) 1 = _
    rw [hlayers.1]
    change a.length + b.length - 1 = (n.drop x).length + (m.drop (d - x)).length - 1
    omega
  by_cases h2 : h = 2
  · subst h
    change layerW (shiftFam n m d S 0) 2 = _
    rw [hlayers.2.1]
    omega
  have low := layerW_ge_countGe_add_of_mem val hpair (h := h) (u := 1) (v := h)
    (by omega) (by rw [ns_countGe_one_eq_length (val _ hpair).1]; exact hlpos) hqh
  rw [ns_countGe_one_eq_length (val _ hpair).1] at low
  refine le_antisymm ?_ low
  by_contra! hbad
  have h3 := ns_countGe_antitone a (show 3 ≤ h by omega)
  have hp2 := ns_countGe_antitone a (show 2 ≤ h - 1 by omega)
  have hcblen : countGe b 2 ≤ b.length := List.length_filter_le ..
  have hchit : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) <
      layerW F h := by omega
  obtain ⟨y, hy, hyp, hyb, hyw⟩ | ⟨y₀, hy₀, hay, hby, hytr, _, _, hyw⟩ :=
    mixed_rows_exception_shape hD hdeg hn hm hS hG hnu hp haD hb2
      (h := h) (mem_Icc.mpr ⟨by omega, by omega⟩) hchit
  · change layerW F h = _ at hyw
    have hyD := hS _ hy
    have hylen := isValidSeq_length_pos (val _ hyp).1
    change 0 < (n.drop y).length at hylen
    change 0 < (n.drop x).length at hlpos
    rw [List.length_drop] at hylen hlpos hyw hbad
    rw [ns_countGe_drop_antitone hm.2.2] at hyb hqh hyw hbad
    omega
  · change layerW F h < _ at hyw
    omega
end Erdos561
end Mod362
section Mod363
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem gap3_mixed_full_area {N D d : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {S : Finset ℕ} (hD : 3 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hg : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) {Δ : ℕ}
    (hΔ : (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card = Δ) (hpos : 0 < Δ)
    (harea : (∑ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h) +
        layerW (shiftFam n m d S 0) (D + 1) ≤
      D * Δ + prefixCredit G D Ks + ∑ h ∈ Icc 1 D,
        layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  apply multi_K_sum_drop_IH_close hD hn hm hS hg hell ih hnd hd (fun _ h => h) hc heX (by rwa [hΔ])
  rw [hΔ]
  have sum := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  rw [Finset.sum_Icc_succ_top (by omega)] at sum
  have post := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) D
  change _ ≤ D * Δ + prefixCredit G D Ks + _
  omega
theorem gap3_mixed_blue_tail {N D : ℕ} {G : SimpleGraph (Fin N)} {l z : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hl : IsValidSeq l) (hz : IsValidSeq z)
    (arr : Arrows G (starForestL l) (starForestL z))
    (hnu : matchingNum G ≤ z.length + l.length - 2)
    (A : Finset ℕ) (hc : ∀ h ∈ A, 3 ≤ h) : (∑ h ∈ A, countGe z h) ≤ l.length := by
  have h := w1_excess_after_twos hD hdeg hz hl (arrows_symm arr) hnu
  have hnot : 2 ∉ A := fun h => by
    have := hc 2 h
    omega
  have hsum : (∑ j ∈ insert 2 A, countGe z j) ≤ excessSum z := by
    simp_rw [countGe_eq_card_fin, card_filter]
    rw [Finset.sum_comm]
    apply sum_le_sum
    intro i _
    rw [← card_filter]
    have sub : (insert 2 A).filter (fun h => h ≤ z[i]) ⊆ Icc 2 z[i] := by
      intro j hj
      obtain ⟨hj, le⟩ := mem_filter.mp hj
      refine mem_Icc.mpr ⟨?_, le⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact Nat.le_trans (by decide : 2 ≤ 3) (hc j hj)
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  rw [sum_insert hnot] at hsum
  omega
theorem gap3_mixed_prefix_area {D c g p m Δ : ℕ} {W post q : ℕ → ℕ}
    (hc : 3 ≤ c) (hg : g ∈ Icc 1 D) (hpm : p + m ≤ Δ)
    (hsmall : W g ≤ 2 * m ∨ (g < D ∧ 2 * W g ≤ p))
    (hlow : ∀ h ∈ Icc 1 D, h < c → W h ≤ Δ + post h)
    (hpre : ∀ h ∈ Icc 1 D, c ≤ h → h < g → W h ≤ p + q h)
    (hhi : ∀ h ∈ Icc 1 D, g ≤ h → W h ≤ W g)
    (hq : ∀ A : Finset ℕ, (∀ h ∈ A, 3 ≤ h) → ∑ h ∈ A, q h ≤ p)
    (hmg : m ≤ p) :
    (∑ h ∈ Icc 1 D, W h) ≤ D * Δ + ∑ h ∈ Icc 1 D, post h := by
  let I := Icc 1 D
  let A := I.filter fun h => c ≤ h ∧ h < g ∧ Δ < W h
  let B := if W g ≤ 2 * m then {g} else ({g, D} : Finset ℕ)
  let bonus := Δ - W g
  have hg' := mem_Icc.mp hg
  have hgc : W g ≤ Δ := by rcases hsmall with hh | ⟨_, hh⟩ <;> omega
  have hrows (h) (hh : h ∈ I) :
      W h + (if h ∈ B then bonus else 0) ≤ Δ + post h + (if h ∈ A then W h - Δ else 0) := by
    by_cases hB : h ∈ B
    · have hge : g ≤ h := by
        by_cases hs : W g ≤ 2 * m
        · have heq : h = g := by simpa [B, hs] using hB
          omega
        · have hgd : h = g ∨ h = D := by simpa [B, hs] using hB
          omega
      have := hhi h hh hge
      simp only [if_pos hB, bonus]
      omega
    · rw [if_neg hB, Nat.add_zero]
      by_cases hA : h ∈ A
      · rw [if_pos hA]; omega
      · rw [if_neg hA, Nat.add_zero]
        by_cases hc' : h < c
        · exact hlow h hh hc'
        by_cases hg'' : g ≤ h
        · have := hhi h hh hg''; omega
        have : ¬ Δ < W h := fun hgt => hA (mem_filter.mpr ⟨hh, by omega, by omega, hgt⟩)
        omega
  have hA3 (h) (hh : h ∈ A) := (mem_filter.mp hh).2.1
  have hsum := hq A (fun h hh => hc.trans (hA3 h hh))
  have hcharge : (∑ h ∈ A, (W h - Δ)) ≤ B.card * bonus := by
    by_cases ha : A.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha]
    have per (h) (hh : h ∈ A) : (W h - Δ) + m ≤ q h := by
      obtain ⟨hi, h₁, h₂, h₃⟩ := mem_filter.mp hh
      have := hpre _ hi h₁ h₂
      omega
    have ht := sum_le_sum per
    rw [sum_add_distrib, sum_const, smul_eq_mul] at ht
    have hcard := Finset.card_pos.mpr ha
    have hcm := Nat.mul_le_mul_right m (show 1 ≤ A.card by omega)
    by_cases hs : W g ≤ 2 * m
    · simp [B, hs, bonus]; omega
    · obtain ⟨hlt, hp⟩ := hsmall.resolve_left hs
      simp [B, hs, hlt.ne, bonus]; omega
  have hBI : B ⊆ I := by
    intro j hj
    by_cases hs : W g ≤ 2 * m
    · have : j = g := by simpa [B, hs] using hj
      simpa [this, I] using hg
    · have hgd : j = g ∨ j = D := by simpa [B, hs] using hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hAI : A ⊆ I := filter_subset ..
  have total := sum_le_sum hrows
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at total
  have eqA : I.filter (· ∈ A) = A := by
    ext h
    exact mem_filter.trans ⟨And.right, fun hh => ⟨hAI hh, hh⟩⟩
  have eqB : I.filter (· ∈ B) = B := by
    ext h
    exact mem_filter.trans ⟨And.right, fun hh => ⟨hBI hh, hh⟩⟩
  rw [eqA, eqB] at total
  change (∑ h ∈ I, W h) ≤ D * Δ + ∑ h ∈ I, post h
  have cardI : I.card = D := by simp [I, Nat.card_Icc]
  rw [cardI] at total
  omega
end Erdos561
end Mod363
section Mod364
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private lemma mixed_fib_bound {D : ℕ} (hD : 6 ≤ D) : D + 1 < Nat.fib D := by
  induction D, hD using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hrec := @Nat.fib_add_two (n - 1)
    have hpos := Nat.fib_pos.mpr (show 0 < n - 1 by omega)
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hrec
    omega
theorem mixed_wide_top_close {N D d : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {S : Finset ℕ}
    (hD : 5 ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hfund : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * prefixCredit G D Ks)
    (hwidth : D - 1 ≤ layerW (shiftFam n m d S 0) (D + 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0) (D + 1)
  change D * W ≤ _ at hfund
  change D - 1 ≤ W at hwidth
  by_cases heq : D = 5
  · subst D
    apply extraction_close_of_fibonacci_budget (by decide : 3 ≤ 5) hn hm hS hG hell ih hnd hd hc heX
      (by change 1 ≤ W; omega) 3 (by decide) (Or.inr ?_)
    change W + 3 * 2 ≤ _; omega
  have h6 : 6 ≤ D := by omega
  have hdepth := mixed_fib_bound h6
  have har : W + (D - 3) * (D / 2) ≤ prefixCredit G D Ks := by
    have hbound := Nat.mul_le_mul_left (D - 3) (show 2 * (D / 2) ≤ D by omega)
    have hW := Nat.mul_le_mul_left (D - 2) hwidth
    have h2 : D - 2 + 2 = D := by omega
    have h3 : D - 3 + 3 = D := by omega
    have h1 : D - 1 + 1 = D := by omega
    nlinarith only [hW, hbound, hfund, congrArg (· * W) h2, congrArg (· * D) h3,
      congrArg ((D - 2) * ·) h1, congrArg (· * D) h2, h1, h2, h3]
  apply extraction_close_of_fibonacci_budget (by omega) hn hm hS hG hell ih hnd hd hc heX
    (by change 1 ≤ W; omega) (D - 3) ?_ (Or.inr har)
  rwa [show D - 3 + 3 = D by omega]
theorem mixed_secondary_le_length {N D : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hD : 5 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (harr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    (hred : 0 < countGe a D) (hb2 : countGe b 2 ≤ D - 2) {h : ℕ} (hh : 4 ≤ h) :
    countGe a (h - 1) + countGe b 2 - 1 ≤ b.length := by
  have ht := gap3_mixed_blue_tail (by omega : 3 ≤ D) hdeg hb ha (arrows_symm harr) hnu
    (insert 3 (Icc 4 D)) (by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · have := (mem_Icc.mp hi).1
        omega)
  rw [sum_insert (by simp)] at ht
  have hs : ∑ i ∈ Icc 4 D, 1 ≤ ∑ i ∈ Icc 4 D, countGe a i :=
    sum_le_sum fun i hi => hred.trans_le (ns_countGe_antitone _ (mem_Icc.mp hi).2)
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at hs
  have := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
  omega
theorem mixed_blue_width_invariant {d x y h : ℕ} {n m : List ℕ} (hm : IsValidSeq m)
    (hx : x ≤ d) (hy : y ≤ d) (hlx : 0 < (n.drop x).length) (hly : 0 < (n.drop y).length)
    (hqx : 0 < countGe (m.drop (d - x)) h) (hqy : 0 < countGe (m.drop (d - y)) h) :
    (n.drop x).length + countGe (m.drop (d - x)) h =
      (n.drop y).length + countGe (m.drop (d - y)) h := by
  rw [ns_countGe_drop_antitone hm.2.2] at hqx hqy ⊢
  rw [ns_countGe_drop_antitone hm.2.2, List.length_drop, List.length_drop]
  rw [List.length_drop] at hlx hly
  omega
theorem mixed_short_anchor_bound {N D d x₀ x c h Δ : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hx : x ∈ S) (hpair : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hc : 3 ≤ c) (hh : 4 ≤ h) (ht : 2 * b.length ≤ Δ)
    (hbig : Δ + countGe b 2 ≤ (n.drop x).length + countGe (m.drop (d - x)) c - 1)
    (hqx : 0 < countGe (m.drop (d - x)) c) :
    max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) ≤ (n.drop x).length := by
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hl : IsValidSeq (n.drop x) := (hf _ hpair).1
  have hz : IsValidSeq (m.drop (d - x)) := (hf _ hpair).2
  have hnuA := w1_matching_at_anchor hf (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have hr := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hnuA
  have hr3 := two_three_le_excess a
  have hq3 := two_three_le_excess (m.drop (d - x))
  have hca := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
  have hcz := ns_countGe_antitone (m.drop (d - x)) hc
  have hbc : countGe b c = 0 := by
    by_contra! hpos
    have := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) c).mpr (show 0 < countGe b c by omega)
    omega
  have hbpos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hxd := hS _ hx
  have hqδ : countGe (m.drop (d - x)) c ≤ x - x₀ := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbc
    rw [ns_countGe_drop_antitone hm.2.2] at hqx ⊢
    omega
  have hΔ2 : countGe (m.drop (d - x)) 2 = x - x₀ + countGe b 2 := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbpos ⊢
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  have hap := isValidSeq_length_pos hl
  have hbp := isValidSeq_length_pos hb
  have hs : (n.drop x).length + (x - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at hap
    omega
  have hlen : (m.drop (d - x)).length = b.length + (x - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hbp
    omega
  have hnuB : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
  have e := w1_excess_after_twos hD hdeg hz hl (arrows_symm (hG _ hpair)) hnuB
  have e' : excessSum (m.drop (d - x)) < (n.drop x).length := by
    by_contra! hle
    have := w1_length_of_excess hD hdeg hz hl (arrows_symm (hG _ hpair)) hnuB hle
    omega
  have hred4 := mul_countGe_le_excessSum ha (show 2 ≤ h by omega)
  have h3red := Nat.mul_le_mul_right (countGe a h) (show 3 ≤ h - 1 by omega)
  apply max_le
  · by_contra! hbad
    have := w1_length_of_excess hD hdeg ha hb (hG _ hp) hnuA (by omega)
    omega
  · omega
theorem gap3_mixed_half_endpoint_close {N D d c Δ : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ} (hD : 3 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (hab : (a, b) ∈ shiftFam n m d S 0) (haD : 0 < countGe a D)
    {Ks P : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdis : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hsub : P.Sublist Ks) (hne : P ≠ [])
    (hpay : layerW (shiftFam n m d S 0) (D + 1) ≤ prefixCredit G D P)
    (hhalf : 2 * prefixMass P ≤ Δ) (hwide : Δ ≤ layerW (shiftFam n m d S 0) c)
    (hcase : ∀ h ∈ Icc (c + 1) D,
      (∃ l z, (l, z) ∈ shiftFam n m d S 0 ∧ prefixMass P < l.length ∧ 0 < countGe z h ∧
        layerW (shiftFam n m d S 0) h ≤ l.length + countGe z h - 1) ∨
      (prefixMass P < b.length ∧ layerW (shiftFam n m d S 0) h ≤ countGe a h + b.length - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let w := prefixMass P
  let post := layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet P ∅)) 0)
  have val := isValidFam_shiftFam hn hm d S 0
  have nd := hnd.sublist hsub
  have co (K) (hK : K ∈ P) := hcomp K (hsub.subset hK)
  have wt : (P.map (fun K => (K.card - 1) / 2)).sum = w := component_mass_eq_prefixMass co
  have zero : 0 ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by simp, by simp⟩
  have full : w ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr
      ⟨P.toFinset, Subset.rfl, 0, by simp, by rw [List.sum_toFinset _ nd]; simp [w, prefixMass]⟩
  have transfer {l z : List ℕ} (hp : (l, z) ∈ F) {u v y h : ℕ}
      (hy : y ∈ achievableSet P (∅ : Finset (Fin N)))
      (hh : 1 ≤ h) (huv : h + 1 ≤ u + v) (hu : y < countGe l u) (hv : w - y < countGe z v) :
      countGe l u + countGe z v - 1 ≤ w + post h := by
    have hd := layerW_drop_of_achievable_k0 hn hm hS hp nd (fun K hK => (co K hK).hodd) hy
      hh huv hu (by simpa only [card_empty, Nat.add_zero, wt] using hv)
    simpa only [card_empty, Nat.add_zero, wt, post] using hd
  apply gap3_affordable_component_drop_close hD hn hm hS hG hell ih hnd hdis hcomp hsub hne hpay
  intro h hi
  change layerW F h ≤ w + post h
  have hh := mem_Icc.mp hi
  by_cases hlo : h ≤ c
  · have big := layerW_antitone_h F hlo
    change Δ ≤ layerW F c at hwide
    change 2 * w ≤ Δ at hhalf
    by_cases hzero : layerW F h = 0
    · omega
    obtain ⟨x, hx, u, v, hp, hu, hv, huv, hr, hb, hw⟩ :=
      layerW_achieved_pair_k0 hn hm hh.1 (by omega : 0 < layerW F h)
    change layerW F h ≤ _ at hw
    by_cases hp' : w < countGe (n.drop x) u
    · exact hw.trans (transfer hp full hh.1 huv.ge hp' (by omega))
    · exact hw.trans (transfer hp zero hh.1 huv.ge hr (by omega))
  rcases hcase h (mem_Icc.mpr ⟨by omega, hh.2⟩) with ⟨l, z, hp, hl, hz, hw⟩ | ⟨ht, hw⟩
  · have he := ns_countGe_one_eq_length (val _ hp).1
    change countGe l 1 = l.length at he
    have hd := transfer hp full hh.1 (u := 1) (v := h) (by omega) (by rwa [he]) (by omega)
    rw [he] at hd
    exact hw.trans hd
  · have he := ns_countGe_one_eq_length (val _ hab).2
    change countGe b 1 = b.length at he
    have hr := ns_countGe_antitone a hh.2
    have hd := transfer hab zero hh.1 (u := h) (v := 1) (by omega) (by omega)
      (by rw [he]; simpa only [Nat.sub_zero] using ht)
    rw [he] at hd
    exact hw.trans hd
theorem mixed_pure_trap_red_le {N D c : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) {l z : List ℕ}
    (hwit : (l, z) ∈ shiftFam n m d S 0) {Ks : List (Finset (Fin N))}
    (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)} (hc : 1 ≤ c)
    (hq : 0 < countGe z c) (hw : layerW (shiftFam n m d S 0) c ≤ l.length + countGe z c - 1) :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) c <
      layerW (shiftFam n m d S 0) c → l.length ≤ Δ := by
  intro Δ htrap
  have hmasses : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum :=
    congrArg List.sum (List.map_congr_left fun K hK => by
      obtain ⟨j, hj⟩ := (hcomp K hK).hodd
      omega)
  have hfull : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks.toFinset, Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hmasses]⟩
  have hl : IsValidSeq l := (isValidFam_shiftFam hn hm d S 0 _ hwit).1
  by_contra! hlong
  have hdrop := layerW_drop_of_achievable_k0 hn hm hS hwit hnd (fun K hK => (hcomp K hK).hodd)
    hfull (h := c) (u := 1) (v := c) hc (by omega)
    (by rw [ns_countGe_one_eq_length hl]; exact hlong) (by change Δ - Δ < countGe z c; omega)
  rw [ns_countGe_one_eq_length hl] at hdrop
  change l.length + countGe z c - 1 ≤
    Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) c at hdrop
  omega
end Erdos561
end Mod364
section Mod365
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
theorem mixed_pair_matching {N D d : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    {x₀ y : ℕ} (hx₀ : x₀ ∈ S) (hy : y ∈ S)
    (ha : a = n.drop x₀) (hb : b = m.drop (d - x₀))
    (hmemy : (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0) :
    matchingNum G ≤ (m.drop (d - y)).length + (n.drop y).length - 2 := by
  have val := isValidFam_shiftFam hn hm d S 0
  have h := w1_matching_at_anchor val (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have hap := isValidSeq_length_pos (val _ hp).1
  have hbp := isValidSeq_length_pos (val _ hp).2
  have hly := isValidSeq_length_pos (val _ hmemy).1
  have hry := isValidSeq_length_pos (val _ hmemy).2
  change 0 < a.length at hap
  change 0 < b.length at hbp
  change 0 < (n.drop y).length at hly
  change 0 < (m.drop (d - y)).length at hry
  change matchingNum G ≤ a.length + b.length - 2 at h
  rw [ha, hb, List.length_drop, List.length_drop] at h
  rw [ha, List.length_drop] at hap
  rw [hb, List.length_drop] at hbp
  rw [List.length_drop] at hly hry
  rw [List.length_drop, List.length_drop]
  have := hS y hy
  have := hS x₀ hx₀
  omega
theorem mixed_pure_forces_long {N D d c Δ : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ i, G.degree i ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hp : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hp' : (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0)
    (hnu : matchingNum G ≤ (m.drop (d - y)).length + (n.drop y).length - 2)
    (hc : 3 ≤ c) (hcx : 0 < countGe (m.drop (d - x)) c)
    (hcy : 0 < countGe (m.drop (d - y)) c)
    (hbig : Δ < (n.drop x).length + countGe (m.drop (d - x)) c) :
    Δ < 2 * (n.drop y).length := by
  have val := isValidFam_shiftFam hn hm d S 0
  have htail := gap3_mixed_blue_tail hD hdeg (val _ hp').1 (val _ hp').2 (hG _ hp') hnu {c}
    (by simpa using hc)
  simp only [Finset.sum_singleton] at htail
  have hwidth := mixed_blue_width_invariant hm (hS _ hx) (hS _ hy)
    (isValidSeq_length_pos (val _ hp).1) (isValidSeq_length_pos (val _ hp').1) hcx hcy
  change countGe (m.drop (d - y)) c ≤ (n.drop y).length at htail
  omega
theorem mixed_pure_CPW_sum {N D c Δ m : ℕ} {G : SimpleGraph (Fin N)} {l z : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hl : IsValidSeq l) (hz : IsValidSeq z)
    (harr : Arrows G (starForestL l) (starForestL z))
    (hnu : matchingNum G ≤ z.length + l.length - 2)
    (hc : 3 ≤ c) (hcd : c ≤ D - 1) (hfloor : m + l.length ≤ Δ)
    (R : ℕ → ℕ) (hR : ∀ h ∈ Icc c (D - 1), R h ≤ l.length + countGe z h - 1)
    (hpos : Δ < R c) :
    m + (∑ h ∈ (Icc c (D - 1)).filter (fun h => Δ < R h), (R h - Δ)) ≤ l.length := by
  let I := (Icc c (D - 1)).filter (fun h => Δ < R h)
  have hcI : c ∈ I := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hcd⟩, hpos⟩
  have each (h) (hi : h ∈ I) : (if h = c then m else 0) + (R h - Δ) ≤ countGe z h := by
    have hf := mem_filter.mp hi
    have ub := hR h hf.1
    split <;> omega
  have hs := sum_le_sum each
  simp only [sum_add_distrib, sum_ite_eq', hcI, if_true] at hs
  have htail := gap3_mixed_blue_tail hD hdeg hl hz harr hnu I
    (fun h hi => hc.trans (mem_Icc.mp (mem_filter.mp hi).1).1)
  change m + (∑ h ∈ I, (R h - Δ)) ≤ l.length
  omega
theorem mixed_pure_block_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {P : List (Finset (Fin N))} (nd : P.Nodup) (hd : P.Pairwise Disjoint)
    (comp : ∀ K ∈ P, OddDegDComp G D K)
    {w : ℕ} (wt : (P.map (fun K => (K.card - 1) / 2)).sum = w) (wpos : 0 < w)
    {l z : List ℕ} (pair : (l, z) ∈ shiftFam n m d S 0) (hsmall : w < l.length)
    (hlo : ∀ h ∈ Icc 1 (D - 1), 0 < countGe z h ∧
      layerW (shiftFam n m d S 0) h ≤ l.length + countGe z h - 1)
    (htop : layerW (shiftFam n m d S 0) D + layerW (shiftFam n m d S 0) (D + 1) ≤
      w + prefixCredit G D P) : targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let F' := shiftFam n m (d + w) (finsetAdd S (achievableSet P ∅)) 0
  apply multi_K_sum_drop_IH_close hD hn hm hS hG hell ih nd hd (fun _ h => h)
    comp (X := ∅) (by simp [deleteVertsEdges_empty]) (by simpa [wt])
  simp only [card_empty, add_zero, wt]
  have hwt : (P.map (fun K => K.card / 2)).sum = w := by
    convert wt using 1
    congr 1
    exact List.map_congr_left fun K hK => by
      have := oddDegDComp_card_eq (comp K hK)
      omega
  have hfull : w ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr ⟨P.toFinset, Subset.rfl, 0, by simp, by rw [List.sum_toFinset _ nd, hwt]; omega⟩
  have hl := (isValidFam_shiftFam hn hm d S 0 _ pair).1
  have per (h) (hi : h ∈ Icc 1 (D - 1)) : layerW F h ≤ w + layerW F' h := by
    obtain ⟨hp, hw⟩ := hlo h hi
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS pair nd (fun K hK => (comp K hK).hodd)
      hfull (mem_Icc.mp hi).1 (u := 1) (v := h) (by omega) (by rwa [ns_countGe_one_eq_length hl])
      (by simp only [card_empty, add_zero, wt, Nat.sub_self]; omega)
    rw [ns_countGe_one_eq_length hl] at hdrop
    exact hw.trans (by simpa only [card_empty, add_zero, wt, F'] using hdrop)
  have hs := sum_le_sum per
  rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, show D - 1 + 1 - 1 = D - 1 by omega] at hs
  have post := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d + w) (finsetAdd S (achievableSet P ∅)) 0) (D - 1)
  change (∑ h ∈ Icc 1 (D - 1), layerW F' h) ≤ targetLFam F' at post
  have hh := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  rw [sum_Icc_succ_top (by omega), show D = (D - 1) + 1 by omega, sum_Icc_succ_top (by omega)] at hh
  change targetLFam F = (∑ h ∈ Icc 1 (D - 1), layerW F h) + layerW F ((D - 1) + 1) + layerW F ((D - 1) + 1 + 1) at hh
  rw [show D - 1 + 1 = D by omega] at hh
  change layerW F D + layerW F (D + 1) ≤ w + prefixCredit G D P at htop
  change targetLFam F ≤ D * w + prefixCredit G D P + targetLFam F'
  have he : D * w = (D - 1) * w + w := by rw [← Nat.succ_mul, show (D - 1).succ = D by omega]
  omega
theorem mixed_pure_extends_down
    {N D d c Δ x₀ x : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hx : x ∈ S) (hpair : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hc : 3 ≤ c) (hcd : c ≤ D) (ht : 2 * b.length ≤ Δ)
    (hshort : (n.drop x).length ≤ Δ)
    (hq : 0 < countGe (m.drop (d - x)) c)
    (hbig : Δ + layerW (shiftFam n m d S 0) (D + 1) ≤
      (n.drop x).length + countGe (m.drop (d - x)) c - 1) :
    ∀ h ∈ Icc 1 c, 0 < countGe (m.drop (d - x)) h ∧
      layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
  have val := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (val _ hp).1
  have hb : IsValidSeq b := (val _ hp).2
  have hlayers := shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2
  have hnuA := w1_matching_at_anchor val hlayers.1 hnu
  have htop := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hbpos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have htopW := hlayers.2.2.2
  change countGe a D + countGe b 2 - 1 ≤ layerW (shiftFam n m d S 0) (D + 1) at htopW
  have h3 := two_three_le_excess a
  have era := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hnuA
  have hbzero : countGe b c = 0 := by
    by_contra! hpos
    have := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) c).mpr (by omega)
    omega
  have hxd := hS x hx
  have hx₀d := hS x₀ hx₀
  have hlt : x₀ < x := by
    have H := hq
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbzero
    rw [ns_countGe_drop_antitone hm.2.2] at H
    omega
  have hlen : countGe a 2 ≤ (n.drop x).length := by
    by_cases hs : b.length ≤ countGe a 2
    · have hred : countGe a 2 ≤ excessSum a := by
        simpa using mul_countGe_le_excessSum ha (by decide : 2 ≤ 2)
      have hlong := mixed_rows_blue_right_long ha hb hm hD hdeg hxd hlt hax hbx hbpos
        (val _ hpair).1 (val _ hpair).2 (hG _ hp) (hG _ hpair) hnuA (hs.trans hred)
      omega
    · have hnuX := mixed_pair_matching hD hn hm hS hnu hp haD hb2 hx₀ hx hax hbx hpair
      have H := mixed_pure_forces_long hD hdeg hn hm hS hG hx hx hpair hpair hnuX hc hq hq
        (Δ := Δ) (by omega)
      omega
  have hxpos := isValidSeq_length_pos (val _ hpair).1
  change 0 < (n.drop x).length at hxpos
  have hb'pos := isValidSeq_length_pos hb
  have haLen : (n.drop x).length + (x - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at hxpos
    omega
  have hbLen : (m.drop (d - x)).length = b.length + (x - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hb'pos
    omega
  have htwo : countGe (m.drop (d - x)) 2 = countGe b 2 + (x - x₀) := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbpos ⊢
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  intro h hi
  have hh := mem_Icc.mp hi
  have hqh := hq.trans_le (ns_countGe_antitone _ hh.2)
  refine ⟨hqh, ?_⟩
  by_cases h1 : h = 1
  · subst h
    rw [ns_countGe_one_eq_length (val _ hpair).2, hlayers.1]
    change a.length + b.length - 1 ≤ (n.drop x).length + (m.drop (d - x)).length - 1
    omega
  by_cases h2 : h = 2
  · subst h
    rw [hlayers.2.1]
    by_cases hr : b.length ≤ countGe a 2
    · have hred : countGe a 2 ≤ excessSum a := by
        simpa using mul_countGe_le_excessSum ha (by decide : 2 ≤ 2)
      have H := w1_length_of_excess hD hdeg ha hb (hG _ hp) hnuA (by omega)
      omega
    · have H := ns_countGe_antitone (m.drop (d - x)) (show 2 ≤ c by omega)
      omega
  have h3r := ns_countGe_antitone a (show 3 ≤ h by omega)
  have h2r := ns_countGe_antitone a (show 2 ≤ h - 1 by omega)
  have hblue := ns_countGe_antitone (m.drop (d - x)) hh.2
  by_contra! hbad
  have hexc : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) <
      layerW (shiftFam n m d S 0) h := by omega
  rcases mixed_rows_exception_shape hD hdeg hn hm hS hG hnu hp haD hb2
      (mem_Icc.mpr ⟨by omega, by omega⟩) hexc with hwit | htransition
  · obtain ⟨y, hy, hpy, hqy, hw⟩ := hwit
    have hwidth := mixed_blue_width_invariant hm hxd (hS _ hy) hxpos
      (isValidSeq_length_pos (val _ hpy).1) hqh hqy
    omega
  ·
    omega
theorem mixed_pure_terminal_close
    {N D d c Δ x₀ x e : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hx : x ∈ S) (hpair : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    {B : List (Finset (Fin N))} (hnd : B.Nodup) (hdis : B.Pairwise Disjoint)
    (hcomp : ∀ K ∈ B, OddDegDComp G D K)
    (hc : 3 ≤ c) (hcd : c ≤ D - 1) (hshort : (n.drop x).length ≤ Δ)
    (ht : b.length ≤ prefixMass B) (hfloor : b.length + prefixMass B ≤ Δ) :
    let R := layerW (shiftFam n m d S 0)
    let W := R (D + 1)
    Δ + W ≤ R c →
    (∀ h ∈ Icc c (D - 1), 0 < countGe (m.drop (d - x)) h ∧
      R h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1) →
    2 * W - 1 ≤ prefixCredit G D B → R D ≤ b.length + W - 1 → 2 * W ≤ e →
    Δ + e + 1 ≤ (∑ h ∈ (Icc c (D - 1)).filter (fun h => Δ < R h), (R h - Δ)) + R D + W →
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  intro R W hbig hcommon hcredit hterminal hfund hfail
  have val := isValidFam_shiftFam hn hm d S 0
  have htop := (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).2.2.2
  change countGe a D + countGe b 2 - 1 ≤ W at htop
  have ha : IsValidSeq a := (val _ hp).1
  have hb : IsValidSeq b := (val _ hp).2
  have hDpos := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have h2pos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hW : 0 < W := by omega
  have hbpos := isValidSeq_length_pos hb
  obtain ⟨hqc, hrowc⟩ := hcommon c (mem_Icc.mpr ⟨le_rfl, hcd⟩)
  by_cases hfits : prefixMass B < (n.drop x).length
  · have lower := mixed_pure_extends_down hD hdeg hn hm hS hG hnu hp haD hb2 hx₀ hax hbx hx hpair
        hc (by omega : c ≤ D) (by omega : 2 * b.length ≤ Δ) hshort hqc (hbig.trans hrowc)
    have hmass : (B.map (fun K => (K.card - 1) / 2)).sum = prefixMass B :=
      congrArg List.sum (List.map_congr_left fun K hK => by
        have := oddDegDComp_card_eq (hcomp K hK)
        omega)
    apply mixed_pure_block_close hD hn hm hS hG hell ih hnd hdis hcomp hmass (by omega)
      hpair hfits
    · intro h hi
      have hh := mem_Icc.mp hi
      by_cases hle : h ≤ c
      · exact lower h (mem_Icc.mpr ⟨hh.1, hle⟩)
      · exact hcommon h (mem_Icc.mpr ⟨by omega, hh.2⟩)
    · change R D + W ≤ prefixMass B + prefixCredit G D B
      omega
  · have hnuX := mixed_pair_matching hD hn hm hS hnu hp haD hb2 hx₀ hx hax hbx hpair
    have hs := mixed_pure_CPW_sum hD hdeg (val _ hpair).1 (val _ hpair).2 (hG _ hpair)
      hnuX hc hcd (by omega : b.length + (n.drop x).length ≤ Δ)
      R (fun h hi => (hcommon h hi).2) (by omega)
    change b.length + (∑ h ∈ (Icc c (D - 1)).filter (fun h => Δ < R h), (R h - Δ)) ≤ (n.drop x).length at hs
    omega
end Erdos561
end Mod365
section Mod366
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
theorem mixed_blue_sum_and_last_red {c D k Δ a : ℕ} (hc : 3 ≤ c)
    (row q : ℕ → ℕ)
    (hcost : k + ∑ h ∈ Icc c (D - 2), q h ≤ Δ)
    (hmax : ∀ h ∈ Icc c (D - 2), Δ < row h → row h - Δ ≤ q h ∧ row h - Δ ≤ k)
    (hred : (D - 3) * a ≤ Δ) (hD : 5 ≤ D) :
    (∑ h ∈ Icc c (D - 2), (row h - Δ)) + a ≤ Δ := by
  let I := Icc c (D - 2)
  have hterm (h) (hi : h ∈ I) : row h - Δ ≤ q h ∧ row h - Δ ≤ k := by
    by_cases hh : Δ < row h
    · exact hmax h hi hh
    · omega
  have hs := sum_le_sum (fun h hi => (hterm h hi).1)
  have hk := sum_le_sum (fun h hi => (hterm h hi).2)
  change (∑ h ∈ I, (row h - Δ)) ≤ ∑ h ∈ I, k at hk
  rw [sum_const, smul_eq_mul] at hk
  change k + ∑ h ∈ I, q h ≤ Δ at hcost
  change (∑ h ∈ I, (row h - Δ)) + a ≤ Δ
  by_cases hka : a ≤ k
  · omega
  · have hcard : I.card + 1 ≤ D - 3 := by
      rw [show I.card = (D - 2) + 1 - c from Nat.card_Icc ..]
      omega
    have hprod := Nat.mul_le_mul hcard (show a ≤ a by rfl)
    have hprod' := Nat.mul_le_mul_left I.card (show k ≤ a by omega)
    rw [Nat.add_mul, one_mul] at hprod
    omega
theorem mixed_two_terminal_rows_close {N D c : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) (hc : 3 ≤ c) (hcd : c ≤ D - 1) :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F := shiftFam n m d S 0
    let R := layerW F
    let P := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    0 < Δ → (∀ h ∈ Icc 1 (c - 1), R h ≤ Δ + layerW P h) →
    (∑ h ∈ Icc c (D - 2), (R h - Δ)) + R (D - 1) + R D + R (D + 1) ≤
      2 * Δ + prefixCredit G D Ks →
    targetLFam F ≤ G.edgeSet.ncard := by
  intro Δ F R P pos hlo hterm
  apply multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell ih hnd hd (fun _ h => h)
    hcomp heX pos
  change targetLFam F ≤ D * Δ + prefixCredit G D Ks + targetLFam P
  let I := Icc 1 (D - 2)
  let J := Icc c (D - 2)
  have per (h) (hi : h ∈ I) :
      R h ≤ Δ + layerW P h + (if h ∈ J then R h - Δ else 0) := by
    by_cases hh : h ∈ J
    · rw [if_pos hh]; omega
    · rw [if_neg hh, add_zero]
      apply hlo h
      have := mem_Icc.mp hi
      change h ∉ Icc c (D - 2) at hh
      simp only [mem_Icc] at hh
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hs := sum_le_sum per
  have hJ : J ⊆ I := by
    intro h hh
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hh
    exact mem_Icc.mpr ⟨by omega, hhi⟩
  have hfilter : I.filter (fun x => x ∈ J) = J := (filter_mem_eq_inter ..).trans (inter_eq_right.mpr hJ)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, hfilter] at hs
  have hcard : I.card = D - 2 := by dsimp only [I]; rw [Nat.card_Icc]; omega
  rw [hcard] at hs
  have hpost := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) (D - 2)
  change (∑ h ∈ I, layerW P h) ≤ targetLFam P at hpost
  have hsum := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  have h₁ : Icc 1 (D + 1) = insert (D + 1) (insert D (insert (D - 1) I)) := by
    ext h; simp only [mem_Icc, mem_insert, I]; omega
  rw [h₁, sum_insert (by simp [I]; omega), sum_insert (by simp [I]; omega),
    sum_insert (by simp [I]; omega)] at hsum
  change targetLFam F = R (D + 1) + (R D + (R (D - 1) + ∑ h ∈ I, R h)) at hsum
  change (∑ h ∈ J, (R h - Δ)) + _ + _ + _ ≤ _ at hterm
  have htotal : D * Δ = (D - 2) * Δ + 2 * Δ := by
    rw [← Nat.add_mul, show D - 2 + 2 = D by omega]
  omega
private lemma mixed_tail_sum_le_excess {z : List ℕ} (hz : IsValidSeq z) {J : Finset ℕ} {D : ℕ}
    (hD : 2 ≤ D) (hJ : J ⊆ Icc 3 D) : countGe z 2 + ∑ h ∈ J, countGe z h ≤ excessSum z := by
  let M := max D z.sum
  have ht := sum_countGe_eq_excessSum_add_len hz (D := M) (fun i =>
    (List.le_sum_of_mem (List.getElem_mem (l := z) i.isLt)).trans (le_max_right ..))
  have hsub : insert 1 (insert 2 J) ⊆ Icc 1 M := by
    intro h hi
    have := le_max_left D z.sum
    change D ≤ M at this
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    have := mem_Icc.mp (hJ hi)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have h1 : 1 ∉ J := fun h => by have := (mem_Icc.mp (hJ h)).1; omega
  have h2 : 2 ∉ J := fun h => by have := (mem_Icc.mp (hJ h)).1; omega
  have hs := Finset.sum_le_sum_of_subset hsub (f := countGe z)
  rw [sum_insert (by simp [h1]), sum_insert h2, ns_countGe_one_eq_length hz, ht] at hs
  omega
theorem mixed_small_anchor_two_terminal_close {N D c : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    {a b : List ℕ} (hab : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) (hc : 3 ≤ c) (hcd : c ≤ D - 2) :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F := shiftFam n m d S 0
    let R := layerW F
    let P := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    2 * b.length ≤ Δ → Δ + layerW P c < R c →
    (∀ h ∈ Icc 1 (c - 1), R h ≤ Δ + layerW P h) →
    (∀ h ∈ Icc c (D - 2), Δ < R h → ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
      0 < countGe (m.drop (d - x)) h ∧ R h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1) →
    R (D - 1) + R D + R (D + 1) ≤ Δ + countGe a (D - 1) + prefixCredit G D Ks →
    targetLFam F ≤ G.edgeSet.ncard := by
  intro Δ F R P ht htrap hlo hblue hterm
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hab).1
  have hb : IsValidSeq b := (hf _ hab).2
  have hbpos := isValidSeq_length_pos hb
  have hnuAnchor := w1_matching_at_anchor hf
    (shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hab haD hb2).1 hnu
  apply mixed_two_terminal_rows_close hD hn hm hS hG hell ih hnd hd hcomp heX hc (by omega)
    (by change 0 < Δ; omega) hlo
  change (∑ h ∈ Icc c (D - 2), (R h - Δ)) + R (D - 1) + R D + R (D + 1) ≤ 2 * Δ + prefixCredit G D Ks
  let V := S.filter (fun x => (n.drop x, m.drop (d - x)) ∈ F)
  obtain ⟨y, hy, hyp, hqy, hyc⟩ := hblue c (mem_Icc.mpr ⟨le_rfl, hcd⟩) (by omega)
  have hyV : y ∈ V := mem_filter.mpr ⟨hy, hyp⟩
  let x := V.max' ⟨y, hyV⟩
  have hx := mem_filter.mp (V.max'_mem ⟨y, hyV⟩)
  have hxd := hS _ hx.1
  have hl := (hf _ hx.2).1
  have hz := (hf _ hx.2).2
  let p := (n.drop x).length
  let z := m.drop (d - x)
  have hp0 : 0 < p := isValidSeq_length_pos hl
  have hmax (j h : ℕ) (hj : j ∈ S) (hjp : (n.drop j, m.drop (d - j)) ∈ F)
      (hq : 0 < countGe (m.drop (d - j)) h) :
      0 < countGe z h ∧ (n.drop j).length + countGe (m.drop (d - j)) h = p + countGe z h := by
    have hjV : j ∈ V := mem_filter.mpr ⟨hj, hjp⟩
    have hjle : j ≤ x := le_max' _ j hjV
    have hjd := hS _ hj
    dsimp only [p, z] at hp0 ⊢
    rw [List.length_drop] at hp0
    rw [ns_countGe_drop_antitone hm.2.2] at hq
    simp only [List.length_drop, ns_countGe_drop_antitone hm.2.2]
    omega
  have hwitness := hmax y c hy hyp hqy
  have hg : R c ≤ p + countGe z c - 1 := by omega
  have hpΔ : p ≤ Δ := mixed_pure_trap_red_le hn hm hS hx.2 hnd hcomp (X := X)
    (by omega : 1 ≤ c) hwitness.1 hg htrap
  obtain ⟨_, x₀, hx₀, v₀, hv₀, hax, hbx⟩ := mem_shiftFam_iff.mp hab
  have hvzero : v₀ = 0 := by omega
  subst v₀
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hax
  rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hbx
  change a = n.drop x₀ at hax
  change b = m.drop (d - x₀) at hbx
  let k := x - x₀
  have hanchorZero (h) (hh : 3 ≤ h) : countGe b h = 0 := by
    by_contra! hpos
    have := (getElem_ge_iff_lt_countGe hb.2.2 hbpos h).mpr (show 0 < countGe b h by omega)
    omega
  have hcountLeShift (h) (hh : 3 ≤ h) : countGe z h ≤ k := by
    have h0 := hanchorZero h hh
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at h0
    dsimp only [z, k]
    rw [ns_countGe_drop_antitone hm.2.2]
    have := hS x₀ hx₀
    omega
  have hxc : x₀ < x := by
    have := hcountLeShift c hc
    dsimp only [k] at this
    omega
  have hb20 : 0 < countGe b 2 := (getElem_ge_iff_lt_countGe hb.2.2 hbpos 2).mp hb2.ge
  have hshiftLeTwos : k ≤ countGe z 2 := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hb20
    dsimp only [k, z]
    rw [ns_countGe_drop_antitone hm.2.2]
    have := hS _ hx₀
    omega
  have hredLength : p + k = a.length := by
    dsimp only [p, k] at hp0 ⊢
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at hp0
    omega
  have hblueLength : z.length = b.length + k := by
    dsimp only [k, z]
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hbpos
    omega
  have hnuShift : matchingNum G ≤ z.length + (n.drop x).length - 2 := by
    change _ ≤ z.length + p - 2
    omega
  have hqex := two_three_le_excess z
  have hqle3 := ns_countGe_antitone z hc
  have hblueExcess : excessSum z < p := by
    by_contra! hlarge
    have hlong := w1_length_of_excess (by omega) hdeg hz hl (arrows_symm (hG _ hx.2)) hnuShift hlarge
    change 2 * excessSum z + 2 ≤ z.length at hlong
    omega
  have hJ : Icc c (D - 2) ⊆ Icc 3 D := fun j hj =>
    mem_Icc.mpr ⟨hc.trans (mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (Nat.sub_le ..)⟩
  have hblueTail := mixed_tail_sum_le_excess (z := z) hz (by omega : 2 ≤ D) hJ
  have hex := w1_excess_after_twos (by omega) hdeg ha hb (hG _ hab) hnuAnchor
  have htail := mixed_tail_sum_le_excess (z := a) ha (by omega : 2 ≤ D) (J := Icc 3 (D - 1)) (by
    intro i hi; exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.sub_le ..)⟩)
  have hred : (D - 3) * countGe a (D - 1) ≤ Δ := by
    have lo := Finset.sum_le_sum (s := Icc 3 (D - 1)) (f := fun _ => countGe a (D - 1))
      (fun h hi => ns_countGe_antitone a (mem_Icc.mp hi).2)
    simp only [sum_const, smul_eq_mul, Nat.card_Icc] at lo
    rw [show D - 1 + 1 - 3 = D - 3 by omega] at lo
    omega
  have htotalDebt := mixed_blue_sum_and_last_red (Δ := Δ) (D := D) (k := k) (a := countGe a (D - 1)) hc R (countGe z)
    (by omega) (fun h hi hh => by
      obtain ⟨j, hj, hjp, hjpos, hbound⟩ := hblue h hi hh
      have := hmax j h hj hjp hjpos
      have := hcountLeShift h (hc.trans (mem_Icc.mp hi).1)
      omega) hred hD
  omega
end Erdos561
end Mod366
section Mod367
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
private theorem mixed_rows_area
    {N D d g : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0))) (hg : g ∈ Icc 1 D)
    {C : List (Finset (Fin N))} (hnd : C.Nodup) (hdis : C.Pairwise Disjoint)
    (hc : ∀ K ∈ C, OddDegDComp G D K) {w : ℕ}
    (hw : (C.map (fun K => (K.card - 1) / 2)).sum = w) (hwp : 0 < w)
    (cost : ℕ → ℕ) (bonus : ℕ)
    (hpaid : layerW (shiftFam n m d S 0) (D + 1) + (∑ h ∈ Icc 1 D, cost h) ≤ prefixCredit G D C)
    (hrows : ∀ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h + (if h = D then bonus else 0) ≤
      w + layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet C ∅)) 0) h +
      cost h + (if h = g then bonus else 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  apply gap3_mixed_full_area hD hn hm hS hG hell ih hnd hdis hc (X := ∅)
    (by simp [deleteVertsEdges_empty]) (by simpa using hw) hwp
  have hi := Finset.sum_le_sum hrows
  have hDmem : D ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, le_rfl⟩
  simp only [sum_add_distrib, Finset.sum_ite_eq', hg, if_true,
    hDmem, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hi
  omega
private theorem mixed_list_credit_le_mass {N D : ℕ} {G : SimpleGraph (Fin N)}
    {C : List (Finset (Fin N))} (hc : ∀ K ∈ C, OddDegDComp G D K) :
    prefixCredit G D C ≤ prefixMass C := by
  induction C with
  | nil => simp [prefixCredit, prefixMass]
  | cons K C ih =>
    have hrem := ih (fun L hL => hc L (by simp [hL]))
    have hb := oddDegDComp_two_mul_w_ge_D (hc K (by simp))
    change (D - bdryDef G D K) / 2 + prefixCredit G D C ≤ K.card / 2 + prefixMass C
    omega
theorem mixed_transition_blocks_close {N D d g : ℕ} {G : SimpleGraph (Fin N)} {n m a b l z : List ℕ}
    {S : Finset ℕ} (hD : 5 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0))) (hg : g ∈ Icc 4 D)
    (hanchor : (a, b) ∈ shiftFam n m d S 0) (hpair : (l, z) ∈ shiftFam n m d S 0)
    (haD : 0 < countGe a D) (hb₂ : 0 < countGe b 2)
    (htop : countGe a D + countGe b 2 - 1 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hlen : 2 * countGe a 2 < l.length)
    (hupper : layerW (shiftFam n m d S 0) g < countGe a 2)
    (hp : 0 < countGe l 2) (hq : 0 < countGe z (g - 1))
    (hmid : layerW (shiftFam n m d S 0) g = countGe l 2 + countGe z (g - 1) - 1)
    (hlo : ∀ h ∈ Icc 1 (g - 1), 0 < countGe z h ∧
      layerW (shiftFam n m d S 0) h = l.length + countGe z h - 1)
    (hhi : ∀ h ∈ Icc (g + 1) D, countGe a h ≤ b.length ∧ countGe a (h - 1) ≤ b.length ∧
        layerW (shiftFam n m d S 0) h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1))
    (hlast : g < D → layerW (shiftFam n m d S 0) D ≤ b.length + layerW (shiftFam n m d S 0) (D + 1) - 1)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdis : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hfund : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * prefixCredit G D Ks)
    (hsec : ∀ h, 4 ≤ h → countGe a (h - 1) + countGe b 2 - 1 ≤ b.length)
    (heavy : ∀ w v, w + v = prefixMass Ks → layerW (shiftFam n m d S 0) (D + 1) ≤ w → w ≤ v →
      l.length ≤ v → (layerW (shiftFam n m d S 0) g ≤ 2 * w ∨ g < D) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0)
  let top := W (D + 1)
  let post := fun (C : List (Finset (Fin N))) (w h : ℕ) =>
    layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet C ∅)) 0) h
  let Goal := targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard
  change Goal
  change W g < countGe a 2 at hupper
  change W g = _ at hmid
  change 2 ≤ top at hW
  change _ ≤ top at htop
  have hgI := mem_Icc.mp hg
  have hg' := mem_Icc.mpr (show 1 ≤ g ∧ g ≤ D by omega)
  have hv := isValidFam_shiftFam hn hm d S 0
  have t₁ := ns_countGe_one_eq_length (hv _ hanchor).2
  have l₁ := ns_countGe_one_eq_length (hv _ hpair).1
  change countGe b 1 = b.length at t₁
  change countGe l 1 = l.length at l₁
  have b₂le : countGe b 2 ≤ b.length := List.length_filter_le ..
  let wt (C : List (Finset (Fin N))) := (C.map (fun K => (K.card - 1) / 2)).sum
  have mass {C : List (Finset (Fin N))} (hc : ∀ K ∈ C, OddDegDComp G D K) :
      wt C = prefixMass C := component_mass_eq_prefixMass hc
  have transfer {C : List (Finset (Fin N))} {w y h u j}
      (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J) (hw : wt C = w)
      (hy : y ∈ achievableSet C ∅) {r s : List ℕ} (hr : (r, s) ∈ shiftFam n m d S 0)
      (hh : 1 ≤ h) (hu : h + 1 ≤ u + j) (hrp : y < countGe r u) (hbp : w - y < countGe s j) :
      countGe r u + countGe s j - 1 ≤ w + post C w h := by
    have hd := layerW_drop_of_achievable_k0 hn hm hS hr nd (fun J hj => (co J hj).hodd)
      hy hh hu hrp (by simpa only [card_empty, Nat.add_zero, ← hw, wt] using hbp)
    change _ ≤ ((C.map _).sum + (∅ : Finset (Fin N)).card) + _ at hd
    simpa only [card_empty, Nat.add_zero, ← hw, wt, post] using hd
  have zero (C : List (Finset (Fin N))) : 0 ∈ achievableSet C ∅ :=
    mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by simp, by simp⟩
  have full {C : List (Finset (Fin N))} (h : C.Nodup) : prefixMass C ∈ achievableSet C ∅ :=
    mem_achievableSet_iff.mpr
      ⟨C.toFinset, Subset.rfl, 0, by simp, by rw [List.sum_toFinset _ h]; simp [prefixMass]⟩
  have low {C : List (Finset (Fin N))} (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J)
      (hl : prefixMass C < l.length) {h : ℕ} (hi : h ∈ Icc 1 (g - 1)) :
      W h ≤ prefixMass C + post C (prefixMass C) h := by
    obtain ⟨hz, he⟩ := hlo h hi
    have hd := transfer nd co (mass co) (full nd) hpair (mem_Icc.mp hi).1 (u := 1) (j := h)
      (by omega) (by omega) (by omega)
    rw [l₁] at hd
    exact he.le.trans hd
  have mid {C : List (Finset (Fin N))} (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J)
      {y : ℕ} (hy : y ∈ achievableSet C ∅) (hr : y < countGe l 2) (hb : prefixMass C - y < countGe z (g - 1)) :
      W g ≤ prefixMass C + post C (prefixMass C) g :=
    hmid.le.trans (transfer nd co (mass co) hy hpair (by omega) (by omega) hr hb)
  have choose (P Q : List (Finset (Fin N))) (heq : Ks.Perm (P ++ Q))
      (hpC : top ≤ prefixCredit G D P) (hqC : top ≤ prefixCredit G D Q)
      (hord : prefixMass P ≤ prefixMass Q) : Goal := by
    let w := prefixMass P
    let v := prefixMass Q
    let T := P ++ Q
    have nT : T.Nodup := heq.nodup_iff.mp hnd
    have dT : T.Pairwise Disjoint :=
      (heq.pairwise_iff (fun {_ _} h => Disjoint.symm h)).mp hdis
    have subP : P.Sublist T := List.sublist_append_left ..
    have subQ : Q.Sublist T := List.sublist_append_right ..
    have cT (K) (hk : K ∈ T) := hcomp K (heq.mem_iff.mpr hk)
    have cP (K) (hk : K ∈ P) := cT K (subP.subset hk)
    have cQ (K) (hk : K ∈ Q) := cT K (subQ.subset hk)
    have nP := nT.sublist subP
    have nQ := nT.sublist subQ
    have dP := dT.sublist subP
    have dQ := dT.sublist subQ
    have hwpos := mixed_list_credit_le_mass cP
    have hvpos := mixed_list_credit_le_mass cQ
    change _ ≤ w at hwpos
    change _ ≤ v at hvpos
    change w ≤ v at hord
    have sumMass : prefixMass T = w + v := by simp [T, w, v, prefixMass]
    have total : w + v = prefixMass Ks := sumMass.symm.trans ((heq.map (fun K => K.card / 2)).sum_eq.symm)
    have harea {C : List (Finset (Fin N))} (nd : C.Nodup) (dis : C.Pairwise Disjoint)
        (co : ∀ K ∈ C, OddDegDComp G D K) {s : ℕ} (hs : prefixMass C = s) (hpos : 0 < s)
        (cost : ℕ → ℕ) (bonus : ℕ) (paid : top + (∑ h ∈ Icc 1 D, cost h) ≤ prefixCredit G D C)
        (hrows : ∀ h ∈ Icc 1 D, W h + (if h = D then bonus else 0) ≤
          s + post C s h + cost h + (if h = g then bonus else 0)) : Goal :=
      mixed_rows_area (by omega) hn hm hS hG hell ih hg' nd dis co ((mass co).trans hs)
        hpos cost bonus paid hrows
    have basic {C : List (Finset (Fin N))} (nd : C.Nodup) (dis : C.Pairwise Disjoint)
        (co : ∀ K ∈ C, OddDegDComp G D K) (hc : top ≤ prefixCredit G D C)
        (hl : prefixMass C < l.length) (hmass : W g ≤ prefixMass C) : Goal := by
      apply harea nd dis co rfl (by omega : 0 < prefixMass C) (fun _ => 0) 0 (by simpa using hc)
      simp only [ite_self, Nat.add_zero]
      intro h hi
      by_cases hlow : h < g
      · exact low nd co hl (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by omega⟩)
      · have ha : W h ≤ W g := layerW_antitone_h _ (by omega)
        omega
    have fullC : prefixCredit G D T = prefixCredit G D P + prefixCredit G D Q := by simp [T, prefixCredit]
    by_cases hlight : 2 * w ≤ W g ∧ (w < b.length ∨ g = D)
    · apply harea nP dP cP (s := w) rfl (by omega) (fun _ => 0) 0 (by simpa using hpC)
      simp only [ite_self, Nat.add_zero]
      intro h hi
      have hh := mem_Icc.mp hi
      rcases lt_trichotomy h g with hlow | rfl | hhigh
      · have hl := low nP cP (by change w < _; omega) (mem_Icc.mpr ⟨hh.1, by omega⟩)
        omega
      · by_cases hp' : w < countGe l 2
        · have hx := mid nP cP (full nP) hp' (by omega)
          omega
        · have hx := mid nP cP (zero P) hp (by change w - 0 < _; omega)
          omega
      · obtain ⟨_, _, hu⟩ := hhi h (mem_Icc.mpr ⟨by omega, hh.2⟩)
        change W h ≤ _ at hu
        have hn := ns_countGe_antitone a hh.2
        have htrans := transfer nP cP (mass cP) (zero P) hanchor hh.1 (u := h) (j := 1)
          (by omega) (by omega) (by change w - 0 < _; omega)
        rw [t₁] at htrans
        change _ ≤ w + post P w h at htrans
        have hsecondary := hsec h (by omega)
        omega
    by_cases hheavy : l.length ≤ v
    · apply heavy w v total (show top ≤ w by omega) hord hheavy
      change W g ≤ 2 * w ∨ g < D
      omega
    by_cases hqbig : W g ≤ v
    · exact basic nQ dQ cQ (by omega) (by omega) hqbig
    have htl : prefixMass T < l.length := by omega
    by_cases hboth : W g ≤ w + v
    · exact basic nT dT cT (by omega) htl (by omega)
    have ht : b.length ≤ w := by omega
    have hgd : g < D := by omega
    let cost := fun h : ℕ => if h = D then top else 0
    have hDm : D ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsum : ∑ h ∈ Icc 1 D, cost h = top := by simp [cost, hDm]
    apply harea nT dT cT sumMass (by omega) cost v (by omega)
    intro h hi
    have hh := mem_Icc.mp hi
    rcases lt_trichotomy h g with hlo' | heq | hhi'
    · rw [if_neg (by omega : h ≠ D), if_neg hlo'.ne]
      have hlow := low nT cT htl (mem_Icc.mpr ⟨hh.1, by omega⟩)
      rw [sumMass] at hlow
      omega
    · subst h
      rw [if_neg (by omega : g ≠ D), if_pos rfl]
      have hy : w ∈ achievableSet T ∅ := mem_achievableSet_iff.mpr
        ⟨P.toFinset, fun K hk => List.mem_toFinset.mpr (subP.subset (List.mem_toFinset.mp hk)),
          0, by simp, by rw [List.sum_toFinset _ nP]; simp [w, prefixMass]⟩
      by_cases hfull : w + v < countGe l 2
      · have hm := mid nT cT (full nT) (by omega) (by omega)
        rw [sumMass] at hm
        omega
      by_cases hzero : w + v < countGe z (g - 1)
      · have hm := mid nT cT (zero T) hp (by omega)
        rw [sumMass] at hm
        omega
      by_cases hpart : w < countGe l 2 ∧ v < countGe z (g - 1)
      · have hm := mid nT cT hy hpart.1 (by omega)
        rw [sumMass] at hm
        omega
      omega
    · rw [if_neg hhi'.ne']
      by_cases hend : h = D
      · subst h
        rw [if_pos rfl]
        have hbound := hlast hgd
        change W D ≤ b.length + top - 1 at hbound
        have ec : cost D = top := if_pos rfl
        omega
      · rw [if_neg hend]
        obtain ⟨hu, hv, hs⟩ := hhi h (mem_Icc.mpr ⟨by omega, hh.2⟩)
        change W h ≤ _ at hs
        omega
  have enough : 2 * top + D / 2 ≤ prefixCredit G D Ks + 1 := by
    change D * top ≤ 2 * prefixCredit G D Ks at hfund
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hD
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hW
    rw [ha, hb] at hfund ⊢
    simp only [Nat.add_mul, Nat.mul_add] at hfund
    omega
  obtain ⟨P, Q, hPQ, hP, hcap⟩ := split_at_credit (fun K : Finset (Fin N) => (D - bdryDef G D K) / 2)
    (cap := D / 2) Ks (fun _ _ => by omega) (W := top) (by omega)
    (by change _ ≤ prefixCredit G D Ks; omega)
  change top ≤ prefixCredit G D P at hP
  change prefixCredit G D P < top + D / 2 at hcap
  have es : prefixCredit G D Ks = prefixCredit G D P + prefixCredit G D Q := by simp [hPQ, prefixCredit]
  have hQ : top ≤ prefixCredit G D Q := by omega
  rcases le_total (prefixMass P) (prefixMass Q) with l | l
  · exact choose P Q (hPQ ▸ List.Perm.refl _) hP hQ l
  · exact choose Q P (hPQ ▸ List.perm_append_comm) hQ hP l
theorem gap3_mixed_transition_close {N D d g x₀ c Δ : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ} (hD : 5 ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdis : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hfund : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * prefixCredit G D Ks)
    {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hΔ : (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card = Δ) (hc : 3 ≤ c)
    (hlow : ∀ h ∈ Icc 1 (c - 1), layerW (shiftFam n m d S 0) h ≤ Δ +
      layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) h)
    (hsec : ∀ h, 4 ≤ h → countGe a (h - 1) + countGe b 2 - 1 ≤ b.length)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hg : g ∈ Icc 4 D) (hbig : b.length < countGe a 2)
    (hupper : layerW (shiftFam n m d S 0) g < countGe a 2)
    (htr : W1TransitionHeight n m d S x₀ g) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  have hd3 : 3 ≤ D := by omega
  obtain ⟨x, hx, hlt, hpair, hlen, hr, hb, hwg, hlo, hhi, hlast⟩ :=
    mixed_rows_transition hd3 hdeg hn hm hS hG hnu hp haD hb2 hx₀ hax hbx hbig hg htr
  have val := isValidFam_shiftFam hn hm d S 0
  have hDpos :=
    (getElem_ge_iff_lt_countGe (val _ hp).1.2.2 (isValidSeq_length_pos (val _ hp).1) D).mp haD.ge
  have h₂pos :=
    (getElem_ge_iff_lt_countGe (val _ hp).2.2.2 (isValidSeq_length_pos (val _ hp).2) 2).mp hb2.ge
  have hlayers := shiftFam_layerW_upper_k0 hd3 hn hm hS hp haD hb2
  have hgI := mem_Icc.mp hg
  apply mixed_transition_blocks_close hD hn hm hS hG hell ih hg hp hpair hDpos h₂pos
    hlayers.2.2.2 hW hlen hupper hr hb hwg hlo hhi hlast hnd hdis hcomp hfund hsec
  intro w v hsum hwp hwv hheavy hsmall
  have mass := component_mass_eq_prefixMass hcomp
  have hbnd : (n.drop x).length + min w (n.drop x).length ≤ Δ := by omega
  have hpos : 0 < Δ := by omega
  apply gap3_mixed_full_area hd3 hn hm hS hG hell ih hnd hdis hcomp heX hΔ hpos
  have hnuA := w1_matching_at_anchor val hlayers.1 hnu
  have h₁ := (hlo 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).2
  rw [ns_countGe_one_eq_length (val _ hpair).2] at h₁
  rw [hlayers.1] at h₁
  change a.length + b.length - 1 = (n.drop x).length + (m.drop (d - x)).length - 1 at h₁
  have hla := isValidSeq_length_pos (val _ hpair).1
  have hlb := isValidSeq_length_pos (val _ hpair).2
  change 0 < (n.drop x).length at hla
  change 0 < (m.drop (d - x)).length at hlb
  have hnuX : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
  have hcon := gap3_mixed_prefix_area (W := layerW F)
    (post := layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0))
    (q := countGe (m.drop (d - x))) hc (mem_Icc.mpr ⟨by omega, hgI.2⟩) hbnd
    (show layerW F g ≤ 2 * min w (n.drop x).length ∨
      g < D ∧ 2 * layerW F g ≤ (n.drop x).length by
      change layerW F g < _ at hupper
      change layerW F g ≤ _ ∨ _ at hsmall
      omega)
    (fun h hh hlt => hlow h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1, by omega⟩))
    (fun h hh _ hlt => ((hlo h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1, by omega⟩)).2.le.trans (Nat.sub_le ..)))
    (fun _ _ hle => layerW_antitone_h F hle)
    (gap3_mixed_blue_tail hd3 hdeg (val _ hpair).1 (val _ hpair).2 (hG _ hpair) hnuX)
    (min_le_right ..)
  change D * layerW F (D + 1) ≤ 2 * prefixCredit G D Ks at hfund
  have h2 := Nat.mul_le_mul_right (layerW F (D + 1)) (by omega : 2 ≤ D)
  change (∑ h ∈ Icc 1 D, layerW F h) + layerW F (D + 1) ≤ _
  omega
end Erdos561
end Mod367
section Mod368
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma chit_d5_hmin_chit_mixed_close {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hhmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h_min <
      layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) h_min)
    (hChit_min : max (countGe a_top h_min + b_top.length - 1)
      (countGe a_top (h_min - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) h_min)
    {Us : ℕ → Finset (Fin N)}
    (hUtop : Us D = ∅)
    (hUmono : ∀ v ∈ Finset.Icc 2 (D - 1), Us (v + 1) ⊆ Us v)
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    (hUe_raw : ∀ h₀ ∈ Finset.Icc 2 (D - 1),
      (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h₀)).edgeSet.ncard ≤
        (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hUe_Flow : ∀ h₀ ∈ Finset.Icc 2 (D - 1),
      (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
        (∑ h ∈ Finset.Icc 1 D,
          (layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) h - (Us h₀).card)) ≤
        (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hnot_close : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) + 1 ≤
      (∑ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
        (layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))) +
      layerW (shiftFam n m d S 0) D + layerW (shiftFam n m d S 0) (D + 1))
    (hA_lb : (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) + X.card + 2 ≤
      (∑ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
        (layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))) +
      layerW (shiftFam n m d S 0) (D + 1))
    (hnot_u1 : ¬ ∀ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
      layerW (shiftFam n m d S 0) h + 1 ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card ∨
      ∃ x ∈ S, ∃ W_blue : ℕ,
        (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 ∧
        K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h ∧
        K_max.card / 2 ≤ W_blue ∧
        (h + 1) * countGe (m.drop (d - x)) h ≤ 4 * W_blue + 2 * D - 2 ∧
        layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
          (Us h).card + (countGe (m.drop (d - x)) h - 1 - W_blue))
    (hJmulti : (Finset.Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≠ {D}) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  clear hEr hHdeg hnuK hUtop hUmono hUdeg hUe_raw hUe_Flow hA_lb hnot_u1
  let F := shiftFam n m d S 0
  let R := layerW F
  let W := R (D + 1)
  let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  let c := h_min
  change 2 ≤ W at hW2
  change D * W ≤ 2 * prefixCredit G D Ks at hWtop_2e
  change c ∈ Icc 3 (D - 1) at hhmin_I
  have hc := mem_Icc.mp hhmin_I
  change Δ + W ≤ R c at hWhmin_ge
  change max (countGe a_top c + b_top.length - 1) (countGe a_top (c - 1) + countGe b_top 2 - 1) < R c at hChit_min
  have val := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a_top := (val _ hmem).1
  have hb : IsValidSeq b_top := (val _ hmem).2
  have hred : 0 < countGe a_top D := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hblue : 0 < countGe b_top 2 := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hD3 : 3 ≤ D := by clear * - hD; omega
  have layers := shiftFam_layerW_upper_k0 hD3 hn hm hS hmem haD hb2
  have htop := layers.2.2.2
  change countGe a_top D + countGe b_top 2 - 1 ≤ W at htop
  by_cases hwide : D - 1 ≤ W
  · exact mixed_wide_top_close hD hn hm hS hG hell hIH hnd hdisj hcomp he_X hWtop_2e hwide
  have hsec (h : ℕ) (hh : 4 ≤ h) : countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ b_top.length :=
    mixed_secondary_le_length hD hdeg ha hb (hG _ hmem)
      (w1_matching_at_anchor val layers.1 hnu) hred (by clear * - htop hred hwide; omega) hh
  by_cases hsplit : 7 ≤ D ∨ W = 2
  swap
  · exact mixed_wide_low_degree_close hD (by clear * - hsplit; omega) hn hm hS hG hell hIH hmem haD hb2
      hnd hdisj hK2 hcomp hKm hKmax he_del he_X hhmin_I (by change 3 ≤ W; clear * - hsplit hW2; omega) hWtop_2e
      hlo_drop hhmin_lt hWhmin_ge hJmulti
  by_contra hfail
  have pure (h) (hi : h ∈ Icc 3 D)
      (hex : max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) < R h) :
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧ 0 < countGe (m.drop (d - x)) h ∧
        R h = (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
    obtain hy | ⟨x₀, hx₀, hax, hbx, htr, h4, hlarge, hwidth⟩ :=
      mixed_rows_exception_shape hD3 hdeg hn hm hS hG hnu hmem haD hb2 hi hex
    · exact hy
    exact (hfail (gap3_mixed_transition_close hD hdeg hn hm hS hG hell hnu hIH hmem haD hb2 hW2
      hnd hdisj hcomp hWtop_2e he_X (Δ := Δ) rfl hc.1 hlo_drop hsec hx₀ hax hbx
      (mem_Icc.mpr ⟨h4, (mem_Icc.mp hi).2⟩) hlarge hwidth htr)).elim
  obtain ⟨y, hy, hyp, hyc, hywidth⟩ := pure c (mem_Icc.mpr ⟨hc.1, by clear * - hc; omega⟩) hChit_min
  obtain ⟨_, x₀, hx₀, k, hk, hax, hbx⟩ := mem_shiftFam_iff.mp hmem
  have hk0 : k = 0 := by clear * - hk; omega
  subst k
  rw [dropSeqIter_zero (fun i hi => hn.2.1 i (List.mem_of_mem_drop hi))] at hax
  rw [Nat.sub_zero, dropSeqIter_zero (fun i hi => hm.2.1 i (List.mem_of_mem_drop hi))] at hbx
  have hblueC {x : ℕ} (hx : x ∈ S) (hp : (n.drop x, m.drop (d - x)) ∈ F)
      (hq : 0 < countGe (m.drop (d - x)) c) :
      R c = (n.drop x).length + countGe (m.drop (d - x)) c - 1 := by
    rw [hywidth, mixed_blue_width_invariant hm (hS _ hy) (hS _ hx)
      (isValidSeq_length_pos (val _ hyp).1) (isValidSeq_length_pos (val _ hp).1) hyc hq]
  have hlong {x : ℕ} (hx : x ∈ S) (hp : (n.drop x, m.drop (d - x)) ∈ F)
      (hq : 0 < countGe (m.drop (d - x)) c) : Δ < 2 * (n.drop x).length := by
    have hmxy := mixed_pair_matching hD3 hn hm hS hnu hmem haD hb2 hx₀ hx hax hbx hp
    exact mixed_pure_forces_long hD3 hdeg hn hm hS hG hy hx hyp hp hmxy hc.1 hyc hq (by clear * - hywidth hWhmin_ge hW2; omega)
  obtain ⟨P, Q, hPQ, hcreditP, hcreditQ⟩ := mixed_split_double_credit hD hW2 hWtop_2e hsplit
  have hsP : P.Sublist Ks := by
    rcases hPQ with he | he
    · rw [he]; exact List.sublist_append_left ..
    · rw [he]; exact List.sublist_append_right ..
  have hsQ : Q.Sublist Ks := by
    rcases hPQ with he | he
    · rw [he]; exact List.sublist_append_right ..
    · rw [he]; exact List.sublist_append_left ..
  have hweights : (Ks.map (fun K => (K.card - 1) / 2)).sum = prefixMass Ks :=
    congrArg List.sum (List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hmasses : prefixMass P + prefixMass Q + X.card = Δ := by
    dsimp only [Δ]; rw [hweights]; rcases hPQ with he | he <;> simp [he, prefixMass, add_comm]
  obtain ⟨B, hB, hcredit, hlight⟩ : ∃ B : List (Finset (Fin N)), B.Sublist Ks ∧
      W ≤ prefixCredit G D B ∧ prefixMass B = min (prefixMass P) (prefixMass Q) := by
    rcases le_total (prefixMass P) (prefixMass Q) with h | h
    · exact ⟨P, hsP, hcreditP, (min_eq_left h).symm⟩
    · exact ⟨Q, hsQ, by clear * - hcreditQ hW2; omega, (min_eq_right h).symm⟩
  have hne : B ≠ [] := by intro hn; simp [hn, prefixCredit] at hcredit; clear * - hcredit hW2; omega
  have hhalf : 2 * prefixMass B ≤ Δ := by clear * - hlight hmasses; omega
  have hhclose := gap3_mixed_half_endpoint_close hD3 hn hm hS hG hell hIH hmem hred
    hnd hdisj hcomp hB hne hcredit hhalf (show Δ ≤ R c by clear * - hWhmin_ge; omega)
  by_cases ht : prefixMass B < b_top.length
  · apply hfail
    apply hhclose
    intro h hi
    have hgt : c < h := (mem_Icc.mp hi).1
    have hhi := mem_Icc.mp hi
    by_cases he : max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) < R h
    · obtain ⟨x, hx, hp, hq, hw⟩ := pure h (mem_Icc.mpr ⟨by clear * - hgt hc; omega, hhi.2⟩) he
      have hl := hlong hx hp (hq.trans_le (ns_countGe_antitone _ hgt.le))
      exact Or.inl ⟨_, _, hp, by clear * - hhalf hl; omega, hq, hw.le⟩
    · right
      have hsecond := hsec h (by clear * - hc hgt; omega)
      have hpositive := hred.trans_le (ns_countGe_antitone _ hhi.2)
      exact ⟨ht, by change R h ≤ countGe a_top h + b_top.length - 1; clear * - he hpositive hsecond; omega⟩
  have htΔ : 2 * b_top.length ≤ Δ := by clear * - hhalf ht; omega
  let anchor (h : ℕ) : ℕ := max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1)
  have common {x j : ℕ} (hx : x ∈ S) (hp : (n.drop x, m.drop (d - x)) ∈ F)
      (hqj : 0 < countGe (m.drop (d - x)) j) (hjd : j ≤ D) :
      ∀ h ∈ Icc c j, 0 < countGe (m.drop (d - x)) h ∧
        R h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
    intro h hi
    obtain ⟨hch, hhj⟩ := mem_Icc.mp hi
    have hq := hqj.trans_le (ns_countGe_antitone _ hhj)
    have hqc := hq.trans_le (ns_countGe_antitone _ hch)
    have hw := hblueC hx hp hqc
    refine ⟨hq, ?_⟩
    by_cases heq : h = c
    · simpa [heq] using hw.le
    obtain hbound | hbad := le_or_gt (R h) (anchor h)
    · have he := mixed_short_anchor_bound hD3 hdeg hn hm hS hG hnu hmem haD hb2
        hax hbx hx hp hc.1 (h := h) (by clear * - hch heq hc; omega) htΔ (by clear * - htop hred hw hWhmin_ge; omega) hqc
      change anchor h ≤ (n.drop x).length at he
      clear * - hbound he hq
      omega
    · obtain ⟨x', hx', hp', hq', hw'⟩ := pure h (mem_Icc.mpr ⟨by clear * - hch hc; omega, hhj.trans hjd⟩) hbad
      rw [hw', mixed_blue_width_invariant hm (hS _ hx') (hS _ hx)
        (isValidSeq_length_pos (val _ hp').1) (isValidSeq_length_pos (val _ hp).1) hq' hq]
  have hcredit2 : 2 * W ≤ prefixCredit G D Ks := by
    have hmult := Nat.mul_le_mul_right W (show 4 ≤ D by clear * - hD; omega)
    clear * - hmult hWtop_2e
    omega
  by_cases hDanchor : R D ≤ anchor D
  swap
  · obtain ⟨x, hx, hp, hq, hw⟩ := pure D (mem_Icc.mpr ⟨hD3, le_rfl⟩) (lt_of_not_ge hDanchor)
    have hl := hlong hx hp (hq.trans_le (ns_countGe_antitone _ (show c ≤ D by clear * - hc; omega)))
    apply hfail
    apply hhclose
    intro h hi
    have hgt : c < h := (mem_Icc.mp hi).1
    obtain ⟨hq, hw⟩ := common hx hp hq le_rfl h (mem_Icc.mpr ⟨hgt.le, (mem_Icc.mp hi).2⟩)
    exact Or.inl ⟨_, _, hp, by clear * - hhalf hl; omega, hq, hw⟩
  have hlast : R D ≤ b_top.length + W - 1 := by
    dsimp only [anchor] at hDanchor
    have hs := hsec D (by clear * - hD; omega)
    clear * - hs htop hblue hDanchor hW2
    omega
  by_cases hpen : R (D - 1) ≤ anchor (D - 1)
  swap
  · obtain ⟨x, hx, hp, hq, hw⟩ := pure (D - 1) (mem_Icc.mpr ⟨by clear * - hD; omega, Nat.sub_le _ _⟩) (lt_of_not_ge hpen)
    have hrows := common hx hp hq (Nat.sub_le _ _)
    obtain ⟨hqc, hwc⟩ := hrows c (mem_Icc.mpr ⟨le_rfl, hc.2⟩)
    have hshort := mixed_pure_trap_red_le hn hm hS hp hnd hcomp (X := X) (by clear * - hc; omega : 1 ≤ c) hqc hwc hhmin_lt
    apply hfail
    apply mixed_pure_terminal_close hD3 hdeg hn hm hS hG hell hnu hIH hmem haD hb2
      hx₀ hax hbx hx hp (hnd.sublist hsQ) (hdisj.sublist hsQ) (fun K hK => hcomp K (hsQ.subset hK))
      hc.1 hc.2 hshort (by clear * - ht hlight; omega) (by change b_top.length + prefixMass Q ≤ Δ; clear * - ht hlight hmasses; omega)
      hWhmin_ge hrows hcreditQ hlast hcredit2
    exact (Nat.add_le_add_right (Nat.le_add_right (Δ + prefixCredit G D Ks) _) 1).trans hnot_close
  have hcd : c ≤ D - 2 := by
    by_contra! hn
    apply hJmulti
    ext h
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨_, hh⟩, hlo⟩
      change R h < Δ at hlo
      by_contra! hne
      have hanti := layerW_antitone_h F (show h ≤ c by clear * - hn hne hh; omega)
      change R c ≤ R h at hanti
      clear * - hanti hlo hWhmin_ge
      omega
    · intro heq
      subst h
      change (1 ≤ D ∧ D ≤ D) ∧ R D < Δ
      change R D + X.card + 1 ≤ Δ at hWD_bd
      clear * - hD hWD_bd
      omega
  apply hfail
  apply mixed_small_anchor_two_terminal_close hD hdeg hn hm hS hG hell hIH hnu hmem haD hb2
    hnd hdisj hcomp he_X hc.1 hcd htΔ hhmin_lt hlo_drop
  · intro h hi hbig
    change Δ < R h at hbig
    have hi' := mem_Icc.mp hi
    have hexc : anchor h < R h := by
      by_cases heq : h = c
      · simpa [heq, anchor] using hChit_min
      have hs := hsec h (by clear * - hc hi' heq; omega)
      have ha3 := ns_countGe_antitone a_top (show 3 ≤ h by clear * - hc hi'; omega)
      have ht3 := gap3_mixed_blue_tail hD3 hdeg hb ha (arrows_symm (hG _ hmem))
        (w1_matching_at_anchor val layers.1 hnu) {3} (by simp)
      simp at ht3
      dsimp only [anchor]; clear * - ht3 ha3 hs htΔ hbig; omega
    obtain ⟨x, hx, hp, hq, hw⟩ := pure h (mem_Icc.mpr ⟨by clear * - hc hi'; omega, by clear * - hi'; omega⟩) hexc
    exact ⟨x, hx, hp, hq, hw.le⟩
  · have hs := hsec (D - 1) (by clear * - hD; omega)
    have hpos := hred.trans_le (ns_countGe_antitone _ (show D - 1 ≤ D from Nat.sub_le ..))
    dsimp only [anchor] at hpen
    change R (D - 1) + R D + W ≤ Δ + countGe a_top (D - 1) + prefixCredit G D Ks
    clear * - hs hpos hpen hlast htΔ hcredit2
    omega
end Erdos561
end Mod368
section Mod369
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem gap3_leaf3_chit_no2T_close
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (_hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    (_h2_not_T : layerW (shiftFam n m d S 0) 2 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2)
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hhmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h_min <
      layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) h_min)
    (hNoSix : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
      ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
        bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  by_cases h5 : D = 5
  · exact gap3_degree_five_no2T gap2_caseII_close hD hdeg hn hm hS hG hell hnu hIH
      a_top b_top hmem haD hb2 hW2 _hChit Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e
      X hHdeg he_X h1_hit hWD_bd hEr _h2_not_T hhmin_I hhmin_lt hlo_drop hWhmin_ge h5
  by_cases hsingle :
      ((Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) = {D})
  · exact gap3_single_low_layer_of_caseII gap2_caseII_close hD hdeg hn hm hS hG hell hnu hIH
      a_top b_top hmem haD hb2 _hChit Ks hnd hdisj hcomp hnuK he_X hW2 hWtop_2e
      hsingle hNoSix
  by_cases h6 : D=6
  · subst h6
    obtain ⟨A,hA,hmax⟩ := exists_max_mem Ks
      (by intro he; simp only [he,List.length_nil] at hK2; omega) (fun K => K.card/2)
    obtain hslack | hclosed := gap3_bottom_slack_of_caseII gap2_caseII_close hD hdeg hn hm hS hG hell hnu
      hIH a_top b_top hmem haD hb2 _hChit Ks hnd hdisj hcomp hnuK he_X hW2 hWtop_2e hNoSix A hA
    · apply gap3_six_layers hn hm hS hG hell hIH hmem haD hb2 hnd hdisj hcomp hmax
        he_del he_X hhmin_I hlo_drop hhmin_lt hWhmin_ge hslack hsingle
      norm_num only [show 6+1=7 by decide] at hWtop_2e
      omega
    · exact hclosed
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set W := layerW F (D + 1)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hhmin_I' := Finset.mem_Icc.mp hhmin_I
  by_cases hnoChit_min : layerW F h_min ≤
      max (countGe a_top h_min + b_top.length - 1) (countGe a_top (h_min - 1) + countGe b_top 2 - 1)
  · by_cases hbr2B : countGe a_top h_min + b_top.length - 1 <
        countGe a_top (h_min - 1) + countGe b_top 2 - 1
    · exact absurd (chit_noChit_br2B_hmin_false (by omega) hn hm hS hmem haD hb2 hnd hcomp hhmin_I
        hhmin_lt hWhmin_ge hnoChit_min hbr2B) False.elim
    · push Not at hbr2B
      exact chit_hmin_noChit_br2A_close hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
        hW2 Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd hEr hhmin_I
        hhmin_lt hlo_drop hWhmin_ge hnoChit_min hbr2B hsingle
  push Not at hnoChit_min
  have hΔ_pos : 1 ≤ Δ := by
    have hKne : Ks.toFinset.Nonempty := by
      cases Ks with
      | nil => simp at hK2
      | cons K _ => exact ⟨K, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
    obtain ⟨K₀, hK₀⟩ := hKne
    have hK₀' := hcomp K₀ (List.mem_toFinset.mp hK₀)
    have h2w := oddDegDComp_two_mul_w_ge_D hK₀'
    have hodd := oddDegDComp_card_eq hK₀'
    have hle : (K₀.card - 1) / 2 ≤ w_tot :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨K₀, List.mem_toFinset.mp hK₀, rfl⟩)
    dsimp only [Δ]; omega
  obtain ⟨K_max, hKmax_f, hKmax_ge⟩ := Finset.exists_max_image Ks.toFinset (fun K => K.card / 2) (by
    cases Ks with
    | nil => simp at hK2
    | cons K _ => exact ⟨K, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩)
  have hKm : K_max ∈ Ks := List.mem_toFinset.mp hKmax_f
  have hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2 := fun K hK =>
    hKmax_ge K (List.mem_toFinset.mpr hK)
  obtain ⟨Us, hUtop, hUmono, hUdeg, hUe_raw, hUe_Flow⟩ :=
    uncapped_peel_bounds (by omega) hn hm hS hG hell hIH hnd hdisj hcomp hHdeg hΔ_pos
  have hlo_peel := peel_low_layers_bound (by omega) hhmin_I'.1 hhmin_I'.2 hn hm hS hG hell hIH
    hnd hdisj hcomp hΔ_pos hlo_drop (hUe_raw h_min (Finset.mem_Icc.mpr ⟨by omega, hhmin_I'.2⟩))
  set S_peel := ∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card
  set I_pos := (Finset.Icc h_min (D - 1)).filter (fun h => Δ < layerW F h)
  set A_pos := ∑ h ∈ I_pos, (layerW F h - Δ)
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := by
    have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
    rw [hell, show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm] at h1
    exact h1
  have hsplit_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) + (∑ h ∈ Finset.Icc h_min (D - 1), layerW F h) + layerW F D := by
    have hU : Finset.Icc 1 (D - 1) = Finset.Icc 1 (h_min - 1) ∪ Finset.Icc h_min (D - 1) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 (h_min - 1)) (Finset.Icc h_min (D - 1)) :=
      Finset.disjoint_left.mpr (fun h h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
    have h1 : ∑ h ∈ Finset.Icc 1 (D - 1), layerW F h =
        (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) + ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h := by
      rw [hU, Finset.sum_union hd]
    have h2 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp; omega), h1]; ring
  have hmid_ub : ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤ (D - h_min) * Δ + A_pos := by
    have h1 : ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤
        ∑ h ∈ Finset.Icc h_min (D - 1), (Δ + (layerW F h - Δ)) :=
      Finset.sum_le_sum (fun _ _ => by omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show D - 1 + 1 - h_min = D - h_min by omega, smul_eq_mul] at h1
    have h2 : ∑ h ∈ Finset.Icc h_min (D - 1), (layerW F h - Δ) = A_pos := by
      dsimp only [A_pos, I_pos]
      rw [Finset.sum_subset (Finset.filter_subset ..)]
      intro h hh hnot
      have : layerW F h ≤ Δ := by by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hh, hgt⟩)
      omega
    rwa [h2] at h1
  have hGe_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hDmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..
    linarith only [he_del, he_X, hDmul]
  by_cases hclose3 : A_pos + layerW F D + W ≤ Δ + e_const + S_peel
  · exact chit_step3_close_nat (by omega) hhmin_I'.2 (by linarith only [hLF_sum, hsplit_1D])
      hlo_peel hmid_ub hclose3 hGe_lb
  push Not at hclose3
  have hA_lb : e_const + S_peel + X.card + 2 ≤ A_pos + W := by omega
  by_cases hu1_big : ∀ h ∈ I_pos,
      layerW F h + 1 ≤ Δ + (Us h).card ∨
      ∃ x ∈ S, ∃ W_blue : ℕ,
        (n.drop x, m.drop (d - x)) ∈ F ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 ∧
        K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h ∧
        K_max.card / 2 ≤ W_blue ∧
        (h + 1) * countGe (m.drop (d - x)) h ≤ 4 * W_blue + 2 * D - 2 ∧
        layerW F h - Δ ≤ (Us h).card + (countGe (m.drop (d - x)) h - 1 - W_blue)
  · exact absurd (chit_all_u1_big_close (by omega) hdeg hn hm hS hG hnd hdisj hK2 hcomp hWtop_2e
      (hUdeg 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hKm hKmax hhmin_I hW2 hA_lb hu1_big)
      False.elim
  · exact chit_d5_hmin_chit_mixed_close hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
      hW2 Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X hHdeg he_X hWD_bd hEr hhmin_I hhmin_lt
      hlo_drop hWhmin_ge hnoChit_min hUtop hUmono hUdeg hUe_raw hUe_Flow hKm hKmax
      hclose3 hA_lb hu1_big hsingle
end Erdos561
end Mod369
section Mod370
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma leaf2_branch_ChitT_empty
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    (hWh_ub : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1))) (a_top.length - 1))
    (hChit : ∃ h ∈ Finset.Icc 3 D, max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) <
      layerW (shiftFam n m d S 0) h)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3Dm1 : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)).degree v ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hnotT_le_Us : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤ (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h →
      layerW (shiftFam n m d S 0) h ≤ (K_star.card / 2 + X.card) + (if h ≤ D - 1 then (Us h).card else 0))
    (hT_ne : ∃ h ∈ Finset.Icc 1 D, (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
      layerW (shiftFam n m d S 0) h)
    (h1notT : layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) 1)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hC_not_T : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤ max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) ∨
      layerW (shiftFam n m d S 0) h ≤ (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have hF'_val : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) _ 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have htrap_pair : ∀ h ∈ Finset.Icc 1 D,
      Δ + layerW F' h < countGe a_top h + b_top.length - 1 →
      r < countGe a_top h ∧ countGe a_top h ≤ w_star ∧ r < b_top.length ∧ b_top.length ≤ w_star := fun h hh hgt => by
    have hhI := Finset.mem_Icc.mp hh
    have hca_pos : 1 ≤ countGe a_top h := by have := ns_countGe_antitone a_top hhI.2; omega
    refine single_K_trapped_bounds hca_pos (isValidSeq_length_pos hb_val) (by omega) (fun y hyA hya hyb => ?_)
    have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := h) (u := h) (v := 1)
      hhI.1 hhI.1 le_rfl (by omega) hyA hya (by rw [ns_countGe_one_eq_length hb_val]; exact hyb)
    rw [ns_countGe_one_eq_length hb_val] at hdrop
    change countGe a_top h + b_top.length - 1 ≤ Δ + layerW F' h at hdrop; omega
  have h2_not_trapped : layerW F 2 ≤ a_top.length → layerW F 2 ≤ Δ + layerW F' 2 := fun hle => by
    by_cases hleΔ : layerW F 2 ≤ Δ
    · omega
    · have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
      have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 1) (v := 2)
        (by omega) le_rfl (by omega) (by omega) (sub3_delta_mem_achievable K_star X)
        (by rw [hc1]; omega) (by omega)
      rw [hc1, hcb2] at hdrop
      change a_top.length + 1 - 1 ≤ Δ + layerW F' 2 at hdrop; omega
  by_cases h2T : Δ + layerW F' 2 < layerW F 2
  · have hW2_ca : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by
      by_contra hgt; push Not at hgt
      have hle_a : layerW F 2 ≤ a_top.length := by
        rcases max_cases (countGe a_top 2 + b_top.length - 1) a_top.length with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
      have := h2_not_trapped hle_a; omega
    have htr2 := htrap_pair 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    by_cases hs_le : a_top.length ≤ w_star
    · exact gap3_leaf2_1_in_T hD hF_val hell hmem haD hG hnu_ab hK hnuK hWtop hG_lb
        hs_le htr2.2.2.1 htr2.2.2.2 (le_of_eq hW1_eq) hW2_max hWh_ub hChit
    · push Not at hs_le
      exact gap3_caseII_k0_single_K_2inT hD hn hm hS hell hx₀S ha_eq hb_eq ha_val hb_val
        haD hcb2 hmem hG hnu_ab hK hnuK hHdeg hWtop hG_lb hArr_F' hs_le htr2.2.2.1 htr2.2.2.2 htr2.2.1
        (le_of_eq hW1_eq) hW2_ca hC_not_T
  · push Not at h2T
    let T_set := (Finset.Icc 3 D).filter (fun h => Δ + layerW F' h < layerW F h)
    have hTne : T_set.Nonempty := by
      rcases hT_ne with ⟨h, hhI, hhgt⟩
      rcases Finset.mem_Icc.mp hhI with ⟨h1, hD'⟩
      have h3 : 3 ≤ h := by
        by_contra hlt; have : h = 1 ∨ h = 2 := by omega
        rcases this with rfl | rfl <;> omega
      exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, hD'⟩, hhgt⟩⟩
    have hT_props : ∀ h ∈ T_set, h ≤ D - 1 ∧ layerW F h ≤ countGe a_top h + b_top.length - 1 ∧
        r < countGe a_top h ∧ countGe a_top h ≤ w_star ∧ r < b_top.length ∧ b_top.length ≤ w_star := by
      intro h hh
      have hhI := (Finset.mem_filter.mp hh).1
      have hhT := (Finset.mem_filter.mp hh).2
      have hle_max : layerW F h ≤ max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) := by
        rcases hC_not_T h hhI with h1 | h2; exact h1; omega
      have hca : layerW F h ≤ countGe a_top h + b_top.length - 1 := by
        have := ns_countGe_antitone a_top (show 2 ≤ h - 1 by have := (Finset.mem_Icc.mp hhI).1; omega)
        omega
      have htr := htrap_pair h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega,
        (Finset.mem_Icc.mp hhI).2⟩) (by omega)
      have hltD : h ≤ D - 1 := by
        by_contra hge; have hEq : h = D := by have := (Finset.mem_Icc.mp hhI).2; omega
        subst hEq; omega
      exact ⟨hltD, hca, htr⟩
    obtain ⟨h₀, hh₀_mem⟩ := hTne
    have hp₀ := hT_props h₀ hh₀_mem
    have hh₀I := (Finset.mem_filter.mp hh₀_mem).1
    have hh₀T := (Finset.mem_filter.mp hh₀_mem).2
    by_cases hs_le_w : a_top.length ≤ w_star
    · exact gap3_leaf2_1_in_T hD hF_val hell hmem haD hG hnu_ab hK hnuK hWtop hG_lb
        hs_le_w hp₀.2.2.2.2.1 hp₀.2.2.2.2.2 (le_of_eq hW1_eq) hW2_max hWh_ub hChit
    · push Not at hs_le_w
      by_cases hs_le_D1 : a_top.length ≤ Δ + 1
      · exact gap3_caseII_k0_single_K_2notT_s_le hD hF_val hell hmem haD hG hnu_ab hK hnuK hHdeg hWtop hG_lb
          hs_le_w hp₀.2.2.2.2.1 hp₀.2.2.2.2.2 (Finset.mem_Icc.mp hh₀I).1 hp₀.1 hp₀.2.2.2.1 (by omega)
          hs_le_D1 (le_of_eq hW1_eq) hW2_max hWh_ub
      · push Not at hs_le_D1
        have hT_sub : T_set ⊆ Finset.Icc 3 (D - 1) := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (hT_props h hh).1⟩
        have hWh_out : ∀ h ∈ Finset.Icc 3 D \ T_set, layerW F h ≤ Δ + (if h ≤ D - 1 then (Us h).card else 0) :=
          fun h hh => hnotT_le_Us h (Finset.mem_sdiff.mp hh).1 (by
            by_contra hgt; push Not at hgt
            exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hh).1, hgt⟩))
        have hWh_in : ∀ h ∈ T_set, layerW F h ≤ countGe a_top h + b_top.length - 1 := fun h hh => (hT_props h hh).2.1
        have hW2_tau : layerW F 2 ≤ Δ + (Us 3).card + tauK (deleteVertsEdges H (Us 3)) 1 := by
          have h1 := layerW_two_le_tauK1 hF'_val hArr_F'
          have h2 := tauK_one_le_add_deleteVertsEdges H (Us 3)
          omega
        exact gap3_leaf2_2c_5a hD hF_val hell hmem haD hb2 hG hnu_ab hK hnuK hHdeg hWtop hG_lb
          hUs_deg_3Dm1 hUs_e (by omega) hp₀.2.2.2.2.1 hp₀.2.2.2.2.2 (le_of_eq hW1_eq) hW2_max
          hW2_tau hT_sub hWh_out hWh_in
private lemma leaf2_branch_ChitT_nonempty
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_mono : ∀ h ∈ Finset.Icc 3 (D - 1), Us (h + 1) ⊆ Us h)
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hX_pos : 0 < X.card)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hu1_of_ChitT : ∀ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW F h →
      Δ + layerW F' h < layerW F h →
      ∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧
        (n.drop x).length ≤ w_star ∧ 1 ≤ countGe (m.drop (d - x)) h ∧
        layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
    intro h hh hCh hTh
    rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 (Finset.mem_Icc.mp hh).1 with
      h1 | h2 | h3
    · change layerW F h ≤ _ at h1; omega
    · rcases h2 with ⟨x, hxS, hlt, hmem_x, hcb_pos, hWle⟩
      change layerW F h ≤ _ at hWle
      have hax_le : (n.drop x).length ≤ w_star := by
        have hax_pos : 1 ≤ (n.drop x).length := isValidSeq_length_pos (hF_val _ hmem_x).1
        have htr := single_K_trapped_bounds (K_star := K_star) (X := X) hax_pos hcb_pos (by omega)
          (fun y hyA hya hyb => by
            have hc1 : countGe (n.drop x) 1 = (n.drop x).length := ns_countGe_one_eq_length (hF_val _ hmem_x).1
            have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem_x (h := h) (u := 1) (v := h)
              (by have := (Finset.mem_Icc.mp hh).1; omega) le_rfl (by have := (Finset.mem_Icc.mp hh).1; omega)
              (by omega) hyA (by rw [hc1]; exact hya) hyb
            rw [hc1] at hdrop
            change (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ Δ + layerW F' h at hdrop
            omega)
        exact htr.2.1
      exact ⟨x, hxS, hlt, hmem_x, hax_le, hcb_pos, hWle⟩
    · exfalso
      rcases h3 with ⟨x, hxS, u, v, hlt, hmem_x, hu2, hv3, _, hca_pos, _, hWle⟩
      change layerW F h ≤ _ at hWle
      have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
        (isValidSeq_length_pos (hF_val _ hmem_x).1)
      have hcb_le := hant.2.1 v hv3
      have hca_x : countGe (n.drop x) u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
      have hca_t : countGe a_top u = countGe n u - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
      have hca_u2 : countGe a_top u ≤ countGe a_top 2 := ns_countGe_antitone a_top hu2
      omega
  let S_u1 := S.filter (fun x => x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧ (n.drop x).length ≤ w_star)
  have hSu1_ne : S_u1.Nonempty := by
    rcases hChitT with ⟨h₀, hh₀I, hh₀C, hh₀T⟩
    rcases hu1_of_ChitT h₀ hh₀I hh₀C hh₀T with ⟨x, hxS, hlt, hmem_x, hax_le, _, _⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hlt, hmem_x, hax_le⟩⟩
  obtain ⟨x_star, hx_mem, hx_max⟩ := Finset.exists_max_image S_u1 id hSu1_ne
  have hx_S : x_star ∈ S := (Finset.mem_filter.mp hx_mem).1
  have hx_gt : x₀ < x_star := (Finset.mem_filter.mp hx_mem).2.1
  have hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ F := (Finset.mem_filter.mp hx_mem).2.2.1
  have hax_le : (n.drop x_star).length ≤ w_star := (Finset.mem_filter.mp hx_mem).2.2.2
  set a_x := n.drop x_star
  set b_x := m.drop (d - x_star)
  have hax_val := (hF_val _ hmem_x).1
  have hbx_val := (hF_val _ hmem_x).2
  have hant_x := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x_star hx_S) hx_gt ha_eq hb_eq hb_val hb2 hcb2
    (isValidSeq_length_pos hax_val)
  have hbx_len : a_x.length + b_x.length = a_top.length + b_top.length := by
    have h1 : a_x.length + (x_star - x₀) = a_top.length := hant_x.2.2.1
    have h2 : b_x.length = b_top.length + (x_star - x₀) := hant_x.2.2.2
    omega
  have hcbx2 : countGe b_x 2 = (a_top.length - a_x.length) + 1 := by
    have h1 : countGe b_x 2 = (x_star - x₀) + 1 := hant_x.1
    have h2 : a_x.length + (x_star - x₀) = a_top.length := hant_x.2.2.1
    omega
  have hbx_leD (i : Fin b_x.length) : b_x[i] ≤ D :=
    (isValidSeq_antitone hbx_val (show (⟨0, isValidSeq_length_pos hbx_val⟩ : Fin b_x.length) ≤ i
      from Fin.mk_le_mk.mpr (Nat.zero_le _))).trans
        (head_le_of_arrows_deg_le hax_val hbx_val hdeg (hG _ hmem_x)).2
  let C_T := (Finset.Icc 3 D).filter (fun h =>
    Δ < a_x.length + countGe b_x h - 1 ∧ layerW F h ≤ a_x.length + countGe b_x h - 1)
  have hCT_sub : C_T ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hCT_gt : ∀ h ∈ C_T, Δ < a_x.length + countGe b_x h - 1 := fun h hh => (Finset.mem_filter.mp hh).2.1
  have hWh_in : ∀ h ∈ C_T, layerW F h ≤ a_x.length + countGe b_x h - 1 := fun h hh => (Finset.mem_filter.mp hh).2.2
  have hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ F → (n.drop y).length ≤ w_star → y ≤ x_star :=
    fun y hyS hlt hmy hlen => hx_max y (Finset.mem_filter.mpr ⟨hyS, hlt, hmy, hlen⟩)
  have hCT_ne : C_T.Nonempty := by
    rcases hChitT with ⟨h₀, hh₀I, hh₀C, hh₀T⟩
    rcases hu1_of_ChitT h₀ hh₀I hh₀C hh₀T with ⟨x, hxS, hlt, hmem_x', _, hcb_pos, hWle⟩
    have hEq := (u1_le_xstar_sum_eq hn hm hS hx_S hxS hmem_x hmem_x' hax_le hx_max' hlt hcb_pos).2.2
    change (n.drop x).length + countGe (m.drop (d - x)) h₀ = a_x.length + countGe b_x h₀ at hEq
    exact ⟨h₀, Finset.mem_filter.mpr ⟨hh₀I, by omega, by omega⟩⟩
  by_cases hW2_tau : layerW F 2 ≤ Δ + (Us 3).card + tauK (deleteVertsEdges H (Us 3)) 1
  · by_cases hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
        layerW F h ≤ Δ + (if h ≤ D - 1 then (Us h).card else 0)
    · by_cases hcase1A : a_x.length - 1 ≤ r + (Us 3).card + matchingNum (deleteVertsEdges H (Us 3))
      · exact gap3_leaf2_u1_case1_and_A hD hF_val hell hG hK hUs_deg_3D hUs_e hG_lb hWtop
          hmem_x hbx_leD hax_le (by omega) hW2_tau hCT_sub hWh_out hWh_in hcase1A
      · push Not at hcase1A
        by_cases h3_in_CT : 3 ∈ C_T
        · by_cases hWD_char : layerW F D ≤ max (max b_top.length (countGe a_top 3))
              (if countGe b_x D = 0 then 0 else a_x.length + countGe b_x D - 1)
          · exact gap3_leaf2_u1_caseB_of_pos hD hF_val hell hG hK hHdeg hUs_deg_3D hUs_e hG_lb hWtop
              hmem hmem_x haD hb2 hbx_leD hbt_ge2 hax_le hbx_len hcbx2
              hW1_eq.le hW2_tau hCT_sub h3_in_CT hCT_gt hWh_out hWh_in hWD_char hcase1A hX_pos
          · exact gap3_leaf2_sub3d hD hn hm hS hx₀S hx_S hG hell hmem hmem_x ha_eq hb_eq
              haD hb2 hcaD1 hcb2 hbt_ge2 hW1_eq hW2_max hK hG_lb hWtop hUs_deg_3D hUs_e
              hc2_le_Δ hax_le hx_max' hbx_len hcbx2 hbx_leD hCT_sub h3_in_CT hCT_gt hWh_out hWh_in
              hW2_tau hcase1A hWD_char
        · exact gap3_leaf2_sub3c hD hn hm hS hx₀S hx_S hG hell hmem hmem_x ha_eq hb_eq
            hb2 hcb2 hbt_ge2 hW1_eq hK hG_lb hWtop hUs_deg_3D hUs_e hc2_le_Δ hax_le hx_max'
            hbx_len hcbx2 hbx_leD rfl hW2_tau hWh_out hcase1A hCT_ne h3_in_CT
    · exact gap3_leaf2_sub3b hD hn hm hS hx₀S hx_S hG hell hmem hmem_x ha_eq hb_eq
        haD hb2 hcaD1 hcb2 hbt_ge2 hnu_ab hW1_eq hW2_max hK hnuK hHdeg hG_lb hWtop hW1' hArr_F'
        hUs_mono hUs_deg_3D hUs_e hc2_le_Δ hax_le hx_max' hbx_len hcbx2 hbx_leD hChitT hW2_tau hWh_out
  · push Not at hW2_tau
    exact gap3_leaf2_sub3a hD hn hm hS hx₀S hx_S hG hell hmem hmem_x ha_eq hb_eq
      haD hb2 hcaD1 hcb2 hbt_ge2 hnu_ab hW1_eq hW2_max hK hnuK hG_lb hWtop hW1' hArr_F'
      hUs_deg_3D hUs_e hax_le hx_max' hbx_len hcbx2 hbx_leD hChitT hW2_tau
theorem singleton_small_red_independent_certificate
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (K_star X : Finset (Fin N)) (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hsmall_c2 : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hChit : ∃ h ∈ Finset.Icc 3 D, max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) <
      layerW (shiftFam n m d S 0) h) (hX_pos : 0 < X.card) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hodd := oddDegDComp_card_eq hK
  have hw_eq : (K_star.card - 1) / 2 = w_star := by omega
  have hmem_x0 : ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) := by
    rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
    have hc₀z : c₀ = 0 := by omega
    subst hc₀z
    rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
    rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
    exact ⟨x₀, hx₀S, ha_eq, hb_eq⟩
  obtain ⟨x₀, hx₀S, ha_eq, hb_eq⟩ := hmem_x0
  have hlayers := shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hmem haD hb2
  have hW1_eq : layerW F 1 = a_top.length + b_top.length - 1 := hlayers.1
  have hW2_eq : layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) :=
    hlayers.2.1
  have hWtop_lb : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := hlayers.2.2.2
  change layerW F (D + 1) ≤ 1 at hW1'
  have ha_pos : 0 < countGe a_top D := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) D).mp haD.ge
  have hb_pos : 0 < countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp hb2.ge
  have hcaD1 : countGe a_top D = 1 := by omega
  have hcb2 : countGe b_top 2 = 1 := by omega
  have hW2_max : layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length := by
    rw [hW2_eq, hcb2]; simp only [Nat.add_sub_cancel]; exact le_rfl
  have hlen : lenFam F ≤ layerW F 1 := by
    refine Finset.sup_le fun ⟨a, b⟩ hab => ?_
    obtain ⟨ha, hb⟩ := hF_val _ hab
    simpa only [ns_countGe_one_eq_length ha, ns_countGe_one_eq_length hb] using
      (layerW_ge_countGe_add_of_mem hF_val hab (h := 1) (u := 1) (v := 1) le_rfl
        (by rw [ns_countGe_one_eq_length ha]; exact isValidSeq_length_pos ha)
        (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb))
  have hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2 := by omega
  have hbt_ge2 : 2 ≤ b_top.length := by
    obtain ⟨k, hk, hkb, _⟩ := cpw_of_arrows_lt_len (by omega : 3 ≤ D) G hdeg hb_val ha_val
      (arrows_symm (hG _ hmem)) (by simpa only [Nat.add_comm b_top.length] using hnu_ab)
    omega
  have hArr_F' : ArrowsFam H F' := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG [K_star]
      (List.nodup_singleton _) (List.pairwise_singleton ..) X
    simpa [List.map_cons, List.map_nil, hw_eq, delIntEdgesList, F', Δ, H] using h1
  have hWh_ub : ∀ h ∈ Finset.Icc 3 D,
      layerW F h ≤ max (max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1))) (a_top.length - 1) := by
    intro h hh
    simpa only [hcb2, Nat.add_sub_cancel] using hlayers.2.2.1 h hh
  by_cases hT0 : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
  · exact gap3_leaf2_T_empty hD hn hm hS hG hell hIH hK hG_lb hWtop hT0
  by_cases h1T : Δ + layerW F' 1 < layerW F 1
  · have ha_pos : 1 ≤ a_top.length := isValidSeq_length_pos ha_val
    have hb_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_val
    have htr1 := single_K_trapped_bounds (K_star := K_star) (X := X)
      ha_pos hb_pos (by omega) (fun y hyA hya hyb => by
        have hc1a : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
        have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
        have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 1) (u := 1) (v := 1)
          le_rfl le_rfl le_rfl (by omega) hyA (by rw [hc1a]; exact hya) (by rw [hc1b]; exact hyb)
        rw [hc1a, hc1b] at hdrop
        change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at hdrop; omega)
    exact gap3_leaf2_1_in_T hD hF_val hell hmem haD hG hnu_ab hK hnuK hWtop hG_lb
      htr1.2.1 htr1.2.2.1 htr1.2.2.2 (le_of_eq hW1_eq) hW2_max hWh_ub hChit
  push Not at h1T
  change countGe a_top 2 ≤ Δ at hsmall_c2
  obtain ⟨Us, _, _, hUs_mono, hUs_deg_raw, hUs_e⟩ :=
    greedy_peel_downwards H (h_min := 3) (d_hi := D - 1) (by omega) (by omega) hHdeg
  have hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges H (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1 := by
    intro h hh w
    by_cases hD1 : h ≤ D - 1
    · rw [if_pos hD1]
      exact hUs_deg_raw h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by omega⟩) w
    · rw [if_neg hD1]
      have hEqD : h = D := by have := (Finset.mem_Icc.mp hh).2; omega
      rw [hEqD, deleteVertsEdges_empty]; exact hHdeg w
  have hUs_deg_3Dm1 : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N,
      (deleteVertsEdges H (Us h)).degree v ≤ h - 1 := fun h hh v =>
    hUs_deg_raw h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩) v
  have hnotT_le_Us : ∀ h ∈ Finset.Icc 3 D, layerW F h ≤ Δ + layerW F' h →
      layerW F h ≤ Δ + (if h ≤ D - 1 then (Us h).card else 0) := by
    intro h hh hleF'
    have hdic := layerW_F'_dichotomy hn hm hS hArr_F' hx₀S hb_val ha_eq hb_eq hb2 hcb2
      (Finset.mem_Icc.mp hh).1 (hUs_deg_3D h hh)
    dsimp only at hdic
    have hc_hm1 : countGe a_top (h - 1) ≤ countGe a_top 2 := ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hh).1; omega)
    rcases hdic with h1 | h2
    · change layerW F' h ≤ (if h ≤ D - 1 then Us h else ∅).card at h1
      by_cases hD1 : h ≤ D - 1
      · rw [if_pos hD1] at h1 ⊢; omega
      · rw [if_neg hD1] at h1 ⊢; simp at h1; omega
    · change Δ + layerW F' h ≤ max (countGe a_top (h - 1)) (countGe a_top 2 - 1) at h2
      omega
  by_cases hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW F h ∧
      Δ + layerW F' h < layerW F h
  · exact leaf2_branch_ChitT_nonempty hD hdeg hn hm hS hx₀S hG hell hmem ha_eq hb_eq
      haD hb2 hcaD1 hcb2 hbt_ge2 hnu_ab hW1_eq hW2_max hK hnuK hHdeg hG_lb hWtop hW1' hArr_F'
      hUs_mono hUs_deg_3D hUs_e hsmall_c2 hX_pos hChitT
  · push Not at hChitT
    have hC_not_T : ∀ h ∈ Finset.Icc 3 D,
        layerW F h ≤ max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) ∨
        layerW F h ≤ Δ + layerW F' h := fun h hh => by
      by_cases hC : max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW F h
      · exact Or.inr (hChitT h hh hC)
      · exact Or.inl (by omega)
    push Not at hT0
    exact leaf2_branch_ChitT_empty hD hn hm hS hx₀S hG hell hmem ha_eq hb_eq
      haD hb2 hcaD1 hcb2 hnu_ab hW1_eq hW2_max hWh_ub hChit hK hnuK hHdeg hG_lb hWtop
      hArr_F' hUs_deg_3Dm1 hUs_e hnotT_le_Us hT0 h1T hsmall_c2 hC_not_T
end Erdos561
end Mod370
section Mod371
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
private theorem w1_component_area {N D d g : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {S : Finset ℕ} (hD : 3 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (htop : layerW (shiftFam n m d S 0) (D + 1) = 1) (hg : g ∈ Icc 1 D)
    {C : List (Finset (Fin N))} (hnd : C.Nodup) (hdis : C.Pairwise Disjoint)
    (hcomp : ∀ K ∈ C, OddDegDComp G D K) {w : ℕ}
    (hw : (C.map (fun K => (K.card - 1) / 2)).sum = w) (hwpos : 0 < w)
    (hc : 0 < (C.map (fun K => (D - bdryDef G D K) / 2)).sum) (bonus : ℕ)
    (hrows : ∀ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h + (if h = D then bonus else 0) ≤
      w + layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet C ∅)) 0) h +
      (if h = g then bonus else 0)) : targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  apply multi_K_sum_drop_IH_close hD hn hm hS hG hell ih (Ks := C) hnd hdis (fun _ h => h)
    hcomp (X:=∅) (by simp [deleteVertsEdges_empty]) (by simp only [hw, card_empty, Nat.add_zero]; omega)
  simp only [hw, card_empty, Nat.add_zero]
  have hi := Finset.sum_le_sum hrows
  have hDmem : D ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, le_rfl⟩
  simp only [sum_add_distrib, Finset.sum_ite_eq', hg, if_true,
    hDmem, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hi
  have hs := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  have hI : Icc 1 (D + 1) = insert (D + 1) (Icc 1 D) := by ext h; simp; omega
  rw [hI, Finset.sum_insert (by simp), htop] at hs
  have hpost := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d + w) (finsetAdd S (achievableSet C ∅)) 0) D
  omega
theorem w1_two_component_frontier_close {N D d g : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {S : Finset ℕ} (hD : 3 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (htop : layerW (shiftFam n m d S 0) (D + 1) = 1)
    {a b l z : List ℕ} (hanchor : (a, b) ∈ shiftFam n m d S 0) (hwit : (l, z) ∈ shiftFam n m d S 0)
    {K L : Finset (Fin N)} (hK : OddDegDComp G D K) (hL : OddDegDComp G D L)
    (hKL : Disjoint K L) (hord : K.card / 2 ≤ L.card / 2)
    (hlen : K.card / 2 + L.card / 2 < l.length) (hg4 : 4 ≤ g) (hgD : g ≤ D)
    (hp : 0 < countGe l 2) (hq : 0 < countGe z (g - 1))
    (hmix : layerW (shiftFam n m d S 0) g ≤ countGe l 2 + countGe z (g - 1) - 1)
    (hlo : ∀ h ∈ Icc 1 (g - 1), 0 < countGe z h ∧
      layerW (shiftFam n m d S 0) h ≤ l.length + countGe z h - 1)
    (hhi : ∀ h ∈ Icc (g + 1) D, 0 < countGe a h ∧
      layerW (shiftFam n m d S 0) h ≤ countGe a h + b.length - 1 ∧ countGe a h ≤ b.length)
    (hlast : g < D → layerW (shiftFam n m d S 0) D ≤ b.length) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0)
  let w := K.card / 2
  let v := L.card / 2
  let p := countGe l 2
  let q := countGe z (g - 1)
  change W g ≤ p + q - 1 at hmix
  change 0 < p at hp
  change 0 < q at hq
  change w ≤ v at hord
  change w + v < l.length at hlen
  let val := isValidFam_shiftFam hn hm d S 0
  have hred1 : countGe l 1 = l.length := ns_countGe_one_eq_length (val _ hwit).1
  have hblue1 : countGe b 1 = b.length := ns_countGe_one_eq_length (val _ hanchor).2
  have cardK := oddDegDComp_card_eq hK
  have cardL := oddDegDComp_card_eq hL
  have wk : (K.card - 1) / 2 = w := by dsimp [w]; omega
  have vl : (L.card - 1) / 2 = v := by dsimp [v]; omega
  have wkpos : 0 < w := by have := hK.hge; dsimp [w]; omega
  have ek : 0 < (D - bdryDef G D K) / 2 := by have := hK.hb_le; omega
  have hne : K ≠ L := by
    rintro rfl
    have hi := Finset.card_pos.mp (show 0 < K.card by dsimp [w] at wkpos; omega)
    exact (Finset.disjoint_left.mp hKL) (hi.choose_spec) (hi.choose_spec)
  let sub := fun C : List (Finset (Fin N)) => fun mass : ℕ =>
    layerW (shiftFam n m (d + mass) (finsetAdd S (achievableSet C ∅)) 0)
  have transfer {C : List (Finset (Fin N))} {mass y h u j}
      (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J)
      (wt : (C.map (fun J => (J.card - 1) / 2)).sum = mass) (hy : y ∈ achievableSet C ∅)
      {r s : List ℕ} (hr : (r, s) ∈ shiftFam n m d S 0)
      (hpos : 1 ≤ h) (huj : h + 1 ≤ u + j) (hy1 : y < countGe r u) (hy2 : mass - y < countGe s j) :
      countGe r u + countGe s j - 1 ≤ mass + sub C mass h := by
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hr nd (fun J hi => (co J hi).hodd)
      hy hpos huj hy1 (by simpa only [card_empty, Nat.add_zero, wt] using hy2)
    simpa only [card_empty, Nat.add_zero, wt, sub] using hdrop
  have zeroAch (C : List (Finset (Fin N))) : 0 ∈ achievableSet C ∅ :=
    mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by simp, by simp⟩
  have lower {C : List (Finset (Fin N))} {mass h}
      (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J) (wt : (C.map (fun J => (J.card - 1) / 2)).sum = mass)
      (full : mass ∈ achievableSet C ∅) (small : mass < l.length) (hi : h ∈ Icc 1 (g - 1)) :
      W h ≤ mass + sub C mass h := by
    obtain ⟨hb, he⟩ := hlo h hi
    have hh := mem_Icc.mp hi
    have hbnd := transfer nd co wt full hwit hh.1 (u := 1) (j := h) (by omega) (by omega) (by omega)
    rw [hred1] at hbnd
    exact he.trans hbnd
  have middle {C : List (Finset (Fin N))} {mass y}
      (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J) (wt : (C.map (fun J => (J.card - 1) / 2)).sum = mass)
      (hy : y ∈ achievableSet C ∅) (hy1 : y < p) (hy2 : mass - y < q) :
      W g ≤ mass + sub C mass g := by
    have hdrop := transfer nd co wt hy hwit (h := g) (u := 2) (j := g - 1) (by omega) (by omega) hy1 hy2
    exact hmix.trans hdrop
  have hg : g ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, hgD⟩
  have d2 : [K, L].Pairwise Disjoint := by simpa using hKL
  have n2 : [K, L].Nodup := by simp [hne]
  have c2 (J) (hJ : J ∈ [K, L]) : OddDegDComp G D J := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl <;> assumption
  have t2 : ([K, L].map (fun (J : Finset (Fin N)) => (J.card - 1) / 2)).sum = w + v := by simp [wk, vl]
  have a2 (x) (h : x = w ∨ x = w + v) : x ∈ achievableSet [K, L] ∅ := by
    rcases h with rfl | rfl
    · exact mem_achievableSet_iff.mpr ⟨{K}, by simp, 0, by simp, by simp [w]⟩
    · exact mem_achievableSet_iff.mpr ⟨{K, L}, by simp, 0, by simp, by simp [w, v, hne]⟩
  have hcs : ∀ J ∈ [K], OddDegDComp G D J := by simpa
  have ts : ([K].map (fun (J : Finset (Fin N)) => (J.card - 1) / 2)).sum = w := by simp [wk]
  have fas : w ∈ achievableSet [K] ∅ :=
    mem_achievableSet_iff.mpr ⟨{K}, by simp, 0, by simp, by simp [w]⟩
  by_cases small : w + v < W g ∧ (g = D ∨ w < b.length)
  · apply w1_component_area hD hn hm hS hG hell ih htop hg (List.nodup_singleton K)
      (List.pairwise_singleton ..) hcs ts wkpos (by simpa using ek) 0
    simp only [ite_self, Nat.add_zero]
    intro h hi
    have hh := mem_Icc.mp hi
    change W h ≤ w + sub [K] w h
    rcases lt_trichotomy h g with hlow | heq | hhigh
    · exact lower (List.nodup_singleton K) hcs ts fas (by omega) (mem_Icc.mpr ⟨hh.1, by omega⟩)
    · subst h
      by_cases hy : w < p
      · exact middle (List.nodup_singleton K) hcs ts fas hy (by omega)
      · exact middle (List.nodup_singleton K) hcs ts (zeroAch [K]) hp (by omega)
    · have hs := hhi h (mem_Icc.mpr ⟨by omega, hh.2⟩)
      have ht : w < b.length := by omega
      have hd := transfer (List.nodup_singleton K) hcs ts (zeroAch [K]) hanchor hh.1 (u := h) (j := 1)
        (by omega) hs.1 (by omega)
      rw [hblue1] at hd
      exact hs.2.1.trans hd
  ·
    let bonus := if w + v < W g then v else 0
    apply w1_component_area hD hn hm hS hG hell ih htop hg n2 d2 c2 t2 (by omega)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega) bonus
    intro h hi
    change W h + (if h = D then bonus else 0) ≤ w + v + sub [K, L] (w + v) h + (if h = g then bonus else 0)
    have hh := mem_Icc.mp hi
    rcases lt_trichotomy h g with hlow | heq | hhigh
    · have low := lower n2 c2 t2 (a2 _ (Or.inr rfl)) hlen (h := h) (mem_Icc.mpr ⟨hh.1, by omega⟩)
      rw [if_neg (by omega : h ≠ D), if_neg hlow.ne]
      omega
    · subst h
      by_cases cheap : W g ≤ w + v
      · have h0 : bonus = 0 := if_neg (by omega)
        rw [h0]; simp; omega
      · have hgd : g ≠ D := by omega
        have hv : bonus = v := if_pos (by omega)
        simp only [if_neg hgd, eq_self, if_true, hv, Nat.add_zero]
        by_cases hfull : w + v < p
        · have := middle n2 c2 t2 (a2 _ (Or.inr rfl)) hfull (by omega); omega
        by_cases hempty : w + v < q
        · have := middle n2 c2 t2 (zeroAch _) hp (by omega); omega
        by_cases hpart : w < p ∧ v < q
        · have := middle n2 c2 t2 (a2 _ (Or.inl rfl)) hpart.1 (by omega); omega
        omega
    · rw [if_neg hhigh.ne']
      have hanti := layerW_antitone_h (shiftFam n m d S 0) hhigh.le
      change W h ≤ W g at hanti
      by_cases cheap : W g ≤ w + v
      · have h0 : bonus = 0 := if_neg (by omega)
        rw [h0]; simp; omega
      · have hgd : g < D := by omega
        have ht : b.length ≤ w := by omega
        have hv : bonus = v := if_pos (by omega)
        rw [hv]
        by_cases hend : h = D
        · subst h
          rw [if_pos rfl]
          have hbound : W D ≤ b.length := hlast hgd
          omega
        · rw [if_neg hend]
          obtain ⟨_, hbound, hle⟩ := hhi h (mem_Icc.mpr ⟨by omega, hh.2⟩)
          change W h ≤ _ at hbound
          omega
end Erdos561
end Mod371
