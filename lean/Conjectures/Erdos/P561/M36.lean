import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M25
import Conjectures.Erdos.P561.M26
import Conjectures.Erdos.P561.M33
import Conjectures.Erdos.P561.M34
import Conjectures.Erdos.P561.M35
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod213
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
theorem golden_peel_tauAB_tail {N D L_bound : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 D)
    {h_star α' β' : ℕ} (hh2 : 2 ≤ h_star) (hA_card : A.card ≤ h_star - 1)
    (hαβ : α' + β' = h_star - 1)
    (αf βf : ℕ → ℕ) (hhi : ∀ h ∈ Finset.Icc (h_star + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ A, layerW (shiftFam n m d' S' k) h) +
      (h_star - 1 - A.card) * tauAB H α' β' +
      (∑ h ∈ Finset.Icc (h_star + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard := by
  have gap : h_star - 1 + 1 = h_star := Nat.sub_add_cancel (by omega)
  have empty : Icc h_star (h_star - 1) = ∅ := Icc_eq_empty_of_lt (by omega)
  have bound := degree_peel_with_tail (M := h_star - 1) (q := h_star - 1) (slack := 0) hn hm
    A (fun _ hh => (mem_Icc.mp (hA_sub hh)).1) (List.replicate (h_star - 1 - A.card) (α', β'))
    (by rw [List.length_replicate]; omega) le_rfl (Nat.le_succ _) (fun _ => gap.le) αf βf
    (by simp [gap, empty]) hhi
    (fun G d S _ hs arr small => by
      simpa [List.sum_replicate, nsmul_eq_mul] using
        golden_peel_tauAB hn hm hs arr hIH small A hA_sub hh2 hA_card hαβ)
    hS' hH hLlt
  simpa [gap, empty, List.sum_replicate, nsmul_eq_mul] using bound
private lemma peel_prefix_of_rows {ctx : CaseIICtx} {F₀ : Finset (List ℕ × List ℕ)} {M : ℕ}
    {surpLo : ℕ → ℕ} (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW F₀ h) :
    (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + (∑ h ∈ Finset.Icc 1 M, surpLo h) ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW F₀ h := by
  rw [← Finset.sum_add_distrib]
  calc ∑ h ∈ Finset.Icc 1 M, (layerW ctx.F h + surpLo h)
      ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW F₀ h) := Finset.sum_le_sum hlow
    _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW F₀ h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
private lemma close_of_topTau_zero_peel (ctx : CaseIICtx) {F₀ : Finset (List ℕ × List ℕ)}
    {M α₀ β₀ slack : ℕ} (hMD : M + 1 ≤ ctx.D)
    {credit : ℕ}
    (hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + credit ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW F₀ h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpeel : (∑ h ∈ Finset.Icc 1 M, layerW F₀ h) + tauAB ctx.H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) ctx.D,
        tauAB ctx.H
          (if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0)
          (if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0)) ≤
      ctx.H.edgeSet.ncard + slack)
    (hpay : layerW ctx.F (M + 1) + slack ≤
      ctx.Δ + credit + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  change (∑ h ∈ Finset.Icc 1 M, layerW F₀ h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + slack at hpeel
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + layerW ctx.F (M + 1) +
      (∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h) := by
    have h1 : Finset.Icc 1 ctx.D = Finset.Icc 1 (M + 1) ∪ Finset.Icc (M + 2) ctx.D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have h2 : Disjoint (Finset.Icc 1 (M + 1)) (Finset.Icc (M + 2) ctx.D) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have h3 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_union h2, h3, Finset.sum_insert (by simp), add_comm (layerW ctx.F (M + 1))]
  have hΔ_sum : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ
        = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hlow_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]
private lemma close_of_topTau_skip_peel (ctx : CaseIICtx) {F₀ : Finset (List ℕ × List ℕ)}
    {M s α₀ β₀ slack : ℕ} (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    {credit : ℕ}
    (hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + credit ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW F₀ h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpeel : (∑ h ∈ Finset.Icc 1 M, layerW F₀ h) + tauAB ctx.H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1),
        tauAB ctx.H
          (if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
           else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0)
          (if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
           else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0)) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D,
        tauAB ctx.H
          (if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
           else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0)
          (if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
           else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0)) ≤
      ctx.H.edgeSet.ncard + slack)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + slack ≤
      2 * ctx.Δ + credit + tauAB ctx.H α₀ β₀ +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  change (∑ h ∈ Finset.Icc 1 M, layerW F₀ h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + slack at hpeel
  have hmid_sum : ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h ≤
      (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 2) = s - (M + 2) := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + layerW ctx.F (M + 1) +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h) + layerW ctx.F s +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) := by
    have h1 := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := M + 1) (s := s) (by omega) hs hsD
    have h2 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp), add_comm (layerW ctx.F (M + 1))] at h1
    exact h1
  have hΔ_sum : M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : M + 2 + (s - (M + 2)) + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + 2 + (s - (M + 2)) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hlow_sum, hmid_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]
theorem prefix_topTau_zero (ctx : CaseIICtx) {n m : List ℕ} {d k : ℕ} {S : Finset ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d) (hk : k ≤ ctx.k)
    (arr : ArrowsFam ctx.H (shiftFam n m d S k)) (smaller : targetLFam (shiftFam n m d S k) < ctx.L_bound)
    {M α₀ β₀ : ℕ} (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {credit : ℕ}
    (hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + credit ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d S k) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      ctx.Δ + credit + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_allM_exp (D := ctx.D) (s := ctx.D + 1)
    hM2 (by omega) hα1 hβ1 hsum0 hn hm hS arr (fun h => ctx.hIH (h.trans hk)) smaller αf βf
    (fun h hh => by
      have hh' : h ∈ Finset.Icc (M + 2) ctx.D := by simpa only [Nat.add_sub_cancel] using hh
      simp only [αf, βf, dif_pos hh']
      have r := (hzo h hh').choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
  have hhi_emp : Finset.Icc (ctx.D + 1 + 1) ctx.D = ∅ := Finset.Icc_eq_empty (by omega)
  rw [Nat.add_sub_cancel, hhi_emp, Finset.sum_empty, add_zero] at hpeel
  exact close_of_topTau_zero_peel ctx hMD hlow_sum hzo hpeel hpay
theorem prefix_topTau_skip (ctx : CaseIICtx) {n m : List ℕ} {d k : ℕ} {S : Finset ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d) (hk : k ≤ ctx.k)
    (arr : ArrowsFam ctx.H (shiftFam n m d S k)) (smaller : targetLFam (shiftFam n m d S k) < ctx.L_bound)
    {M s α₀ β₀ : ℕ} (hM2 : 2 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {credit : ℕ}
    (hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + credit ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d S k) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      2 * ctx.Δ + credit + tauAB ctx.H α₀ β₀ +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_allM_exp (D := ctx.D)
    hM2 hs hα1 hβ1 hsum0 hn hm hS arr (fun h => ctx.hIH (h.trans hk)) smaller αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  exact close_of_topTau_skip_peel ctx hs hsD hlow_sum hzo surpHi hhi hpeel hpay
theorem trig_close_topTau_zero_allM_exp (ctx : CaseIICtx) {M α₀ β₀ : ℕ}
    (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      ctx.Δ + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  have low := peel_prefix_of_rows (ctx := ctx) (F₀ := ctx.F') (M := M) (surpLo := fun _ => 0)
    (fun h hh => by simpa only [add_zero] using hlow h hh)
  exact prefix_topTau_zero ctx ctx.hn ctx.hm ctx.hS' le_rfl ctx.hH_arr ctx.hF'_lt
    hM2 hMD hα1 hβ1 hsum0 (credit := 0) (by simpa [CaseIICtx.F'] using low) hzo (by simpa using hpay)
theorem trig_close_topTau_skip_allM_exp (ctx : CaseIICtx) {M s α₀ β₀ : ℕ}
    (hM2 : 2 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      2 * ctx.Δ + tauAB ctx.H α₀ β₀ + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have low := peel_prefix_of_rows (ctx := ctx) (F₀ := ctx.F') (M := M) (surpLo := fun _ => 0)
    (fun h hh => by simpa only [add_zero] using hlow h hh)
  exact prefix_topTau_skip ctx ctx.hn ctx.hm ctx.hS' le_rfl ctx.hH_arr ctx.hF'_lt
    hM2 hs hsD hα1 hβ1 hsum0 (credit := 0) (by simpa [CaseIICtx.F'] using low) hzo surpHi hhi (by simpa using hpay)
theorem remRed_close_topTau_zero_allM_exp (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M α₀ β₀ : ℕ} (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (surpLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      ctx.Δ + (∑ h ∈ Finset.Icc 1 M, surpLo h) + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  have valid := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  exact prefix_topTau_zero ctx valid ctx.hm (ctx.hS_rest K_max) le_rfl
    (ctx.arrows_F_red hK) (ctx.targetLFam_F_red_lt hK hnt) hM2 hMD hα1 hβ1 hsum0
    (peel_prefix_of_rows hlow) hzo hpay
theorem remRed_close_topTau_skip_allM_exp (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M s α₀ β₀ : ℕ} (hM2 : 2 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (surpLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      2 * ctx.Δ + (∑ h ∈ Finset.Icc 1 M, surpLo h) + tauAB ctx.H α₀ β₀ +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have valid := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  exact prefix_topTau_skip ctx valid ctx.hm (ctx.hS_rest K_max) le_rfl
    (ctx.arrows_F_red hK) (ctx.targetLFam_F_red_lt hK hnt) hM2 hs hsD hα1 hβ1 hsum0
    (peel_prefix_of_rows hlow) hzo surpHi hhi hpay
end
end Erdos561
end Mod213
section Mod214
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma Sub1Ctx.open_Ea_prod (S : Sub1Ctx) {h : ℕ} (h3 : 3 ≤ h) (hhD : h ≤ S.ctx.D + 1) :
    (h - 2) * countGe S.w.a' (h - 1) + S.w.a'.length ≤ S.w.w_star := by
  have hsEa := S.hsEa
  have hsum := S.sum_a'_Icc
  have hD5 := S.ctx.hD5
  have hsplit : ∑ k ∈ Finset.Icc 1 S.ctx.D, countGe S.w.a' k =
      countGe S.w.a' 1 + ∑ k ∈ Finset.Icc 2 S.ctx.D, countGe S.w.a' k := by
    have hI : Finset.Icc 1 S.ctx.D = insert 1 (Finset.Icc 2 S.ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
  rw [hsplit, countGe_one_eq_length S.w.ha'] at hsum
  have hsub : ∑ k ∈ Finset.Icc 2 (h - 1), countGe S.w.a' k ≤
      ∑ k ∈ Finset.Icc 2 S.ctx.D, countGe S.w.a' k :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl (by omega))
  have hlow : ∑ _k ∈ Finset.Icc 2 (h - 1), countGe S.w.a' (h - 1) ≤
      ∑ k ∈ Finset.Icc 2 (h - 1), countGe S.w.a' k :=
    Finset.sum_le_sum (fun k hk => countGe_antitone_nat S.w.a' (Finset.mem_Icc.mp hk).2)
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hlow
  have hcard : h - 1 + 1 - 2 = h - 2 := by omega
  rw [hcard] at hlow
  omega
private lemma Sub1Ctx.open_low_untrapped (S : Sub1Ctx) {h : ℕ} (hh2 : 2 ≤ h)
    (hx : 1 ≤ countGe S.w.a' h)
    (hle : layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' h + S.w.b'.length - 1)) :
    layerW S.ctx.F h ≤ S.ctx.Δ + layerW S.ctx.F' h := by
  have hF' := fitBdry_open_F'_ge S.w S.htop.hk0 (by omega) hx S.ht_gt
  have ht := S.ht_gt
  omega
theorem Sub1Ctx.open_topTau_close (S : Sub1Ctx) (M_2 : Finset ℕ)
    (hb_lt : S.w.b_star < 2 * (S.w.a'.length - 1))
    (hcover : ∀ h ∈ Finset.Icc 4 S.ctx.D, ¬ IsZOCovered S.ctx h → h ∈ M_2)
    (hM2 : ∀ h ∈ M_2, h ∈ Finset.Icc 4 S.ctx.D ∧ ¬ IsZOCovered S.ctx h ∧
      S.ctx.Δ < layerW S.ctx.F h ∧
      (layerW S.ctx.F h - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' (h - 1) + countGe S.w.b' 2)
    (hne : M_2.Nonempty)
    (hf2 : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.b'.length + countGe S.w.a' 2)
    (hf3 : (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + S.w.b'.length)
    (ht1 : countGe S.w.a' 2 + countGe S.w.b' 2 ≤ S.w.b'.length + 1)
    (ht2 : S.w.a'.length + countGe S.w.b' 4 ≤ S.w.b'.length + 1) :
    S.ctx.Goal := by
  have hD5 := S.ctx.hD5
  have hk0 := S.htop.hk0
  have ht := S.ht_gt
  have hsEa := S.hsEa
  have hs_le : S.w.a'.length ≤ S.w.w_star := by omega
  have h3b := S.h3b
  have hy2q := S.hy_q (V := 2) (by decide) (by omega)
  have hy2w : countGe S.w.b' 2 ≤ S.w.w_star := by omega
  set hs := M_2.min' hne with hs_def
  have hs_mem : hs ∈ M_2 := Finset.min'_mem M_2 hne
  obtain ⟨hsI, hs_nZO, hs_gt, hs_le2⟩ := hM2 hs hs_mem
  have hs4 : 4 ≤ hs := (Finset.mem_Icc.mp hsI).1
  have hsD : hs ≤ S.ctx.D := (Finset.mem_Icc.mp hsI).2
  have hxU : 2 ≤ countGe S.w.a' (hs - 1) := by omega
  have hx2U : countGe S.w.a' (hs - 1) ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by omega)
  have huniq : ∀ h ∈ M_2, h = hs := by
    intro h hh
    by_contra hne'
    have hlt : hs < h := lt_of_le_of_ne (Finset.min'_le M_2 h hh) (Ne.symm hne')
    obtain ⟨hhI, _, hh_gt, hh_le2⟩ := hM2 h hh
    have hxh1 : 1 ≤ countGe S.w.a' (h - 1) := by omega
    have hxs : countGe S.w.a' (h - 1) ≤ countGe S.w.a' hs := countGe_antitone_nat S.w.a' (by omega)
    have hlt' := fitBdry_open_nonZO_x_lt S.w S.hb_notfit (by omega) hs_nZO (by omega)
    omega
  have hzo : ∀ h ∈ Finset.Icc (hs - 1 + 2) S.ctx.D, IsZOCovered S.ctx h := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    by_contra hnot
    have := huniq h (hcover h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩) hnot)
    omega
  have hlow : ∀ h ∈ Finset.Icc 1 (hs - 1), layerW S.ctx.F h ≤ S.ctx.Δ + layerW S.ctx.F' h := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    by_cases h1 : h = 1
    · subst h1; exact S.ctx.h1_untrapped
    have hx : 1 ≤ countGe S.w.a' h := le_trans (by omega) (countGe_antitone_nat S.w.a' hhI.2)
    refine S.open_low_untrapped (by omega) hx ?_
    by_cases h2 : h = 2
    · subst h2; omega
    by_cases h3 : h = 3
    · subst h3; omega
    by_cases hpos : 1 ≤ layerW S.ctx.F h
    · obtain ⟨U, V, hU1, hV1, hUV, hle⟩ := fitBdry_k0_UV_le S.w hk0 (by omega) hpos
      by_cases hV : V = 1
      · subst hV; have hU : U = h := by omega
        subst hU; rw [countGe_one_eq_length S.w.hb'] at hle; omega
      by_cases hU : U = 1
      · subst hU
        have hVh : V = h := by omega
        subst hVh
        rw [countGe_one_eq_length S.w.ha'] at hle
        have hy4 : countGe S.w.b' V ≤ countGe S.w.b' 4 := countGe_antitone_nat S.w.b' (by omega)
        omega
      · have hxU2 : countGe S.w.a' U ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by omega)
        have hyV2 : countGe S.w.b' V ≤ countGe S.w.b' 2 := countGe_antitone_nat S.w.b' (by omega)
        omega
    · omega
  refine trig_close_topTau_zero_allM_exp S.ctx (M := hs - 1) (α₀ := hs - 2) (β₀ := 1)
    (by omega) (by omega) (by omega) le_rfl (by omega) hlow hzo ?_
  have hcap := fitBdry_tau_uv_cap_ge S.w hs_le (U := hs - 1) (V := 2) (by omega) le_rfl (by omega)
  have hU1 : hs - 1 - 1 = hs - 2 := by omega
  rw [hU1, show (2 : ℕ) - 1 = 1 from rfl] at hcap
  have hP := S.open_Ea_prod (h := hs) (by omega) (by omega)
  have hA4 := open_A4 (f := layerW S.ctx.F hs - S.ctx.Δ) (by omega) S.hB2 hy2q (by omega) hs4
    (by omega) (by omega) (by omega) hP hcap
  have hif : (if 3 ≤ hs - 1 ∧ (hs - 2 = 1 ∨ (1 : ℕ) = 1) then 0 else 1) = 0 := if_pos ⟨by omega, Or.inr rfl⟩
  rw [hif, show hs - 1 + 1 = hs by omega]
  omega
end Erdos561
end Mod214
section Mod215
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma cb_hw3 {Δ W w x3 xh y2 : ℕ} (hgt : Δ < W) (hspec : (W - Δ) + w + 1 ≤ xh + y2)
    (hxa : xh ≤ x3) : w + 2 ≤ x3 + y2 := by omega
private lemma cb_T4c {w s c : ℕ} (hc : 1 ≤ c) : w + 1 ≤ c * (w + 1 - s) + s := by
  have := Nat.le_mul_of_pos_left (w + 1 - s) hc
  omega
private lemma cb_x2 {w b x2 x3 y2 : ℕ} (h3b : 3 * b ≤ 2 * w - 1) (hy2q : (2 + 1) * y2 ≤ 2 * w + 1 + b)
    (hw3 : w + 2 ≤ x3 + y2) (hx3 : x3 ≤ x2) (hw : 1 ≤ w) : 1 ≤ x2 ∧ 3 * b + 1 ≤ 2 * w ∧ 3 * y2 ≤ 2 * w + 1 + b := by
  omega
private lemma cb_y4q {w b y4 : ℕ} (h : (4 + 1) * y4 ≤ 2 * w + 1 + b) : 5 * y4 ≤ 2 * w + 1 + b := by
  omega
private lemma cb_neg {a b : ℕ} (h : ¬ a ≤ b + 1) : b + 1 < a := by omega
theorem Sub1Ctx.open_cb (S : Sub1Ctx) (T₄ M₄ M_2 : Finset ℕ) {e0 z2 z3 ktri S4 Z4 Y4 fM : ℕ}
    (hb_lt : S.w.b_star < 2 * (S.w.a'.length - 1))
    (hT4_mem : ∀ h, h ∈ T₄ ↔ h ∈ Finset.Icc 4 S.ctx.D ∧ ¬ IsZOCovered S.ctx h ∧
      layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1))
    (hM4_mem : ∀ h, h ∈ M₄ ↔ h ∈ Finset.Icc 4 S.ctx.D ∧ ¬ IsZOCovered S.ctx h ∧
      ¬ (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)))
    (hM4_eq : M₄ = M_2) (hM4_gt : ∀ h ∈ M₄, S.ctx.Δ < layerW S.ctx.F h)
    (hM2_spec : ∀ h ∈ M_2,
      (layerW S.ctx.F h - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' (h - 1) + countGe S.w.b' 2)
    (hM2_ne : M_2 ≠ ∅)
    (hZ : 2 * (S.w.b'.length - S.w.w_star + countGe S.w.a' 2 - 1) + (countGe S.w.b' 3 - z3) + S4 ≤
      2 * z2 + 1 + (S.w.b_star - 2 * (countGe S.w.a' 2 - 1)))
    (hfM : fM + S.w.a'.length + countGe S.w.a' 2 + 1 ≤ countGe S.w.b' 2)
    (hacc1 : 2 * (S.w.a'.length + S.w.b'.length - 1) +
      (countGe S.w.b' 2 - (z2 - min (S.w.a'.length - 1) z2)) + (countGe S.w.b' 3 - z3) + S4 +
        2 * ktri ≤ 2 * S.w.w_star + 1 + 2 * (e0 + z2))
    (hacc3 : S.w.a'.length + S.w.b'.length - 1 +
      2 * (countGe S.w.b' 2 - (z2 - min (S.w.a'.length - 1) z2)) + (countGe S.w.b' 3 - z3) + S4 +
        ktri ≤ 2 * S.w.w_star + 1 + e0 + z2)
    (hfs : e0 + 2 * z2 + z3 + Z4 + S.ctx.Bonus + S.w.w_star + 1 +
        T₄.card * (S.w.w_star + 1 - S.w.a'.length) <
      S.w.a'.length + S.w.b'.length + (layerW S.ctx.F 2 - S.ctx.Δ) + (layerW S.ctx.F 3 - S.ctx.Δ) +
        fM + Y4)
    (hY4_le : Y4 ≤ S4 + Z4) (hY4_T4c : 5 * Y4 ≤ 12 * (T₄.card * (S.w.w_star + 1 - S.w.a'.length)))
    (hsZ : S.w.a'.length - 1 ≤ z2)
    (hf2 : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.b'.length + countGe S.w.a' 2)
    (hf3z : layerW S.ctx.F 3 - S.ctx.Δ ≤ z3)
    (hf3 : (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + S.w.b'.length)
    (hwsy4 : S.w.w_star + 2 ≤ S.w.a'.length + countGe S.w.b' 4) :
    S.ctx.Goal := by
  have hD5 := S.ctx.hD5
  have ht := S.ht_gt
  have hsEa := S.hsx2x3
  have hx3 : countGe S.w.a' 3 ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by decide)
  have hy32 : countGe S.w.b' 3 ≤ countGe S.w.b' 2 := countGe_antitone_nat S.w.b' (by decide)
  have hy43 : countGe S.w.b' 4 ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by decide)
  have hy4q := cb_y4q (S.hy_q (V := 4) (by decide) (le_trans (by decide) hD5))
  have hs1 : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
  have hw3 : S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := by
    obtain ⟨h, hh⟩ := Finset.nonempty_iff_ne_empty.mpr hM2_ne
    have hhI := ((hM4_mem h).mp (hM4_eq ▸ hh)).1
    have hxa : countGe S.w.a' (h - 1) ≤ countGe S.w.a' 3 :=
      countGe_antitone_nat S.w.a' (Nat.le_sub_of_add_le (Finset.mem_Icc.mp hhI).1)
    exact cb_hw3 (hM4_gt h (hM4_eq ▸ hh)) (hM2_spec h hh) hxa
  obtain ⟨hx2, h3b, hy2q⟩ := cb_x2 S.h3b (S.hy_q (V := 2) (by decide) (le_trans (by decide) hD5)) hw3 hx3
    (le_trans hs1 (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hsEa)))
  have hT4 : T₄ = ∅ := by
    by_contra hne
    have hc : 1 ≤ T₄.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    exact open_A1 h3b hx3 hy2q hw3 hY4_le hZ hfM hacc1 hfs hf2
      hf3z ht hx2 hs1 (cb_T4c hc)
  have ht1 : countGe S.w.a' 2 + countGe S.w.b' 2 ≤ S.w.b'.length + 1 := by
    by_contra hneg
    exact open_A2 hy2q hy32 hy43 hY4_le hY4_T4c hZ hfM hacc1 hfs hsZ
      hf2 hf3z hwsy4 hb_lt ht hx2 (cb_neg hneg)
  have ht2 : S.w.a'.length + countGe S.w.b' 4 ≤ S.w.b'.length + 1 := by
    by_contra hneg
    exact open_A3 hx3 hsEa hy4q hy43 hY4_le hfM hacc3 hfs
      hf2 hf3
      hb_lt hsZ ht (cb_neg hneg)
  refine S.open_topTau_close M_2 hb_lt ?_ ?_ (Finset.nonempty_iff_ne_empty.mpr hM2_ne) hf2 hf3 ht1 ht2
  · intro h hh hnot
    by_cases hss : layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)
    · have hmem : h ∈ T₄ := (hT4_mem h).mpr ⟨hh, hnot, hss⟩
      rw [hT4] at hmem; exact absurd hmem (Finset.notMem_empty h)
    · exact hM4_eq ▸ (hM4_mem h).mpr ⟨hh, hnot, hss⟩
  · intro h hh
    have hh4 : h ∈ M₄ := hM4_eq ▸ hh
    obtain ⟨hhI, hnot, _⟩ := (hM4_mem h).mp hh4
    exact ⟨hhI, hnot, hM4_gt h hh4, hM2_spec h hh⟩
end Erdos561
end Mod215
section Mod216
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma nat_ss_of_f {W Δ w s y : ℕ} (_hs : 1 ≤ s) (h : (W - Δ) + w + 1 ≤ s + y) :
    W + w ≤ Δ + (s + y - 1) := by omega
private lemma nat_not_ss_of_gt {W Δ w s y : ℕ} (hs : s ≤ w) (hgt : Δ + (y - (w + 1 - s)) < W) :
    ¬ (W + w ≤ Δ + (s + y - 1)) := by omega
private lemma nat_f3_22_of_gt {W Δ w x y : ℕ} (hgt : Δ < W) (hle : W + w ≤ Δ + (x + y - 1)) :
    (W - Δ) + w + 1 ≤ x + y := by omega
set_option maxHeartbeats 350000 in
theorem fitBdry_sub1_close_open (S : Sub1Ctx) {h₁ : ℕ}
    (hh₁ : h₁ ∈ Finset.Icc 3 S.ctx.D) (hnotZO₁ : ¬ IsZOCovered S.ctx h₁)
    (hgt₁ : S.ctx.Δ + (countGe S.w.b' h₁ - (S.w.w_star + 1 - S.w.a'.length)) < layerW S.ctx.F h₁) :
    S.ctx.Goal := by
  have hh₁_2 : h₁ ∈ Finset.Icc 2 S.ctx.D := by
    have := Finset.mem_Icc.mp hh₁; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  by_cases hb_ge : 2 * (S.w.a'.length - 1) ≤ S.w.b_star
  · exact S.bstar_ge_2s_close hh₁_2 hnotZO₁ hgt₁ hb_ge
  · push Not at hb_ge
    have hD5 := S.ctx.hD5
    have h3b : 3 * S.w.b_star + 1 ≤ 2 * S.w.w_star := by have := S.h3b; have := S.hb4; omega
    have h3b_le : 3 * S.w.b_star ≤ 2 * S.w.w_star := le_of_lt h3b
    have hB2 := S.hB2
    have hb4 := S.hb4
    have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
    have hx2_le_s := S.hx2_le_s
    have hx3_le_x2 : countGe S.w.a' 3 ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by decide)
    have hsEa := S.hsx2x3
    have hy2_q2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
    have hy3_q3 := S.hy_q (by decide : 2 ≤ 3) (by omega)
    have hy4_q4 := S.hy_q (by decide : 2 ≤ 4) (by omega)
    have hy3_le_y2 : countGe S.w.b' 3 ≤ countGe S.w.b' 2 := countGe_antitone_nat S.w.b' (by decide)
    have hy4_le_y3 : countGe S.w.b' 4 ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by decide)
    set T₄ := (Finset.Icc 4 S.ctx.D).filter (fun h => ¬ IsZOCovered S.ctx h ∧
      layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1))
    set M₄ := (Finset.Icc 4 S.ctx.D).filter (fun h => ¬ IsZOCovered S.ctx h ∧
      ¬ (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)))
    have hT4_sub : T₄ ⊆ Finset.Icc 4 S.ctx.D := Finset.filter_subset ..
    have hM4_sub : M₄ ⊆ Finset.Icc 4 S.ctx.D := Finset.filter_subset ..
    have hdisj_TM : Disjoint T₄ M₄ := by
      rw [Finset.disjoint_left]; intro h h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    by_cases hM4_empty_f2 : M₄ = ∅ ∧
        layerW S.ctx.F 2 + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' 2 - 1)
    · obtain ⟨hM4_0, hf2_ss⟩ := hM4_empty_f2
      have h4_ss : ∀ h ∈ Finset.Icc 4 S.ctx.D, ¬ IsZOCovered S.ctx h →
          layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1) := by
        intro h hh hnot; by_contra hviol
        exact Finset.notMem_empty h (hM4_0 ▸ Finset.mem_filter.mpr ⟨hh, hnot, hviol⟩)
      have hh₁_eq3 : h₁ = 3 := by
        by_contra hne3
        have hh₁4 : h₁ ∈ Finset.Icc 4 S.ctx.D := by
          have := Finset.mem_Icc.mp hh₁; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        have := h4_ss h₁ hh₁4 hnotZO₁; omega
      subst hh₁_eq3
      have hf3_le : layerW S.ctx.F 3 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 2 + countGe S.w.b' 2 - 1) := by
        obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
          fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB hh₁_2 hnotZO₁
        by_cases hU1 : U3 = 1
        · have hV3' : V3 = 3 := by omega
          rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3; omega
        · have hU2 : U3 = 2 := by omega
          have hV2 : V3 = 2 := by omega
          rw [hU2, hV2] at hle3; exact hle3
      exact fitBdry_sub1_Mbad3_close S.ctx S.htop S.w S.hfitA S.hb_notfit S.ht_gt S.hb4
        S.hnoRedFB S.hy_le_q hf2_ss hf3_le hgt₁ h4_ss
    by_contra hnotGoal
    change ¬ ((∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h) + S.ctx.need ≤ S.ctx.G.edgeSet.ncard) at hnotGoal
    push Not at hnotGoal
    have hE_gt : S.ctx.D * S.ctx.Δ + S.ctx.Bonus + S.ctx.H.edgeSet.ncard <
        ∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h := by
      have he : S.ctx.D * S.ctx.Δ + S.ctx.E_const + S.ctx.H.edgeSet.ncard ≤ S.ctx.G.edgeSet.ncard := S.ctx.he_tot
      have hBonus : S.ctx.need + S.ctx.Bonus = S.ctx.E_const := by
        have := S.ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
      omega
    obtain ⟨Z, Z₃, z, E_tri, hZ3_sub, hz3_eq, hH₀_deg, hZ_ge2, hz2_eq, he_peel, h2tau,
      hEtri_sub, hEtri_spec, htau_le_z, hhit_le_z⟩ :=
      peel_deg_gt_1_layers_z2_tri (by omega : 3 ≤ S.ctx.D) S.ctx.H S.ctx.hdegH
    have hx2_le_z2 : countGe S.w.a' 2 ≤ Z.card := fitBdry_x2_le_Z_card S.w S.hb_notfit Z hH₀_deg
    have hz3_le_z2 : z 3 ≤ Z.card := by rw [← hz3_eq]; exact Finset.card_le_card hZ3_sub
    have hf2_dich := sub1_layer2_dichotomy S z htau_le_z
    have hf3_tri := sub1_layer3_trichotomy S z htau_le_z
    set M_2 := M₄.filter (fun h =>
      (layerW S.ctx.F h - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' (h - 1) + countGe S.w.b' 2 ∧
      S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2)
    set M_ge3 := M₄ \ M_2
    have hM2_sub : M_2 ⊆ M₄ := Finset.filter_subset ..
    have hMge3_sub : M_ge3 ⊆ M₄ := Finset.sdiff_subset
    have hM4_gt : ∀ h ∈ M₄, S.ctx.Δ < layerW S.ctx.F h := fun h hh => by
      have h1 := Finset.mem_filter.mp hh
      by_contra hle; exact h1.2.1 ⟨0, h - 1, by have := (Finset.mem_Icc.mp h1.1).1; omega, Or.inl rfl, by omega⟩
    have hMge3_spec : ∀ h ∈ M_ge3,
        (h = 4 ∧ (layerW S.ctx.F 4 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 3 ∧
          layerW S.ctx.F 4 - S.ctx.Δ ≤ z 3 ∧ S.w.w_star + 2 ≤ countGe S.w.a' 2 + countGe S.w.b' 3) ∨
        (h = 5 ∧ (layerW S.ctx.F 5 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 4 ∧
          S.w.w_star + 2 ≤ countGe S.w.a' 2 + countGe S.w.b' 3) := by
      intro h hh
      have hhM4 := hMge3_sub hh
      have hnotM2 := (Finset.mem_sdiff.mp hh).2
      have hmf := Finset.mem_filter.mp hhM4
      have hpos_h := hM4_gt h hhM4
      rcases S.viol_classify hmf.1 hmf.2.1 hmf.2.2 with ⟨rfl, hle4, htau4⟩ | ⟨rfl, hle5, _⟩ | ⟨hleM, hx3y2⟩
      · have htau_le : tauAB S.ctx.H 1 2 ≤ z 3 :=
          le_trans (tauAB_le_of_le_d S.ctx.H (Nat.zero_le 1) le_rfl)
            (htau_le_z 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 0 2 rfl (Or.inl rfl))
        exact Or.inl ⟨rfl, by omega, by omega, by omega⟩
      · exact Or.inr ⟨rfl, by omega, by omega⟩
      · exfalso; exact hnotM2 (Finset.mem_filter.mpr ⟨hhM4, by omega, hx3y2⟩)
    have hx2_pos : 1 ≤ countGe S.w.a' 2 := by
      by_cases hM4ne : M₄.Nonempty
      · obtain ⟨h, hh⟩ := hM4ne
        by_cases hh2 : h ∈ M_2
        · have := (Finset.mem_filter.mp hh2).2.2; omega
        · have hge := hMge3_spec h (Finset.mem_sdiff.mpr ⟨hh, hh2⟩)
          rcases hge with ⟨_, _, _, hw⟩ | ⟨_, _, hw⟩ <;> omega
      · have hM4_0 : M₄ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM4ne
        have hh₁_eq3 : h₁ = 3 := by
          by_contra hne3
          have hh₁4 : h₁ ∈ Finset.Icc 4 S.ctx.D := by
            have := Finset.mem_Icc.mp hh₁; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
          exact Finset.notMem_empty h₁ (hM4_0 ▸ Finset.mem_filter.mpr ⟨hh₁4, hnotZO₁, by omega⟩)
        subst hh₁_eq3
        obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
          fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB hh₁_2 hnotZO₁
        by_cases hU1 : U3 = 1
        · have hV3' : V3 = 3 := by omega
          rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3; omega
        · have hU2 : U3 = 2 := by omega
          have hV2 : V3 = 2 := by omega
          rw [hU2, hV2] at hle3; omega
    have hT34_sub : insert 3 T₄ ⊆ Finset.Icc 2 S.ctx.D := fun h hh => by
      rcases Finset.mem_insert.mp hh with rfl | hh4
      · exact Finset.mem_Icc.mpr ⟨by decide, by omega⟩
      · have := Finset.mem_Icc.mp (hT4_sub hh4); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hT234_sub : insert 2 (insert 3 T₄) ⊆ Finset.Icc 2 S.ctx.D := fun h hh => by
      rcases Finset.mem_insert.mp hh with rfl | hh34
      · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      · exact hT34_sub hh34
    have h3_not_T4 : 3 ∉ T₄ := fun h => by have := (Finset.mem_Icc.mp (hT4_sub h)).1; omega
    have h2_not_3T4 : 2 ∉ insert 3 T₄ := fun h => by
      rcases Finset.mem_insert.mp h with h23 | hh4
      · omega
      · have := (Finset.mem_Icc.mp (hT4_sub hh4)).1; omega
    obtain ⟨k_tri, hktri_or, _, hacc1_raw, _, hacc3_raw⟩ :=
      fitBdry_blue_accounting_noBstar_tri S.w S.hb_notfit hb_ge Z Z₃ z E_tri hZ3_sub hH₀_deg hZ_ge2
        hEtri_sub hEtri_spec hhit_le_z (insert 2 (insert 3 T₄)) hT234_sub S.ht_gt
    rw [Finset.sum_insert h2_not_3T4, Finset.sum_insert h3_not_T4] at hacc1_raw hacc3_raw
    have hmin2 : min (z 2) (Z.card - min (S.w.a'.length - 1) Z.card) =
        Z.card - min (S.w.a'.length - 1) Z.card := by
      rw [hz2_eq]; exact min_eq_right (Nat.sub_le ..)
    rw [hmin2] at hacc1_raw hacc3_raw
    have hZ_unif_raw := fitBdry_Z_card_tight_unified S.w S.ht_gt hx2_pos Z z hH₀_deg hZ_ge2
      hhit_le_z (insert 3 T₄) hT34_sub
    rw [Finset.sum_insert h3_not_T4, ← add_assoc] at hZ_unif_raw
    have h2tau' : 2 * tauAB S.ctx.H 1 1 ≤ Z.card + z 3 + E_tri.card := h2tau
    have hktri_or' : k_tri = E_tri.card ∨ 2 * (S.w.a'.length - 1) ≤ 2 * k_tri + 2 * z 3 + S.w.b_star := by
      rw [hz3_eq] at hktri_or; exact hktri_or
    obtain ⟨hfe'_raw, hfs'_raw⟩ := sub1_layer_sum_ineqs S Z z T₄ M₄ hT4_sub hM4_sub hdisj_TM
      (fun h hh => (Finset.mem_filter.mp hh).2.2)
      (fun h hhI hnotT hnotM => by
        by_contra hnotZO
        by_cases hss : layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)
        · exact hnotT (Finset.mem_filter.mpr ⟨hhI, hnotZO, hss⟩)
        · exact hnotM (Finset.mem_filter.mpr ⟨hhI, hnotZO, hss⟩))
      hz2_eq he_peel htau_le_z hE_gt
    set S4 := ∑ h ∈ T₄, (countGe S.w.b' h - z h)
    set S4_raw := ∑ h ∈ T₄, (countGe S.w.b' h - min (z h) (Z.card - min (S.w.a'.length - 1) Z.card))
    set Z4 := ∑ h ∈ T₄, z h
    set Y4 := ∑ h ∈ T₄, countGe S.w.b' h
    set T4c := T₄.card * (S.w.w_star + 1 - S.w.a'.length)
    have hfe' : Z.card + z 3 + Z4 + S.ctx.Bonus + T4c <
        (layerW S.ctx.F 2 - S.ctx.Δ) + (layerW S.ctx.F 3 - S.ctx.Δ) +
          (∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ)) + Y4 := hfe'_raw
    have hfs' : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + Z4 + S.ctx.Bonus +
        S.w.w_star + 1 + T4c < S.w.a'.length + S.w.b'.length + (layerW S.ctx.F 2 - S.ctx.Δ) +
          (layerW S.ctx.F 3 - S.ctx.Δ) + (∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ)) + Y4 := hfs'_raw
    have hS4_le : S4 ≤ S4_raw :=
      Finset.sum_le_sum (fun h _ => Nat.sub_le_sub_left (min_le_left ..) _)
    have hy3_sub_le : countGe S.w.b' 3 - z 3 ≤
        countGe S.w.b' 3 - min (z 3) (Z.card - min (S.w.a'.length - 1) Z.card) :=
      Nat.sub_le_sub_left (min_le_left ..) _
    have hY4_le : Y4 ≤ S4 + Z4 := by
      calc Y4 = ∑ h ∈ T₄, countGe S.w.b' h := rfl
        _ ≤ ∑ h ∈ T₄, ((countGe S.w.b' h - z h) + z h) := Finset.sum_le_sum (fun _ _ => by omega)
        _ = S4 + Z4 := Finset.sum_add_distrib
    have hY4_mul : Y4 ≤ T₄.card * countGe S.w.b' 4 := by
      calc Y4 ≤ ∑ _h ∈ T₄, countGe S.w.b' 4 :=
            Finset.sum_le_sum (fun h hh => countGe_antitone_nat S.w.b' (Finset.mem_Icc.mp (hT4_sub hh)).1)
        _ = T₄.card * countGe S.w.b' 4 := by rw [Finset.sum_const, smul_eq_mul]
    have hT4_cases := nat_T4_cases (Y4 := Y4) (S4 := S4) (Z4 := Z4) (T4c := T4c) (s := S.w.a'.length)
      T₄ hT4_sub rfl hy4_q4
      (fun h hh => countGe_antitone_nat S.w.b' (Finset.mem_Icc.mp (hT4_sub hh)).1)
      rfl (by omega) (fun h0 => ⟨by dsimp only [S4]; rw [h0, Finset.sum_empty],
        by dsimp only [Z4]; rw [h0, Finset.sum_empty]⟩)
    have hh₀_Tc : S.h₀ ∈ Finset.Icc 4 S.ctx.D → S.w.w_star + 1 ≤ S.w.a'.length + T4c := fun hh₀I => by
      have hWh₀ := S.w.hWh_sub_Δ.1
      have hWh₀_gt : S.ctx.Δ < layerW S.ctx.F S.h₀ := by
        by_contra hle0; exact S.hnotZO₀ ⟨0, S.h₀ - 1, by have := (Finset.mem_Icc.mp hh₀I).1; omega, Or.inl rfl, by omega⟩
      have hv_eq : S.w.v = S.h₀ := by have := S.w.huv; have := S.hu1; omega
      have hx_len : S.w.x_u = S.w.a'.length := by
        dsimp only [TrappedWitness.x_u]; rw [S.hu1, countGe_one_eq_length S.w.ha']
      have hy_eq : S.w.y_v = countGe S.w.b' S.h₀ := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
      have hmemT4 : S.h₀ ∈ T₄ := Finset.mem_filter.mpr ⟨hh₀I, S.hnotZO₀, by omega⟩
      have hc1 : 1 ≤ T₄.card := Finset.card_pos.mpr ⟨S.h₀, hmemT4⟩
      have hmul : S.w.w_star + 1 - S.w.a'.length ≤ T4c := Nat.le_mul_of_pos_left _ hc1
      omega
    have hTc_eq : T4c = T₄.card * (S.w.w_star + 1 - S.w.a'.length) := rfl
    have hacc1 : 2 * (S.w.a'.length + S.w.b'.length - 1) +
        (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card)) +
        (countGe S.w.b' 3 - z 3) + S4 + 2 * k_tri ≤
        2 * S.w.w_star + 1 + 2 * ((deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card) := by
      refine le_trans ?_ hacc1_raw
      rw [add_assoc (2 * (S.w.a'.length + S.w.b'.length - 1)), add_assoc (2 * (S.w.a'.length + S.w.b'.length - 1)), add_assoc (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card))]
      exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.add_le_add hy3_sub_le hS4_le) _) _) _
    have hacc3 : S.w.a'.length + S.w.b'.length - 1 +
        2 * (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card)) +
        (countGe S.w.b' 3 - z 3) + S4 + k_tri ≤
        2 * S.w.w_star + 1 + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card := by
      refine le_trans ?_ hacc3_raw
      have h2m : ∀ a b : ℕ, a + 2 * b = a + b + b := fun _ _ => by ring
      rw [h2m (S.w.a'.length + S.w.b'.length - 1), add_assoc (S.w.a'.length + S.w.b'.length - 1 + _), add_assoc (S.w.a'.length + S.w.b'.length - 1 + _), add_assoc (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card))]
      exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.add_le_add hy3_sub_le hS4_le) _) _) _
    clear S4_raw hacc1_raw hacc3_raw hS4_le hy3_sub_le
    have hS11 := fitBdry_tau11_S11_red S.w hx2_pos
      (by have hK := S.w.hK_card; have hf := S.hfitA; linarith only [hK, hf, hsEa, hx2_le_s])
    have hM2_sum_le : M_2 = ∅ ∨
        ((∑ h ∈ M_2, (layerW S.ctx.F h - S.ctx.Δ)) + S.w.a'.length + countGe S.w.a' 2 + 1 ≤ countGe S.w.b' 2 ∧
          S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2) := by
      by_cases h0 : M_2 = ∅
      · exact Or.inl h0
      · right
        obtain ⟨h, hh⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        have hx3y2 := (Finset.mem_filter.mp hh).2.2
        have hM2_le : ∀ k ∈ M_2, layerW S.ctx.F k + S.w.w_star ≤
            S.ctx.Δ + (countGe S.w.a' (k - 1) + countGe S.w.b' 2 - 1) := fun k hk => by
          have := (Finset.mem_filter.mp hk).2.1
          have := hM4_gt k (hM2_sub hk); omega
        have hsum := (S.sum_M24_card_le M_2 (Finset.Subset.trans hM2_sub hM4_sub)
          (fun k hk => hM4_gt k (hM2_sub hk)) hM2_le).1
        have hcard1 : 1 ≤ M_2.card := Finset.card_pos.mpr ⟨h, hh⟩
        have h1mul : S.w.w_star + 1 - countGe S.w.b' 2 ≤ M_2.card * (S.w.w_star + 1 - countGe S.w.b' 2) :=
          Nat.le_mul_of_pos_left _ hcard1
        have hy2_le : countGe S.w.b' 2 ≤ S.w.w_star + 1 := by linarith only [hy2_q2, h3b, hb4]
        have hcan := Nat.sub_add_cancel hy2_le
        exact ⟨by linarith only [hsum, h1mul, hcan], hx3y2⟩
    by_cases hMge3 : M_ge3.Nonempty
    · have hw_x2y3 : S.w.w_star + 2 ≤ countGe S.w.a' 2 + countGe S.w.b' 3 := by
        obtain ⟨h, hh⟩ := hMge3
        rcases hMge3_spec h hh with ⟨_, _, _, hw⟩ | ⟨_, _, hw⟩ <;> exact hw
      have hbx_lt : S.w.b_star ≤ 2 * (countGe S.w.a' 2 - 1) := by
        have hx1 := Nat.sub_add_cancel hx2_pos
        linarith only [hw_x2y3, hy3_q3, h3b, hx1]
      have hZt3_raw : 2 * (S.w.b'.length - S.w.w_star + countGe S.w.a' 2 - 1) +
          (countGe S.w.b' 3 - z 3) + S4 ≤ 2 * Z.card + 1 := by
        have h := hZ_unif_raw
        rw [Nat.sub_eq_zero_of_le hbx_lt, add_zero] at h
        exact h
      obtain ⟨hZt3, hZt3b⟩ := nat_zt3_no_sub S.ht_gt hx2_pos hZt3_raw
      have hY4_T4c : 5 * Y4 ≤ 8 * T4c := by
        have hper : 5 * countGe S.w.b' 4 ≤ 8 * (S.w.w_star + 1 - S.w.a'.length) := by
          have hs_can := Nat.sub_add_cancel (show S.w.a'.length ≤ S.w.w_star + 1 by linarith only [hsEa])
          linarith only [hy4_q4, hy3_q3, hw_x2y3, hx2_le_s, h3b, hsEa, hs_can]
        calc 5 * Y4 ≤ 5 * (T₄.card * countGe S.w.b' 4) := Nat.mul_le_mul_left 5 hY4_mul
          _ = T₄.card * (5 * countGe S.w.b' 4) := by ring
          _ ≤ T₄.card * (8 * (S.w.w_star + 1 - S.w.a'.length)) := Nat.mul_le_mul_left _ hper
          _ = 8 * T4c := by rw [hTc_eq]; ring
      have hT4c_or : Y4 = 0 ∨ S.w.w_star + 1 ≤ S.w.a'.length + T4c := by
        rcases hT4_cases with ⟨hY0, _, _⟩ | ⟨_, hTc1⟩ | hTc2
        · exact Or.inl hY0
        · exact Or.inr (by linarith only [hTc1])
        · exact Or.inr (by linarith only [hTc2, hsEa])
      set f4 := if 4 ∈ M_ge3 then layerW S.ctx.F 4 - S.ctx.Δ else 0
      set f5 := if 5 ∈ M_ge3 then layerW S.ctx.F 5 - S.ctx.Δ else 0
      set fM := ∑ h ∈ M_2, (layerW S.ctx.F h - S.ctx.Δ)
      have hM4_eq : ∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ) = f4 + f5 + fM := by
        have h1 := Finset.sum_sdiff (f := fun h => layerW S.ctx.F h - S.ctx.Δ) hM2_sub
        have hsub45 : M_ge3 ⊆ {4, 5} := fun h hh => by
          rcases hMge3_spec h hh with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _⟩ <;> simp
        have hge3_eq : ∑ h ∈ M_ge3, (layerW S.ctx.F h - S.ctx.Δ) = f4 + f5 := by
          have h2 : ∑ h ∈ M_ge3, (layerW S.ctx.F h - S.ctx.Δ) =
              ∑ h ∈ ({4, 5} : Finset ℕ), if h ∈ M_ge3 then layerW S.ctx.F h - S.ctx.Δ else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub45]
          rw [h2, Finset.sum_pair (by decide)]
        change (∑ h ∈ M_ge3, _) + fM = _ at h1
        rw [← h1, hge3_eq]
      rw [hM4_eq] at hfe' hfs'
      have hf4_le : f4 = 0 ∨ (f4 + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 3 ∧ f4 ≤ z 3) := by
        by_cases h4 : 4 ∈ M_ge3
        · right; simp only [f4, if_pos h4]
          rcases hMge3_spec 4 h4 with ⟨_, hle, hz, _⟩ | ⟨h45, _, _⟩
          · exact ⟨hle, hz⟩
          · omega
        · left; simp only [f4, if_neg h4]
      have hf5_le : f5 = 0 ∨ f5 + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 4 := by
        by_cases h5 : 5 ∈ M_ge3
        · right; simp only [f5, if_pos h5]
          rcases hMge3_spec 5 h5 with ⟨h54, _, _, _⟩ | ⟨_, hle, _⟩
          · omega
          · exact hle
        · left; simp only [f5, if_neg h5]
      have hfM_le : fM = 0 ∨ (fM + S.w.a'.length + countGe S.w.a' 2 + 1 ≤ countGe S.w.b' 2 ∧
          S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 ≤ S.w.w_star ∧
          countGe S.w.a' 3 ≤ countGe S.w.a' 2) := by
        rcases hM2_sum_le with h0 | ⟨hle, _⟩
        · left; simp only [fM, h0, Finset.sum_empty]
        · exact Or.inr ⟨hle, hsEa, hx3_le_x2⟩
      exact sub1_Mge3_gen_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
        (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) (countGe S.w.b' 3) (countGe S.w.b' 4)
        S.ctx.Bonus (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) k_tri S4 Z4 Y4 T4c
        (layerW S.ctx.F 2 - S.ctx.Δ) (layerW S.ctx.F 3 - S.ctx.Δ) f4 f5 fM
        h3b hB2 hx2_pos hx2_le_s hsEa S.ht_gt hy2_q2 hy3_q3 hy4_q4 hy3_le_y2 hy4_le_y3 hw_x2y3
        hY4_le hz3_le_z2 hY4_T4c hT4c_or
        (hf2_dich.imp id (fun h => ⟨hz2_eq ▸ h.2.1, h.2.2.1⟩))
        (hf3_tri.imp id (Or.imp id (fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.imp id (fun h' => ⟨h'.1, hh₀_Tc h'.2⟩)⟩)))
        hf4_le hf5_le hfM_le hx3_le_x2
        hZt3 hZt3b hacc1 hacc3 (by linarith only [hfe']) (by linarith only [hfs'])
    · have hMge3_0 : M_ge3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMge3
      have hM4_eq_M2 : M₄ = M_2 := by
        apply Finset.Subset.antisymm _ hM2_sub
        intro h hh; by_contra hnot; exact Finset.notMem_empty h (hMge3_0 ▸ Finset.mem_sdiff.mpr ⟨hh, hnot⟩)
      by_cases hM2_0 : M_2 = ∅
      · have hM4_0 : M₄ = ∅ := hM4_eq_M2.trans hM2_0
        have hnot_f2 : ¬ ((layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2) :=
          fun hf2' => hM4_empty_f2 ⟨hM4_0, nat_ss_of_f hs_pos hf2'⟩
        rcases hf2_dich with hf2' | ⟨_, hf2_z, hf2_21, hw_sy3⟩
        · exact False.elim (hnot_f2 hf2')
        · have hs_le : S.w.a'.length ≤ S.w.w_star := by linarith only [hsEa]
          have hh₁_eq3 : h₁ = 3 := by
            by_contra hne3
            have hh₁3 := (Finset.mem_Icc.mp hh₁).1
            have hh₁4 : h₁ ∈ Finset.Icc 4 S.ctx.D :=
              Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh₁).2⟩
            exact Finset.notMem_empty h₁ (hM4_0 ▸ Finset.mem_filter.mpr ⟨hh₁4, hnotZO₁, nat_not_ss_of_gt hs_le hgt₁⟩)
          subst hh₁_eq3
          have hf3_22 : (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 2 := by
            obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
              fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB hh₁_2 hnotZO₁
            by_cases hU1 : U3 = 1
            · have hV3' : V3 = 3 := by linarith only [hU1, hV3, hUV3]
              rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3
              exact False.elim (nat_not_ss_of_gt hs_le hgt₁ hle3)
            · have hU2 : U3 = 2 := by omega
              have hV2 : V3 = 2 := by linarith only [hU2, hUV3]
              rw [hU2, hV2] at hle3
              exact nat_f3_22_of_gt (lt_of_le_of_lt (Nat.le_add_right _ _) hgt₁) hle3
          have hM4_sum0 : ∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ) = 0 := by rw [hM4_0, Finset.sum_empty]
          rw [hM4_sum0, add_zero] at hfe' hfs'
          exact sub1_ZO2_m1_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
            (countGe S.w.a' 2) (countGe S.w.b' 2) (countGe S.w.b' 3) S.ctx.Bonus
            (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
            E_tri.card k_tri S4 Z4 Y4 T4c (layerW S.ctx.F 2 - S.ctx.Δ) (layerW S.ctx.F 3 - S.ctx.Δ)
            h3b_le hB2 hx2_pos hx2_le_s (by linarith only [hsEa]) S.ht_gt hb_ge hy2_q2 hy3_q3 hw_sy3
            hY4_le hT4_cases hS11 h2tau' hktri_or' (hz2_eq ▸ hf2_z) hf2_21 hf3_22 hZ_unif_raw hacc1 hacc3
            (by linarith only [hfe']) (by linarith only [hfs'])
      · rcases hM2_sum_le with h0 | ⟨hfM, hw_x3y2⟩
        · exact False.elim (hM2_0 h0)
        · rw [hM4_eq_M2] at hfe' hfs'
          rcases hf3_tri with hf3_22 | hf3_other
          · rcases hf2_dich with hf2_ss | ⟨_, hf2_z, hf2_21, hw_sy3⟩
            · have hacc1_drop : 2 * (S.w.a'.length + S.w.b'.length - 1) +
                  (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card)) + S4 + 2 * k_tri ≤
                  2 * S.w.w_star + 1 + 2 * ((deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card) := by
                linarith only [hacc1]
              have hacc3_drop : S.w.a'.length + S.w.b'.length - 1 +
                  2 * (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card)) + S4 + k_tri ≤
                  2 * S.w.w_star + 1 + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card := by
                linarith only [hacc3]
              have hf_comb : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + Z4 + S.ctx.Bonus +
                  3 * S.w.w_star + 3 + T4c < (S.w.a'.length + S.w.b'.length - 1) + 3 * countGe S.w.b' 2 + Y4 := by
                have hst1 : 1 ≤ S.w.a'.length + S.w.b'.length := by linarith only [hs_pos]
                linarith only [hfs', hf2_ss, hf3_22, hfM, Nat.sub_add_cancel hst1]
              exact sub1_M2_ge2_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
                (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) S.ctx.Bonus
                (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
                E_tri.card k_tri S4 Z4 Y4 T4c
                h3b_le hB2 hx2_le_s hx3_le_x2 hsEa hb_ge hy2_q2 hw_x3y2 hY4_le hT4_cases
                hS11 h2tau' hktri_or' hx2_le_z2 hacc1_drop hacc3_drop hf_comb
            · set f_mid := (layerW S.ctx.F 3 - S.ctx.Δ) + ∑ h ∈ M_2, (layerW S.ctx.F h - S.ctx.Δ) with hf_mid_def
              have hfm2 : f_mid + S.w.a'.length + S.w.w_star + 2 ≤ 2 * countGe S.w.b' 2 := by
                linarith only [hf_mid_def, hf3_22, hfM]
              exact sub1_ZO2_m2_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
                (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) (countGe S.w.b' 3) S.ctx.Bonus
                (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
                E_tri.card k_tri S4 Z4 Y4 T4c (layerW S.ctx.F 2 - S.ctx.Δ) f_mid
                h3b_le hB2 hx2_pos hx2_le_s hx3_le_x2 hsEa S.ht_gt hb_ge hy2_q2 hy3_q3
                hw_sy3 hw_x3y2 hY4_le hT4_cases hS11 h2tau' hktri_or' (hz2_eq ▸ hf2_z) hf2_21 hfm2
                hZ_unif_raw hacc1 hacc3 (by linarith only [hf_mid_def, hfe']) (by linarith only [hf_mid_def, hfs'])
          · have hY4_T4c : 5 * Y4 ≤ 12 * T4c := by
              have hper : 5 * countGe S.w.b' 4 ≤ 12 * (S.w.w_star + 1 - S.w.a'.length) := by
                have hs_can := Nat.sub_add_cancel (show S.w.a'.length ≤ S.w.w_star + 1 by linarith only [hsEa])
                linarith only [hy4_q4, hy2_q2, hw_x3y2, hx3_le_x2, h3b, hsEa, hs_can]
              calc 5 * Y4 ≤ 5 * (T₄.card * countGe S.w.b' 4) := Nat.mul_le_mul_left 5 hY4_mul
                _ = T₄.card * (5 * countGe S.w.b' 4) := by ring
                _ ≤ T₄.card * (12 * (S.w.w_star + 1 - S.w.a'.length)) := Nat.mul_le_mul_left _ hper
                _ = 12 * T4c := by rw [hTc_eq]; ring
            have harith := fun (P : Prop) => @sub1_M24_f3other_arith P S.w.w_star S.w.b_star
              S.w.a'.length S.w.b'.length (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2)
              (countGe S.w.b' 3) (countGe S.w.b' 4) S.ctx.Bonus (deleteVertsEdges S.ctx.H Z).edgeSet.ncard
              Z.card (z 3) k_tri S4 Z4 Y4 T4c (layerW S.ctx.F 2 - S.ctx.Δ) (layerW S.ctx.F 3 - S.ctx.Δ)
              (∑ h ∈ M_2, (layerW S.ctx.F h - S.ctx.Δ))
              h3b hB2 hx2_pos hx2_le_s hx3_le_x2 hsEa S.ht_gt hy2_q2 hy3_q3 hy4_q4
              hy3_le_y2 hy4_le_y3 hw_x3y2 hY4_le hY4_T4c hx2_le_z2 hz3_le_z2 hZ_unif_raw
              (hf2_dich.imp id (fun h => ⟨hz2_eq ▸ h.2.1, h.2.2.1⟩))
            rcases hf3_other with hf3_13 | ⟨_, hf3z, hf3t, hor⟩
            · exact harith False (Or.inl hf3_13) hfM hacc1 hacc3 hfe' hfs' (fun h _ _ => h)
            · by_cases hf2ss : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2
              · exact harith True (Or.inr ⟨trivial, hf3z, hf3t, Or.inl hf2ss⟩) hfM hacc1 hacc3 hfe' hfs'
                  (fun _ hnf _ => hnf hf2ss)
              · by_cases hsZ : S.w.a'.length - 1 ≤ Z.card
                · exact not_lt_of_ge (S.open_cb T₄ M₄ M_2 hb_ge (fun _ => Finset.mem_filter)
                    (fun _ => Finset.mem_filter) hM4_eq_M2 hM4_gt (fun _ hh => (Finset.mem_filter.mp hh).2.1)
                    hM2_0 hZ_unif_raw hfM hacc1 hacc3 hfs' hY4_le hY4_T4c hsZ
                    (hf2_dich.resolve_left hf2ss).2.2.1 hf3z hf3t (hor.resolve_left hf2ss).1) hnotGoal
                · exact harith True (Or.inr ⟨trivial, hf3z, hf3t, Or.inr (hor.resolve_left hf2ss).1⟩)
                    hfM hacc1 hacc3 hfe' hfs' (fun _ _ h => absurd h hsZ)
end Erdos561
end Mod216
section Mod217
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma swap_swap_eq (ctx : CaseIICtx) : ctx.swap.swap = ctx := by
  have hS_inv : (ctx.S.image (fun y => ctx.d - y)).image (fun y => ctx.d - y) = ctx.S := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hzd := ctx.hS z hz
      have heq : ctx.d - (ctx.d - z) = z := by omega
      rwa [heq]
    · intro hx
      have hxd := ctx.hS x hx
      refine ⟨ctx.d - x, ⟨x, hx, rfl⟩, ?_⟩
      omega
  cases ctx
  dsimp only [CaseIICtx.swap] at hS_inv ⊢
  congr
lemma swap_layerW_F (ctx : CaseIICtx) (h : ℕ) :
    layerW ctx.swap.F h = layerW ctx.F h := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  rw [hF_sw, layerW_image_swap]
lemma swap_T_eq (ctx : CaseIICtx) : ctx.swap.T = ctx.T := by
  ext j
  simp only [CaseIICtx.T, mem_trappedLayers_iff, swap_layerW_F, swap_layerW_F']
  rfl
theorem trappedWitness_swap {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    ∃ w_sw : TrappedWitness ctx.swap h,
      w_sw.K_star = w.K_star ∧
      w_sw.u = w.v ∧
      w_sw.v = w.u ∧
      w_sw.x_u = w.y_v + ctx.X.card ∧
      w_sw.y_v = w.x_u - ctx.X.card ∧
      w_sw.a' = w.b.drop w.W₂ ∧
      w_sw.b' = w.a'.drop ctx.X.card := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  have hW_sw := swap_layerW_F ctx h
  have hW'_sw := swap_layerW_F' ctx h
  have hT_sw := swap_T_eq ctx
  set Ks₁_sw := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  have hKs₁_sw_sub : Ks₁_sw ⊆ ctx.Ks.toFinset.erase w.K_star := Finset.sdiff_subset
  have hKs₂_sw_eq : (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw = w.Ks₁ := by
    ext K; simp only [Ks₁_sw, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨h1, hnot⟩
    · intro h1; exact ⟨w.hKs₁ h1, fun h => h.2 h1⟩
  have hsum_sw : (∑ K ∈ Ks₁_sw, K.card / 2) + w.K_star.card / 2 +
      (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card = ctx.swap.Δ := by
    rw [hKs₂_sw_eq]; have := w.hsumΔ; dsimp only [CaseIICtx.swap, CaseIICtx.Δ, Ks₁_sw] at *; omega
  have hb_drop_val : IsValidSeq (w.b.drop w.W₂) := by
    have h1 : countGe w.b' w.v ≤ w.b'.length := by
      rw [countGe_eq_card_fin]
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin w.b'.length => w.v ≤ w.b'[i]))
    have h2 : 2 ≤ countGe w.b' w.v := w.hyv_lo
    dsimp only [TrappedWitness.b'] at h1 h2
    rw [List.length_drop] at h1
    exact isValidSeq_drop w.hb w.W₂ (by omega)
  have hxb_eq : countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v =
      w.y_v + ctx.X.card := by
    change countGe (w.b.drop w.W₂) w.v = w.y_v + ctx.X.card
    have hdrop : w.b' = (w.b.drop w.W₂).drop ctx.X.card := by
      dsimp only [TrappedWitness.b']; rw [List.drop_drop]
    have h1 : countGe ((w.b.drop w.W₂).drop ctx.X.card) w.v =
        countGe (w.b.drop w.W₂) w.v - ctx.X.card :=
      ns_countGe_drop_antitone hb_drop_val.2.2 ctx.X.card w.v
    have h1' : w.y_v = countGe (w.b.drop w.W₂) w.v - ctx.X.card := by
      dsimp only [TrappedWitness.y_v]; rwa [hdrop]
    have h2 : 2 ≤ w.y_v := w.hyv_lo
    omega
  have hya_eq : countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u =
      w.x_u - ctx.X.card := by
    rw [hKs₂_sw_eq]
    have hdrop : w.a.drop ((∑ K ∈ w.Ks₁, K.card / 2) + ctx.X.card) = w.a'.drop ctx.X.card := by
      dsimp only [TrappedWitness.a', TrappedWitness.W₁]; rw [List.drop_drop]
    rw [hdrop, ns_countGe_drop_antitone w.ha'.2.2]; rfl
  have hxu_lo_w := w.hxu_lo
  have hxu_hi_w := w.hxu_hi
  have hyv_lo_w := w.hyv_lo
  have hyv_hi_w := w.hyv_hi
  have hsum_xy : (w.y_v + ctx.X.card) + (w.x_u - ctx.X.card) = w.x_u + w.y_v := by
    dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at *; omega
  let w_sw : TrappedWitness ctx.swap h :=
    { hhT := hT_sw ▸ w.hhT
      a := w.b
      b := w.a
      hmem := by rw [hF_sw]; exact Finset.mem_image.mpr ⟨(w.a, w.b), w.hmem, rfl⟩
      u := w.v
      v := w.u
      hu1 := w.hv1
      hv1 := w.hu1
      huv := by have := w.huv; omega
      K_star := w.K_star
      hK := w.hK
      Ks₁ := Ks₁_sw
      hKs₁ := hKs₁_sw_sub
      hsumΔ := hsum_sw
      hxu_lo := by
        change ctx.X.card + 2 ≤ countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v
        rw [hxb_eq]; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at *; omega
      hxu_hi := by
        change countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v ≤ w.K_star.card / 2
        rw [hxb_eq]; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at *; omega
      hyv_lo := by
        change 2 ≤ countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u
        rw [hya_eq]; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at *; omega
      hyv_hi := by
        change countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u ≤
          w.K_star.card / 2 - ctx.X.card
        rw [hya_eq]; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at *; omega
      hWh := by
        change layerW ctx.swap.F h =
          ((∑ K ∈ Ks₁_sw, K.card / 2) +
            (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card) +
          (countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v +
           countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u - 1)
        rw [hW_sw, hxb_eq, hya_eq, hsum_xy, hKs₂_sw_eq]
        have hW := w.hWh
        dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.a', TrappedWitness.b',
          TrappedWitness.W₁, TrappedWitness.W₂, Ks₁_sw] at hW ⊢
        omega
      hW'_lt := by
        change layerW ctx.swap.F' h + w.K_star.card / 2 <
          countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v +
            countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u - 1
        rw [hW'_sw, hxb_eq, hya_eq, hsum_xy]
        exact w.hW'_lt
      hW'_w := by rw [hW'_sw]; exact w.hW'_w
      hWh_hi := by rw [hW_sw]; exact w.hWh_hi }
  refine ⟨w_sw, rfl, rfl, rfl, hxb_eq, hya_eq, rfl, ?_⟩
  change w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card) =
    w.a'.drop ctx.X.card
  rw [hKs₂_sw_eq]
  dsimp only [TrappedWitness.a', TrappedWitness.W₁]
  rw [List.drop_drop]
private lemma sum_add_len_drop_le (l : List ℕ) (r : ℕ) :
    (l.drop r).sum + (l.drop r).length ≤ l.sum + l.length := by
  induction r generalizing l with
  | zero => simp
  | succ r ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [List.drop_succ_cons, List.sum_cons, List.length_cons]
      have h := ih xs
      omega
private lemma hasFitBdry_swap_of (ctx : CaseIICtx) (hFB : HasFitBdry ctx) :
    HasFitBdry ctx.swap := by
  rcases hFB with ⟨h, hhT, hnotZO, w, ⟨hu1, hfit⟩ | ⟨hv1, hfit⟩⟩
  · obtain ⟨w_sw, hK_eq, _, hv_eq, _, _, _, hb'_eq⟩ := trappedWitness_swap w
    have hnotZO_sw : ¬ IsZOCovered ctx.swap h := fun hzo =>
      hnotZO ((isZOCovered_swap_iff ctx h).mp hzo)
    refine ⟨h, (swap_T_eq ctx).symm ▸ hhT, hnotZO_sw, w_sw, Or.inr ⟨hv_eq.trans hu1, ?_⟩⟩
    have hsumA := list_sum_eq_len_add_excessSum w.ha'
    have hsumB := list_sum_eq_len_add_excessSum w_sw.hb'
    have hdrop := sum_add_len_drop_le w.a' ctx.X.card
    rw [← hb'_eq] at hdrop
    rw [hsumA, hsumB] at hdrop
    have hle : excessSum w_sw.b' + 2 * w_sw.b'.length ≤ excessSum w.a' + 2 * w.a'.length := by
      linarith only [hdrop]
    rw [hK_eq]
    exact le_trans hle hfit
  · obtain ⟨w_sw, hu1_sw, hfit_sw, hnotZO_sw⟩ := trappedWitness_swap_blue w hv1 hnotZO
    exact ⟨h, (swap_T_eq ctx).symm ▸ hhT, hnotZO_sw, w_sw, Or.inl ⟨hu1_sw, hfit_sw⟩⟩
lemma hasFitBdry_swap_iff (ctx : CaseIICtx) : HasFitBdry ctx.swap ↔ HasFitBdry ctx := by
  constructor
  · intro hFB_sw
    have h := hasFitBdry_swap_of ctx.swap hFB_sw
    rwa [swap_swap_eq] at h
  · exact hasFitBdry_swap_of ctx
private noncomputable def redTrigSet (c : CaseIICtx) (K_max : Finset (Fin c.N)) : Finset ℕ :=
  c.T.filter (fun h => ¬ IsZOCovered c h ∧
    ∃ w : TrappedWitness c h, w.K_star = K_max ∧ 2 ≤ w.u ∧ 2 ≤ w.v ∧
      gap2Q w.w_star w.b_star w.u < w.x_u)
private lemma witness_Kmax_noTrig_above {c : CaseIICtx} (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    (hK_max_ge : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    {h_trig h : ℕ} (hhT : h ∈ c.T) (hgt : h_trig < h)
    (hhi_c : ∀ j ∈ redTrigSet c K_max, j ≤ h_trig)
    (hhi_sw : ∀ j ∈ redTrigSet c.swap K_max, j ≤ h_trig) :
    IsZOCovered c h ∨ ∃ w : TrappedWitness c h, w.K_star = K_max ∧ IsNoTrigBounded w := by
  by_cases hzo : IsZOCovered c h
  · exact Or.inl hzo
  · right
    let w₀ := c.witness_of_mem_T hhT
    obtain ⟨w, hK_eq, _, _, _, _, _⟩ :=
      trappedWitness_transfer_to_larger_K w₀ hK_max (hK_max_ge w₀.K_star w₀.hK)
    have hu2 : 2 ≤ w.u := by
      have := w.hu1
      by_contra hlt; push Not at hlt
      exact hzo (u1_witness_isZOCovered c hnoFB w (by omega))
    have hv2 : 2 ≤ w.v := by
      have := w.hv1
      by_contra hlt; push Not at hlt
      exact hzo (v1_witness_isZOCovered c hnoFB w (by omega))
    have hx_le : w.x_u ≤ gap2Q w.w_star w.b_star w.u := by
      by_contra hx_gt; push Not at hx_gt
      have hmem : h ∈ redTrigSet c K_max :=
        Finset.mem_filter.mpr ⟨hhT, hzo, w, hK_eq, hu2, hv2, hx_gt⟩
      have := hhi_c h hmem; omega
    have hy_le : w.y_v ≤ gap2Q w.w_star w.b_star w.v := by
      by_contra hy_gt; push Not at hy_gt
      obtain ⟨w_sw, hK_sw, hu_sw, hv_sw, hx_sw, _, _, _⟩ := trappedWitness_swap w
      have hhT_sw : h ∈ c.swap.T := (swap_T_eq c).symm ▸ hhT
      have hnotZO_sw : ¬ IsZOCovered c.swap h := fun hz =>
        hzo ((isZOCovered_swap_iff c h).mp hz)
      have hw_star_eq : w_sw.w_star = w.w_star := congrArg (fun K => K.card / 2) hK_sw
      have hb_star_eq : w_sw.b_star = w.b_star := congrArg (bdryDef c.G c.D) hK_sw
      have hx_sw_gt : gap2Q w_sw.w_star w_sw.b_star w_sw.u < w_sw.x_u := by
        rw [hw_star_eq, hb_star_eq, hu_sw, hx_sw]; omega
      have hu2_sw : 2 ≤ w_sw.u := by rw [hu_sw]; exact hv2
      have hv2_sw : 2 ≤ w_sw.v := by rw [hv_sw]; exact hu2
      have hmem_sw : h ∈ redTrigSet c.swap K_max :=
        Finset.mem_filter.mpr ⟨hhT_sw, hnotZO_sw, w_sw, hK_sw.trans hK_eq,
          hu2_sw, hv2_sw, hx_sw_gt⟩
      have := hhi_sw h hmem_sw; omega
    exact ⟨w, hK_eq, hu2, hv2, hx_le, hy_le⟩
abbrev RedKmaxRemainder (c : CaseIICtx) : Prop :=
  CaseIITopData c → ¬ HasFitBdry c →
      ∀ {Km : Finset (Fin c.N)} (_hKm : Km ∈ c.Ks),
      (∀ K ∈ c.Ks, K.card ≤ Km.card) →
      ∀ {ht : ℕ}, ht ∈ c.T → ¬ IsZOCovered c ht →
      (∀ h ∈ c.T, ht < h →
        IsZOCovered c h ∨ ∃ w : TrappedWitness c h, w.K_star = Km ∧ IsNoTrigBounded w) →
      ∀ (wt : TrappedWitness c ht), wt.K_star = Km →
      2 ≤ wt.u → 2 ≤ wt.v →
      gap2Q wt.w_star wt.b_star wt.u < wt.x_u →
      ∀ (_hnt : 1 ≤ exactRemQKCount c.n (Km.card / 2) (bdryDef c.G c.D Km) c.k 1),
      (layerW c.F ht - c.Δ) +
        (wt.w_star - (2 * wt.w_star + 1 + noTrigBCap wt.b_star wt.u wt.v) / (wt.u + 1)) ≤
        tauAB c.H (wt.u - 1) (wt.v - 1) →
      ∀ {h_rem : ℕ}, min wt.u wt.v + 1 ≤ h_rem → h_rem ≤ c.D → h_rem ≠ ht →
      c.Δ + layerW (c.F_red Km) h_rem < layerW c.F h_rem →
      (∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red Km) h) →
      (∃ h_bad ∈ Finset.Icc h_rem c.D, ¬ IsZOCovered c h_bad) →
      (h_rem < ht →
        c.Δ + (wt.w_star - (2 * wt.w_star + 1 + noTrigBCap wt.b_star wt.u wt.v) / (wt.u + 1)) +
          c.Bonus < layerW c.F h_rem) →
      c.Goal
private lemma run_red_Kmax (c : CaseIICtx) (htop_c : CaseIITopData c) (hnoFB_c : ¬ HasFitBdry c)
    (hnotC1_c : ¬ ∀ h ∈ Finset.Icc (c.T.min' c.hT_ne) c.D, IsZOCovered c h)
    {K_max : Finset (Fin c.N)} (hK_max_c : K_max ∈ c.Ks)
    (hK_max_ge_c : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    {h_trig : ℕ} (hmem_c : h_trig ∈ redTrigSet c K_max)
    (hhi1 : ∀ j ∈ redTrigSet c K_max, j ≤ h_trig)
    (hhi2 : ∀ j ∈ redTrigSet c.swap K_max, j ≤ h_trig)
    (hRedClose : RedKmaxRemainder c) : c.Goal := by
  rcases Finset.mem_filter.mp hmem_c with ⟨hh_trig_T, hnotZO_trig, w_trig, hK_eq, hu2, hv2, htrig_red⟩
  have hmax_c : ∀ h ∈ c.T, h_trig < h →
      IsZOCovered c h ∨ ∃ w : TrappedWitness c h, w.K_star = K_max ∧ IsNoTrigBounded w :=
    fun h hhT hgt => witness_Kmax_noTrig_above hnoFB_c hK_max_c hK_max_ge_c hhT hgt hhi1 hhi2
  have ⟨hnt, hlow_uv, htrig_dom⟩ :=
    triggered_k0_Fred_bounds c htop_c.hk0 hK_max_c w_trig hK_eq hu2 hv2 htrig_red
  have hbc_le : noTrigBCap w_trig.b_star w_trig.u w_trig.v ≤ w_trig.b_star := by
    unfold noTrigBCap; split_ifs <;> omega
  have htrig_red_cap :
      (2 * w_trig.w_star + 1 + noTrigBCap w_trig.b_star w_trig.u w_trig.v) / (w_trig.u + 1) < w_trig.x_u :=
    lt_of_le_of_lt (Nat.div_le_div_right (by omega)) htrig_red
  have ⟨htrig_tau, _⟩ := witness_multi_triggered_red w_trig hu2 hv2 htrig_red_cap
  refine close_or_isolate_F_rem c hnoFB_c hnotC1_c w_trig hu2 hv2 htrig_tau hlow_uv (by omega)
    (c.close_by_remRed_ctx hK_max_c hnt)
    (fun hM1 hMD αf βf hsp hg => c.close_by_dpZ_remRed_ctx hK_max_c hnt hM1 hMD αf βf hsp hg)
    (fun hM1 hMD αf βf hsm hg => c.close_by_dpAB_remRed_ctx hK_max_c hnt hM1 hMD αf βf hsm hg) ?_
  intro h_rem hhrem_lo hhrem_hi hhrem_ne hhrem_lt hlow_rem hbad_rem hno_skip_rem
  exact hRedClose htop_c hnoFB_c hK_max_c hK_max_ge_c hh_trig_T hnotZO_trig hmax_c
    w_trig hK_eq hu2 hv2 htrig_red hnt htrig_tau
    hhrem_lo hhrem_hi hhrem_ne hhrem_lt hlow_rem hbad_rem hno_skip_rem
theorem triggered_reduce_to_red_Kmax_or_swap (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    (hexTrig : ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∀ w : TrappedWitness ctx h, ¬ IsNoTrigBounded w)
    (red : RedKmaxRemainder ctx) (blue : RedKmaxRemainder ctx.swap) :
    ctx.Goal := by
  have hKs_ne : ctx.Ks.toFinset.Nonempty :=
    ⟨ctx.Ks.head ctx.hne, List.mem_toFinset.mpr (List.head_mem ctx.hne)⟩
  obtain ⟨K_max, hK_max_fin, hK_max_fin_ge⟩ := Finset.exists_max_image ctx.Ks.toFinset Finset.card hKs_ne
  have hK_max : K_max ∈ ctx.Ks := List.mem_toFinset.mp hK_max_fin
  have hK_max_ge : ∀ K ∈ ctx.Ks, K.card ≤ K_max.card := fun K hK =>
    hK_max_fin_ge K (List.mem_toFinset.mpr hK)
  set U := redTrigSet ctx K_max ∪ redTrigSet ctx.swap K_max
  have hU_ne : U.Nonempty := by
    rcases hexTrig with ⟨h₀, hh₀T, hnotZ₀, hnoNT₀⟩
    let w_raw := ctx.witness_of_mem_T hh₀T
    obtain ⟨w₀, hK₀, _, _, _, _, _⟩ :=
      trappedWitness_transfer_to_larger_K w_raw hK_max (hK_max_ge w_raw.K_star w_raw.hK)
    have hu2₀ : 2 ≤ w₀.u := by
      have := w₀.hu1; by_contra hlt; push Not at hlt
      exact hnotZ₀ (u1_witness_isZOCovered ctx hnoFB w₀ (by omega))
    have hv2₀ : 2 ≤ w₀.v := by
      have := w₀.hv1; by_contra hlt; push Not at hlt
      exact hnotZ₀ (v1_witness_isZOCovered ctx hnoFB w₀ (by omega))
    have hnot := hnoNT₀ w₀
    unfold IsNoTrigBounded at hnot; push Not at hnot
    by_cases hx : gap2Q w₀.w_star w₀.b_star w₀.u < w₀.x_u
    · exact ⟨h₀, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh₀T, hnotZ₀, w₀, hK₀, hu2₀, hv2₀, hx⟩)⟩
    · have hy : gap2Q w₀.w_star w₀.b_star w₀.v < w₀.y_v := hnot hu2₀ hv2₀ (by unfold gap2Q at hx; omega)
      obtain ⟨w_sw, hK_sw, hu_sw, hv_sw, hx_sw, _, _, _⟩ := trappedWitness_swap w₀
      have hh₀T_sw : h₀ ∈ ctx.swap.T := (swap_T_eq ctx).symm ▸ hh₀T
      have hnotZ₀_sw : ¬ IsZOCovered ctx.swap h₀ := fun hz =>
        hnotZ₀ ((isZOCovered_swap_iff ctx h₀).mp hz)
      have hw_eq : w_sw.w_star = w₀.w_star := congrArg (fun K => K.card / 2) hK_sw
      have hb_eq : w_sw.b_star = w₀.b_star := congrArg (bdryDef ctx.G ctx.D) hK_sw
      have hx_sw_gt : gap2Q w_sw.w_star w_sw.b_star w_sw.u < w_sw.x_u := by
        rw [hw_eq, hb_eq, hu_sw, hx_sw]; omega
      have hu2_sw : 2 ≤ w_sw.u := by rw [hu_sw]; exact hv2₀
      have hv2_sw : 2 ≤ w_sw.v := by rw [hv_sw]; exact hu2₀
      exact ⟨h₀, Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hh₀T_sw, hnotZ₀_sw, w_sw, hK_sw.trans hK₀, hu2_sw, hv2_sw, hx_sw_gt⟩)⟩
  set h_trig := U.max' hU_ne
  have hh_trig_U : h_trig ∈ U := Finset.max'_mem U hU_ne
  have hhi_ctx : ∀ j ∈ redTrigSet ctx K_max, j ≤ h_trig := fun j hj =>
    Finset.le_max' U j (Finset.mem_union_left _ hj)
  have hhi_sw : ∀ j ∈ redTrigSet ctx.swap K_max, j ≤ h_trig := fun j hj =>
    Finset.le_max' U j (Finset.mem_union_right _ hj)
  rcases Finset.mem_union.mp hh_trig_U with hmem_ctx | hmem_sw
  · exact run_red_Kmax ctx htop hnoFB hnotC1 hK_max hK_max_ge hmem_ctx hhi_ctx hhi_sw red
  · rw [← CaseIICtx.swap_goal_iff ctx]
    have hnoFB_sw : ¬ HasFitBdry ctx.swap := fun h => hnoFB ((hasFitBdry_swap_iff ctx).mp h)
    have hnotC1_sw : ¬ ∀ h ∈ Finset.Icc (ctx.swap.T.min' ctx.swap.hT_ne) ctx.swap.D, IsZOCovered ctx.swap h := by
      intro hall; apply hnotC1; intro h hh
      have hmin_eq : ctx.swap.T.min' ctx.swap.hT_ne = ctx.T.min' ctx.hT_ne := by
        simp only [swap_T_eq]
      have hh_sw : h ∈ Finset.Icc (ctx.swap.T.min' ctx.swap.hT_ne) ctx.swap.D := by
        rwa [hmin_eq]
      exact (isZOCovered_swap_iff ctx h).mp (hall h hh_sw)
    have hhi_sw_sw : ∀ j ∈ redTrigSet ctx.swap.swap K_max, j ≤ h_trig := by
      intro j hj
      have hj' : j ∈ redTrigSet ctx K_max := by
        unfold redTrigSet at hj ⊢
        rcases Finset.mem_filter.mp hj with ⟨hjT, hnotZ, w, hKw, hu2, hv2, hx⟩
        have hjT' : j ∈ ctx.T := by rw [swap_T_eq, swap_T_eq] at hjT; exact hjT
        have hnotZ' : ¬ IsZOCovered ctx j := fun hz =>
          hnotZ ((isZOCovered_swap_iff ctx.swap j).mpr ((isZOCovered_swap_iff ctx j).mpr hz))
        have hpred : (∃ w' : TrappedWitness ctx.swap.swap j,
            HEq w'.K_star K_max ∧ 2 ≤ w'.u ∧ 2 ≤ w'.v ∧ gap2Q w'.w_star w'.b_star w'.u < w'.x_u) :=
          ⟨w, heq_of_eq hKw, hu2, hv2, hx⟩
        rw [swap_swap_eq ctx] at hpred
        rcases hpred with ⟨w', hKw', hu2', hv2', hx'⟩
        exact Finset.mem_filter.mpr ⟨hjT', hnotZ', w', eq_of_heq hKw', hu2', hv2', hx'⟩
      exact hhi_ctx j hj'
    exact run_red_Kmax ctx.swap htop.swap hnoFB_sw hnotC1_sw hK_max hK_max_ge hmem_sw hhi_sw hhi_sw_sw blue
end Erdos561
end Mod217
section Mod218
open Finset
namespace Erdos561
private lemma length_of_drop {l a : List ℕ} {i : ℕ} (he : a = l.drop i) (hp : 1 ≤ a.length) :
    a.length+i=l.length := by
  rw [he,List.length_drop] at hp ⊢
  exact Nat.sub_add_cancel (by omega)
theorem fitBdry_double_missing_last {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) : c.n.length-1 ∉ c.S' := by
  intro hz
  have hv : w.v=h := by linarith only [w.huv,hu]
  obtain ⟨i,hi,ha,hb⟩ := fitBdry_k0_witness_shift w hk
  have ea : w.a'=c.n.drop (i+w.W₁) := by change w.a.drop w.W₁=_; rw [ha,List.drop_drop]
  have eb : w.b'=c.m.drop ((c.d-i)+(w.W₂+c.X.card)) := by
    change w.b.drop (w.W₂+c.X.card)=_; rw [hb,List.drop_drop]
  have an := length_of_drop ea (isValidSeq_length_pos w.ha')
  have bp : 1 ≤ countGe w.b' h := by
    have H := w.hyv_lo; change 2 ≤ countGe w.b' w.v at H; rw [hv] at H; exact (by decide : 1≤2).trans H
  have bn : countGe w.b' h+((c.d-i)+(w.W₂+c.X.card))=countGe c.m h := by
    rw [eb,ns_countGe_drop_antitone c.hm.2.2] at bp ⊢
    exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp bp))
  have eq := w.hWh
  change layerW c.F h=(w.W₁+w.W₂+c.X.card)+(countGe w.a' w.u+countGe w.b' w.v-1) at eq
  rw [hu,hv,countGe_one_eq_length w.ha'] at eq
  have npos := isValidSeq_length_pos c.hn
  have W : layerW c.F h+c.d+1=c.n.length+countGe c.m h := by
    linarith only [an,bn,eq,Nat.sub_add_cancel (c.hS i hi),Nat.sub_add_cancel (bp.trans (Nat.le_add_left _ w.a'.length))]
  have trapped := (mem_trappedLayers_iff.mp w.hhT).2
  have hZ := c.hS' _ hz
  have B : c.d+c.Δ-(c.n.length-1)<countGe c.m h := by
    linarith only [W,trapped,Nat.sub_add_cancel npos,Nat.sub_add_cancel hZ,Nat.zero_le (layerW c.F' h)]
  have A : c.n.length-1<countGe c.n 1 := by rw [countGe_one_eq_length c.hn]; omega
  have gg := layerW_shiftFam_ge_of_UV c.hn c.hm c.hS' hz (k := c.k) (h := h)
    (le_trans (by decide : 1≤2) w.hh_bounds.1) le_rfl (le_trans (by decide) w.hh_bounds.1)
    (by rw [hk]; omega : 1+h=h+c.k+1) A B
  change countGe c.n 1+countGe c.m h-(c.d+c.Δ)-1 ≤ layerW c.F' h at gg
  rw [countGe_one_eq_length c.hn] at gg
  have ge : c.d+c.Δ<c.n.length+countGe c.m h := by linarith only [W,trapped,Nat.zero_le (layerW c.F' h)]
  have pos : 1 ≤ c.n.length+countGe c.m h-(c.d+c.Δ) := Nat.sub_pos_of_lt ge
  linarith only [gg,W,trapped,Nat.sub_add_cancel pos,Nat.sub_add_cancel (Nat.le_of_lt ge)]
lemma fitBdry_single_rest_zero {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h) (single : c.Ks.length=1) :
    w.W₁=0 ∧ w.W₂=0 := by
  obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp single
  have eq : w.K_star=K := by have h := w.hK; simpa only [hK,List.mem_singleton] using h
  have ee : c.Ks.toFinset.erase w.K_star=∅ := by simp only [hK,eq,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,erase_singleton]
  have aa : w.Ks₁=∅ := Finset.subset_empty.mp (ee ▸ w.hKs₁)
  change (∑ K ∈ w.Ks₁, K.card/2)=0 ∧ (∑ K ∈ (c.Ks.toFinset.erase w.K_star) \ w.Ks₁,K.card/2)=0
  rw [ee,aa]
  exact ⟨rfl,rfl⟩
end Erdos561
end Mod218
section Mod219
open Finset
namespace Erdos561
lemma fitBdry_source_drops {c : CaseIICtx} {a b : List ℕ}
    (hk : c.k=0) (m : (a,b) ∈ c.F) :
    ∃ t ∈ c.S, a=c.n.drop t ∧ b=c.m.drop (c.d-t) := by
  obtain ⟨_,t,ht,j,hj,ea,eb⟩ := mem_shiftFam_iff.mp m
  have jj : j=0 := Nat.le_zero.mp (hk ▸ hj)
  subst j
  dsimp only at ea eb
  refine ⟨t,ht,?_,?_⟩
  · rw [ea]; exact dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))
  · rw [eb,hk,Nat.sub_zero]; exact dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))
private lemma reserved_shift {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    {t u : ℕ} (ht : t ∈ c.S) (hu : u ≤ c.X.card) : (t+w.W₁+w.w_star)+u ∈ c.S' := by
  have rest : t+(w.W₁+u) ∈ c.S_rest w.K_star := by
    apply mem_finsetAdd_iff.mpr
    refine ⟨t,ht,_,mem_achievableSet_iff.mpr ⟨w.Ks₁,?_,u,hu,rfl⟩,rfl⟩
    intro K hK
    have hh := mem_erase.mp (w.hKs₁ hK)
    exact List.mem_toFinset.mpr (c.hnd.mem_erase_iff.mpr ⟨hh.1,List.mem_toFinset.mp hh.2⟩)
  apply (c.mem_S'_iff_S_rest w.hK _).mpr
  exact Or.inr ⟨_,rest,by ac_rfl⟩
private lemma excludes_joint {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) {z : ℕ} (hz : z ∈ c.S') (red : z<c.n.length)
    (blue : c.d+c.Δ-z<countGe c.m h) : False := by
  obtain ⟨_,x,hx,j,hj,ea,eb⟩ := mem_shiftFam_iff.mp w.hmem
  have jj : j=0 := Nat.le_zero.mp (hk ▸ hj)
  have hv : w.v=h := by linarith only [hu,w.huv]
  rw [← countGe_one_eq_length c.hn] at red
  apply untrapped_no_dom w hx hj ea eb hz red blue
  rw [hu,hv,hk,jj]
  exact ⟨le_rfl,le_rfl⟩
theorem fitBdry_source_high_blue_length {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) {a b : List ℕ} (m : (a,b)∈c.F)
    (blue : w.W₂ < countGe b h) : a.length ≤ w.W₁+w.w_star := by
  obtain ⟨t,ht,ea,eb⟩ := fitBdry_source_drops hk m
  let z := t+w.W₁+w.w_star
  have lower : c.n.length ≤ z := by
    by_contra! low
    have nz : z ≤ c.n.length-1 := by omega
    by_cases reach : c.n.length-1-z ≤ c.X.card
    · have e := Nat.add_sub_of_le nz
      exact fitBdry_double_missing_last w hk hu (e ▸ reserved_shift w ht reach)
    · have red : z+c.X.card < c.n.length := by omega
      have hq := reserved_shift w ht (le_refl c.X.card)
      have mass : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
      have comp : c.d+c.Δ-(z+c.X.card)=(c.d-t)+w.W₂ := by
        dsimp only [z]
        linarith only [mass,Nat.sub_add_cancel (c.hS t ht),Nat.sub_add_cancel (c.hS' _ hq)]
      rw [eb,ns_countGe_drop_antitone c.hm.2.2] at blue
      apply excludes_joint w hk hu hq red
      rw [comp]
      omega
  rw [ea,List.length_drop]
  dsimp only [z] at lower
  omega
theorem fitBdry_source_high_blue_counts {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) {a b : List ℕ} (m : (a,b)∈c.F)
    (blue : w.W₂ < countGe b h) (U : ℕ) :
    countGe a U ≤ countGe w.a' U + w.W₁+(w.w_star-w.a'.length) := by
  obtain ⟨t,_,ea,_⟩ := fitBdry_source_drops hk m
  obtain ⟨i,_,ai,_⟩ := fitBdry_k0_witness_shift w hk
  have aw : w.a'=c.n.drop (i+w.W₁) := by
    change w.a.drop w.W₁=_; rw [ai,List.drop_drop]
  have len := fitBdry_source_high_blue_length w hk hu m blue
  rw [ea,List.length_drop] at len
  have pos := isValidSeq_length_pos w.ha'
  have eq : w.a'.length+(i+w.W₁)=c.n.length := by
    rw [aw,List.length_drop] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have order : i≤t+(w.w_star-w.a'.length) := by omega
  have e : countGe w.a' U = countGe c.n U-(i+w.W₁) := by
    rw [aw,ns_countGe_drop_antitone c.hn.2.2]
  rw [ea,ns_countGe_drop_antitone c.hn.2.2,e]
  omega
lemma fitBdry_single_boundary_zero {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (single : c.Ks.length=1) : w.b_star=0 := by
  by_contra hn
  have ge : 1 ≤ (c.Ks.map (bdryDef c.G c.D)).sum :=
    le_trans (Nat.pos_of_ne_zero hn) (List.le_sum_of_mem (List.mem_map_of_mem w.hK))
  have := top.hb_pos_Ks2 ge
  omega
end Erdos561
end Mod219
section Mod220
open Finset
namespace Erdos561
lemma fitBdry_count_two_layers (l : List ℕ) {h : ℕ} (hh : 2 ≤ h) :
    countGe l 2+(h-2)*countGe l h ≤ excessSum l := by
  have weigh (t k : ℕ) : k*countGe l t=∑ i : Fin l.length, if t ≤ l[i] then k else 0 := by
    rw [countGe_eq_card_fin,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  rw [← Nat.one_mul (countGe l 2),weigh,weigh,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : h ≤ l[i]
  · rw [if_pos hi,if_pos (hh.trans hi)]
    omega
  · rw [if_neg hi,Nat.add_zero]
    split <;> omega
private lemma drop_len (l : List ℕ) (p : ℕ) (h : 1 ≤ (l.drop p).length) :
    (l.drop p).length+p=l.length := by
  rw [List.length_drop] at h ⊢
  exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp h))
theorem fitBdry_match_counts {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c h)
    (hu : w.u=1) (hh : 2 ≤ h)
    :
    let P := w.W₂+c.X.card
    let R := countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P
    R < w.a'.length+w.W₁ ∨ 2*R+1 < w.b'.length+P := by
  let P := w.W₂+c.X.card
  have hv : w.v=h := by linarith only [w.huv,hu]
  have hy : 2 ≤ countGe w.b' h := w.hyv_lo.trans_eq (congrArg (countGe w.b') hv)
  have hin (u) (hp : 1 ≤ countGe w.b' u) : countGe w.b' u+P=countGe w.b u := by
    change countGe (w.b.drop P) u+P=countGe w.b u
    change 1 ≤ countGe (w.b.drop P) u at hp
    rw [ns_countGe_drop_antitone w.hb.2.2] at hp ⊢
    exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hp))
  have hy2 := hin 2 ((by decide : 1 ≤ 2).trans (hy.trans (countGe_antitone_nat w.b' hh)))
  have hyh := congrArg (fun n => (h-2)*n) (hin h ((by decide : 1 ≤ 2).trans hy))
  rw [Nat.mul_add] at hyh
  have heq : h-1=(h-2)+1 := by omega
  have hmul := congrArg (fun n => n*P) heq
  rw [Nat.add_mul,Nat.one_mul] at hmul
  have hE : countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P ≤ excessSum w.b := by
    linarith only [fitBdry_count_two_layers w.b hh,hy2,hyh,hmul]
  have lenA : w.a'.length+w.W₁=w.a.length := drop_len w.a w.W₁ (isValidSeq_length_pos w.ha')
  have lenB : w.b'.length+P=w.b.length := drop_len w.b P (isValidSeq_length_pos w.hb')
  rcases (fitBdry_source_matching_obstruction top w.hmem).1 with small | long
  · exact Or.inl ((hE.trans_lt small).trans_eq lenA.symm)
  · apply Or.inr
    change 2*(countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P)+1 < w.b'.length+P
    linarith only [hE,long,lenB]
theorem fitBdry_match_counts_many_ones {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c h)
    (o : FitBdryOneFitOverflow w) (hh : 3 ≤ h)
    (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (packs : countGe w.a' 2+2 ≤ countGe w.b' h)
    (weight : w.W₁ ≤ (h-1)*(w.W₂+c.X.card)+4)
    :
    w.w_star+8+countGe w.a' 2+3*(w.W₂+c.X.card) ≤ w.b'.length-countGe w.b' 2 := by
  have bounds := fitBdry_match_counts top w o.hu1 ((by decide : 2 ≤ 3).trans hh)
  let P := w.W₂+c.X.card
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have x := countGe_antitone_nat w.a' (by decide : 2 ≤ 3)
  have hh2 : 1 ≤ h-2 := by omega
  have hh1 : 2 ≤ h-1 := by omega
  have mul := Nat.mul_le_mul_right (countGe w.b' h) hh2
  have p := Nat.mul_le_mul_right P hh1
  rw [Nat.one_mul] at mul
  change w.W₁ ≤ (h-1)*P+4 at weight
  change _ < _ ∨ _ < w.b'.length+P at bounds
  have yt : countGe w.b' 2 ≤ w.b'.length :=
    (countGe_antitone_nat w.b' (by decide : 1 ≤ 2)).trans_eq (countGe_one_eq_length w.hb')
  have lt := bounds.resolve_left (fun poor => by
    change countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P < _ at poor
    linarith only [poor,weight,x,dom,packs,hs,mul])
  change 2*(countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P)+1 < _ at lt
  change w.w_star+8+countGe w.a' 2+3*P ≤ _
  linarith only [Nat.succ_le_of_lt lt,p,mul,packs,dom,x,Nat.sub_add_cancel yt]
theorem fitBdry_match_counts_single {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c h)
    (o : FitBdryOneFitOverflow w) (hh : 3 ≤ h)
    (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (packs : countGe w.a' 2+2 ≤ countGe w.b' h) (single : c.Ks.length=1)
    :
    w.w_star+8+countGe w.a' 2+3*(w.W₂+c.X.card) ≤ w.b'.length-countGe w.b' 2 := by
  apply fitBdry_match_counts_many_ones top w o hh dom packs
  rw [(fitBdry_single_rest_zero w single).1]
  exact Nat.zero_le _
private theorem fit_two {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) :
    w.a'.length+countGe w.a' 2 ≤ w.w_star := by
  have hE := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hcount := mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  simp only [Nat.reduceSub,Nat.one_mul] at hcount
  linarith only [hE,hcount,Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
private lemma same_ones {n a b : List ℕ} (hn : IsValidSeq n) {i j : ℕ}
    (ea : a=n.drop i) (eb : b=n.drop j) (ha : 1 ≤ countGe a 2) (hb : 1 ≤ countGe b 2) :
    a.length+countGe b 2=b.length+countGe a 2 := by
  subst a b
  rw [ns_countGe_drop_antitone hn.2.2] at ha hb
  rw [List.length_drop,List.length_drop,ns_countGe_drop_antitone hn.2.2,ns_countGe_drop_antitone hn.2.2]
  have c2 : countGe n 2≤n.length := (countGe_antitone_nat n (by decide : 1≤2)).trans_eq (countGe_one_eq_length hn)
  have hi := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp ha)
  have hj := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hb)
  linarith only [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj,Nat.sub_add_cancel (hi.trans c2),Nat.sub_add_cancel (hj.trans c2)]
private theorem ratio_at {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (v : TrappedWitness c j) (o : FitBdryOneFitOverflow v)
    {n a : List ℕ} (hn : IsValidSeq n) {i k : ℕ} (ea : a=n.drop i) (eb : v.b=n.drop k)
    (fit : a.length+countGe a 2≤v.w_star)
    (size : v.w_star+2 ≤ countGe v.a' 2+countGe v.b' 2) (weight : v.W₁≤v.W₂+c.X.card+2) (x : 1 ≤ countGe a 2) :
    2*countGe a 2+4+(v.W₂+c.X.card) ≤ countGe v.a' 2 := by
  let P := v.W₂+c.X.card
  have f := fit_two v o
  have y : 1 ≤ countGe v.b' 2 := by linarith only [f,size,Nat.zero_le v.a'.length]
  have bcnt : countGe v.b' 2+P=countGe v.b 2 := by
    change countGe (v.b.drop P) 2+P=countGe v.b 2
    change 1 ≤ countGe (v.b.drop P) 2 at y
    rw [ns_countGe_drop_antitone v.hb.2.2] at y ⊢
    exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp y))
  have bpos : 1≤countGe v.b 2 := by linarith only [bcnt,y,Nat.zero_le P]
  have ones := same_ones hn ea eb x bpos
  have led := mul_countGe_le_excessSum v.hb (by decide : 2 ≤ 2)
  simp only [Nat.reduceSub,Nat.one_mul] at led
  have len : v.a'.length+v.W₁=v.a.length := drop_len v.a v.W₁ (isValidSeq_length_pos v.ha')
  change v.W₁≤P+2 at weight
  have ob := ((fitBdry_source_matching_obstruction top v.hmem).1).resolve_left
    (fun hsmall => by linarith only [hsmall,bcnt,size,f,led,len,weight])
  change 2*countGe a 2+4+P ≤ _
  linarith only [Nat.succ_le_of_lt ob,led,ones,fit,bcnt,size]
private theorem opposite_ratios {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (ww : w.W₁≤w.W₂+c.X.card+2) (vw : v.W₁≤v.W₂+c.X.card+2) :
    (w.w_star+2 ≤ countGe w.a' 2+countGe w.b' 2 → 1 ≤ countGe v.a' 2 → 2*countGe v.a' 2+4+(w.W₂+c.X.card) ≤ countGe w.a' 2) ∧
    (v.w_star+2 ≤ countGe v.a' 2+countGe v.b' 2 → 1 ≤ countGe w.a' 2 → 2*countGe w.a' 2+4+(v.W₂+c.X.card) ≤ countGe v.a' 2) ∧
    (w.w_star+2 ≤ countGe w.a' 2+countGe w.b' 2 → v.w_star+2 ≤ countGe v.a' 2+countGe v.b' 2 → countGe w.a' 2=0 ∧ countGe v.a' 2=0) := by
  obtain ⟨i,_,wa,wb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t,_,va,vb⟩ := fitBdry_k0_witness_shift v top.swap.hk0
  have A : w.a'=c.n.drop (i+w.W₁) := by change w.a.drop w.W₁=_; rw [wa,List.drop_drop]
  have B : v.a'=c.m.drop (t+v.W₁) := by change v.a.drop v.W₁=_; rw [va,List.drop_drop]; rfl
  have same : w.w_star=v.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (p.hK_max _ w.hK) (o.hK_max _ v.hK))
  have wf := (fit_two w o).trans_eq same
  have vf := (fit_two v p).trans_eq same.symm
  have lo := fun z2 x => ratio_at top w o c.hm B wb vf z2 ww x
  have hi := fun y2 x => ratio_at top.swap v p c.hn A vb wf y2 vw x
  refine ⟨lo,hi,?_⟩
  intro z2 y2
  by_cases a : 1 ≤ countGe w.a' 2
  · have up := hi y2 a
    have b : 1 ≤ countGe v.a' 2 := by linarith only [up,a,Nat.zero_le (v.W₂+c.X.card)]
    have low := lo z2 b
    exact False.elim (by linarith only [up,low,a,Nat.zero_le (w.W₂+c.X.card),Nat.zero_le (v.W₂+c.X.card)])
  · have az := Nat.eq_zero_of_not_pos a
    refine ⟨az,Nat.eq_zero_of_not_pos (fun bp => ?_)⟩
    have low := lo z2 bp
    linarith only [low,az,bp,Nat.zero_le (w.W₂+c.X.card)]
private theorem interior_long {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (size : w.w_star+2≤countGe w.a' 2+countGe w.b' 2)
    (x : countGe w.a' 2=0) (single : c.Ks.length=1)
    {a b : List ℕ} (m : (a,b)∈c.F) (bp : 1≤countGe b 2) : w.w_star < b.length := by
  have low := fitBdry_single_rest_zero w single
  have wA : w.a'=w.a := by change w.a.drop w.W₁=_; rw [low.1,List.drop_zero]
  have aLen := fit_two w o
  rw [x,Nat.add_zero,wA] at aLen
  have hbig : w.w_star < countGe w.b' 2 := by linarith only [size,x]
  have rem : countGe w.b' 2≤countGe w.b 2 := by
    change countGe (w.b.drop (w.W₂+c.X.card)) 2 ≤ _
    rw [ns_countGe_drop_antitone w.hb.2.2]
    exact Nat.sub_le ..
  have cb := mul_countGe_le_excessSum w.hb (by decide : 2 ≤ 2)
  simp only [Nat.reduceSub,Nat.one_mul] at cb
  have ob := ((fitBdry_source_matching_obstruction top w.hmem).1).resolve_left
    (fun small => by linarith only [small,aLen,hbig,rem,cb])
  obtain ⟨i,_,_,wb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t,_,_,be⟩ := fitBdry_source_drops top.hk0 m
  have eq := same_ones c.hm be wb bp (Nat.succ_le_of_lt ((Nat.zero_le w.w_star).trans_lt (hbig.trans_le rem)))
  linarith only [ob,eq,bp,cb,hbig,rem]
theorem fitBdry_match_opposite_small {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) :
    countGe w.a' 2+countGe w.b' 2≤w.w_star+1 ∨ countGe v.a' 2+countGe v.b' 2≤v.w_star+1 := by
  by_contra! interior
  obtain ⟨z₁,z₂⟩ := fitBdry_single_rest_zero w single
  obtain ⟨y₁,y₂⟩ := fitBdry_single_rest_zero v single
  have vz := Nat.succ_le_of_lt interior.1
  have vy := Nat.succ_le_of_lt interior.2
  obtain ⟨zw,yv⟩ := (opposite_ratios top w v o p
    (z₁ ▸ Nat.zero_le _) (y₁ ▸ Nat.zero_le _)).2.2 vz vy
  obtain ⟨A,B,m,ha,hb,sum,_⟩ := top.hex_top
  have ms : (B,A)∈c.swap.F := by
    rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]
    exact mem_image.mpr ⟨(A,B),m,rfl⟩
  have ag := (getElem_ge_iff_lt_countGe (c.hF_val _ m).1.2.2 (isValidSeq_length_pos (c.hF_val _ m).1) 2).mp ha
  have bg := (getElem_ge_iff_lt_countGe (c.hF_val _ m).2.2.2 (isValidSeq_length_pos (c.hF_val _ m).2) 2).mp hb
  have al := interior_long top.swap v p vy yv single ms ag
  have bl := interior_long top w o vz zw single m bg
  have size : w.w_star=v.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (p.hK_max _ w.hK) (o.hK_max _ v.hK))
  have la : A[0]'(isValidSeq_length_pos (c.hF_val _ m).1) < k := by
    by_contra! high
    have aq := (getElem_ge_iff_lt_countGe (c.hF_val _ m).1.2.2 (isValidSeq_length_pos (c.hF_val _ m).1) k).mp high
    have lim := fitBdry_source_high_blue_length v top.swap.hk0 p.hu1 ms (y₂ ▸ aq)
    linarith only [lim,bl,size,y₁]
  have lb : B[0]'(isValidSeq_length_pos (c.hF_val _ m).2) < j := by
    by_contra! high
    have bq := (getElem_ge_iff_lt_countGe (c.hF_val _ m).2.2.2 (isValidSeq_length_pos (c.hF_val _ m).2) j).mp high
    have lim := fitBdry_source_high_blue_length w top.hk0 o.hu1 m (z₂ ▸ bq)
    linarith only [lim,al,size,z₁]
  have ca := fitBdry_open_anchor_cutoff w top o
  have cb := fitBdry_open_anchor_cutoff v top.swap p
  rw [fitBdry_single_boundary_zero top w single,Nat.add_zero] at ca
  rw [fitBdry_single_boundary_zero top.swap v single,Nat.add_zero] at cb
  change 2*k≤c.D at cb
  linarith only [la,lb,ca,cb,sum]
private lemma sub_add_bound (a b : ℕ) : a≤a-b+b := by omega
theorem fitBdry_realized_width {c : CaseIICtx} {j : ℕ} (hk : c.k=0)
    (w : TrappedWitness c j) {U V H : ℕ}
    (eq : H+c.d+1=countGe c.n U+countGe c.m V) :
    H+w.w_star≤c.Δ+(countGe w.a' U+countGe w.b' V-1) := by
  obtain ⟨i,hi,aa,bb⟩ := fitBdry_k0_witness_shift w hk
  have a : countGe w.a' U = countGe c.n U-(i+w.W₁) := by
    change countGe (w.a.drop _) U = _
    rw [aa,List.drop_drop,ns_countGe_drop_antitone c.hn.2.2]
  have b : countGe w.b' V = countGe c.m V-((c.d-i)+(w.W₂+c.X.card)) := by
    change countGe (w.b.drop _) V = _
    rw [bb,List.drop_drop,ns_countGe_drop_antitone c.hm.2.2]
  have mass : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  have hid := c.hS i hi
  omega
theorem fitBdry_anchor_mixed_third {c : CaseIICtx} {j h U V : ℕ}
    (top : CaseIITopData c) (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hj : 3≤j) (hu : 2≤U) (hv : j≤V)
    (raw : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    3*layerW c.F h+w.w_star≤3*c.Δ := by
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  by_cases zero : layerW c.F h=0
  · omega
  have paid := fitBdry_realized_width top.hk0 w (show layerW c.F h+c.d+1=countGe c.n U+countGe c.m V by omega)
  have fit := fit_two w o
  have sh : w.a'.length≤w.w_star := by omega
  have src := fitBdry_open_multi_compare_witness w w top.hk0
  rw [o.hu1,show w.v=j by have := o.hu1; have := w.huv; omega,countGe_one_eq_length w.ha'] at src
  have p := fitBdry_open_budget_pack_three top w sh hj o.hnotZO src
  have m := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans ((fitBdry_open_filtered_mul ..).trans p)
  have gt : c.Δ<layerW c.F j := by
    by_contra! le
    exact o.hnotZO ⟨0,j-1,zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  have a := countGe_antitone_nat w.a' hu
  have b := countGe_antitone_nat w.b' hv
  omega
theorem fitBdry_match_opposite_original {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) :
    countGe c.n 2+countGe c.m 2 ≤ c.d+c.Δ+1 := by
  by_contra! big
  let H := countGe c.n 2+countGe c.m 2-(c.d+1)
  have he : H+c.d+1=countGe c.n 2+countGe c.m 2 := by
    dsimp only [H]
    omega
  have wpos : c.Δ < H := by linarith only [he,big]
  have ew := fitBdry_realized_width top.hk0 w he
  have es : H+c.swap.d+1=countGe c.swap.n 2+countGe c.swap.m 2 := he.trans (Nat.add_comm ..)
  have ev := fitBdry_realized_width (c := c.swap) top.hk0 v es
  change H+v.w_star ≤ c.Δ+(countGe v.a' 2+countGe v.b' 2-1) at ev
  rcases fitBdry_match_opposite_small top w v o p single with small | small
  · linarith only [ew,small,wpos,Nat.sub_add_cancel (by omega : 1 ≤ countGe w.a' 2+countGe w.b' 2)]
  · linarith only [ev,small,wpos,Nat.sub_add_cancel (by omega : 1 ≤ countGe v.a' 2+countGe v.b' 2)]
private lemma one_impossible {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hs : w.a'.length ≤ w.w_star) (big : c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length))<layerW c.F h)
    (small : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) : False := by
  have hc := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hs1 := isValidSeq_length_pos w.ha'
  have pos := Nat.sub_add_cancel (hs1.trans (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have diff : countGe w.b' h≤(countGe w.b' h-(w.w_star+1-w.a'.length))+(w.w_star+1-w.a'.length) :=
    sub_add_bound ..
  linarith only [hc,pos,small,diff,big]
theorem fitBdry_match_violation_low_counts {c : CaseIICtx} {j h : ℕ} (hk : c.k=0)
    (w : TrappedWitness c j) (short : w.a'.length ≤ w.w_star) (hh : 1 ≤ h)
    (mixed : h ≤ 2 ∨ countGe c.n 2+countGe c.m 2 ≤ c.d+c.Δ+1)
    (big : c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) < layerW c.F h) :
    c.n.length-countGe c.n h < c.m.length-countGe c.m h := by
  have pos : 1 ≤ layerW c.F h := (Nat.zero_le _).trans_lt big
  obtain ⟨_,_,U,V,hu,hv,sum,_,_,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS hh pos
  rw [hk,Nat.add_zero] at sum
  change layerW c.F h=countGe c.n U+countGe c.m V-c.d-1 at eq
  have raw : layerW c.F h+c.d+1=countGe c.n U+countGe c.m V := by omega
  have blue : c.n.length+countGe c.m h < layerW c.F h+c.d+1 := by
    by_contra! large
    let H := c.n.length+countGe c.m h-c.d-1
    have cap : H+c.d+1=countGe c.n 1+countGe c.m h := by
      rw [countGe_one_eq_length c.hn]
      dsimp only [H]
      omega
    have bound := fitBdry_realized_width hk w cap
    rw [countGe_one_eq_length w.ha'] at bound
    apply one_impossible w short big
    exact le_trans (Nat.add_le_add_right (by dsimp only [H]; omega) _) bound
  have u2 : 2 ≤ U := by
    by_contra! small
    rw [show U=1 by omega,show V=h by omega,countGe_one_eq_length c.hn] at raw
    omega
  have v1 : V=1 := by
    by_contra ne
    have a := countGe_antitone_nat c.n u2
    have b := countGe_antitone_nat c.m (show 2≤V by omega)
    omega
  rw [v1,show U=h by omega,countGe_one_eq_length c.hm] at raw
  have : countGe c.n h ≤ c.n.length := List.length_filter_le ..
  have : countGe c.m h ≤ c.m.length := List.length_filter_le ..
  omega
theorem fitBdry_match_opposite_cover {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (single : c.Ks.length=1) (hh : h ∈ Icc 2 c.D) (_hn : ¬IsZOCovered c h) :
    layerW c.F h ≤ c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) ∨
    layerW c.F h ≤ c.Δ+(countGe v.b' h-(v.w_star+1-v.a'.length)) := by
  by_contra! fails
  have cap := fitBdry_match_opposite_original top w v o p single
  have hh1 := (by decide : 1 ≤ 2).trans (mem_Icc.mp hh).1
  have left := fitBdry_match_violation_low_counts top.hk0 w
    ((Nat.le_add_right _ _).trans (fit_two w o)) hh1 (.inr cap) fails.1
  have right : c.swap.Δ+(countGe v.b' h-(v.w_star+1-v.a'.length)) < layerW c.swap.F h := by
    rw [swap_layerW_F]
    exact fails.2
  have rev := fitBdry_match_violation_low_counts (c := c.swap) top.hk0 v
    ((Nat.le_add_right _ _).trans (fit_two v p)) hh1
    (.inr ((Nat.add_comm (countGe c.m 2) (countGe c.n 2)).le.trans cap)) right
  exact (Nat.not_lt_of_ge left.le) rev
end Erdos561
end Mod220
section Mod221
open Finset
namespace Erdos561
private lemma ones_after_drop {B b : List ℕ} (val : IsValidSeq B) {t : ℕ}
    (eq : b=B.drop t) (nz : 1≤countGe b 2) :
    b.length-countGe b 2=B.length-countGe B 2 := by
  rw [eq,List.length_drop,ns_countGe_drop_antitone val.2.2]
  rw [eq,ns_countGe_drop_antitone val.2.2] at nz
  have cap : countGe B 2 ≤ B.length := List.length_filter_le ..
  omega
theorem fitBdry_extreme_blue_ones {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) :
    layerW c.F j < c.m.length-countGe c.m 2 := by
  obtain ⟨z₁,z₂⟩ := fitBdry_single_rest_zero w single
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have limits := fitBdry_match_counts top w o.hu1 ((by decide : 2≤3).trans hj)
  dsimp only at limits
  rw [z₁,z₂,Nat.zero_add,Nat.add_zero] at limits
  have tail := Nat.mul_le_mul_right (countGe w.b' j) (show 1≤j-2 by omega)
  have x := Nat.mul_le_mul_right c.X.card (show 1≤j-1 by omega)
  rw [Nat.one_mul] at tail x
  have long := limits.resolve_left (fun low => by
    linarith only [low,hs,large,tail,x,Nat.zero_le (countGe w.b' j),Nat.zero_le c.X.card])
  have nz : 1≤countGe w.b' 2 := by linarith only [large,Nat.zero_le w.w_star]
  obtain ⟨i,_,_,hb⟩ := fitBdry_k0_witness_shift w top.hk0
  have bw : w.b'=c.m.drop ((c.d-i)+c.X.card) := by
    change w.b.drop (w.W₂+c.X.card)=_
    rw [z₂,Nat.zero_add,hb,List.drop_drop]
  have same := ones_after_drop c.hm bw nz
  have ht : countGe w.b' 2 ≤ w.b'.length := List.length_filter_le ..
  have hv : w.v=j := by linarith only [o.hu1,w.huv]
  have width : layerW c.F j=(w.W₁+w.W₂+c.X.card)+(countGe w.a' w.u+countGe w.b' w.v-1) := w.hWh
  rw [z₁,z₂,Nat.zero_add,o.hu1,hv,countGe_one_eq_length w.ha'] at width
  linarith only [same,Nat.sub_add_cancel ht,width,long,tail,x,large,hs,
    Nat.sub_le (w.a'.length+countGe w.b' j) 1,Nat.zero_le (countGe w.b' j)]
theorem fitBdry_extreme_source_separation {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) {A B : List ℕ} (m : (A,B)∈c.F)
    (blue : 1≤countGe B 2) : countGe A j=0 := by
  obtain ⟨t,_,_,eb⟩ := fitBdry_source_drops top.hk0 m
  have same := ones_after_drop c.hm eb blue
  have pool := fitBdry_extreme_blue_ones top w o single hj large
  by_contra n
  have red : 1 ≤ countGe A j := Nat.pos_of_ne_zero n
  have vb : IsValidSeq B := (c.hF_val _ m).2
  have bp : 1 ≤ countGe B 1 := (countGe_one_eq_length vb).symm ▸ isValidSeq_length_pos vb
  have low := layerW_singleton_ge_of_countGe (c.hF_val _ m).1 vb red bp
  change countGe A j+countGe B 1-1 ≤ layerW {(A,B)} (j+1-1) at low
  rw [Nat.add_sub_cancel,countGe_one_eq_length vb] at low
  have ub : layerW {(A,B)} j ≤ layerW c.F j := by
    rw [layerW_eq_sup_singleton c.hF_val j ((by decide : 1≤3).trans hj)]
    exact Finset.le_sup (f := fun p => layerW {p} j) m
  linarith only [ub,low,red,pool,same,Nat.sub_le B.length (countGe B 2),
    Nat.sub_add_cancel (red.trans (Nat.le_add_right (countGe A j) B.length))]
theorem fitBdry_extreme_top_shape {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) :
    ∃ A B : List ℕ, ∃ _m : (A,B)∈c.F, 1≤countGe A 2 ∧ countGe A j=0 ∧
      1≤countGe B (c.D+3-j) ∧ A.length≤w.w_star ∧
      countGe A 2 ≤ countGe w.a' 2 + (w.w_star-w.a'.length) := by
  obtain ⟨A,B,m,ha,hb,eq,_⟩ := top.hex_top
  have a := (c.hF_val _ m).1
  have b := (c.hF_val _ m).2
  have ah := (getElem_ge_iff_lt_countGe a.2.2 (isValidSeq_length_pos a) 2).mp ha
  have bh := (getElem_ge_iff_lt_countGe b.2.2 (isValidSeq_length_pos b) 2).mp hb
  have red := fitBdry_extreme_source_separation top w o single hj large m bh
  have rh : A[0]'(isValidSeq_length_pos a)<j := by
    by_contra! hi
    have h := (getElem_ge_iff_lt_countGe a.2.2 (isValidSeq_length_pos a) j).mp hi
    exact Nat.not_lt_zero _ (red ▸ h)
  have bc : c.D+3-j ≤ B[0]'(isValidSeq_length_pos b) := by
    linarith only [rh,eq,Nat.sub_add_cancel (show j ≤ c.D+3 from w.hh_bounds.2.trans (Nat.le_add_right ..))]
  have maxcut := fitBdry_open_anchor_cutoff w top o
  rw [fitBdry_single_boundary_zero top w single,Nat.add_zero] at maxcut
  have bgt := (getElem_ge_iff_lt_countGe b.2.2 (isValidSeq_length_pos b) (c.D+3-j)).mp bc
  have bj : j ≤ B[0]'(isValidSeq_length_pos b) := by
    linarith only [bc,maxcut,Nat.sub_add_cancel (show j ≤ c.D+3 from w.hh_bounds.2.trans (Nat.le_add_right ..))]
  have blue := (getElem_ge_iff_lt_countGe b.2.2 (isValidSeq_length_pos b) j).mp bj
  obtain ⟨z₁,z₂⟩ := fitBdry_single_rest_zero w single
  have len := fitBdry_source_high_blue_length w top.hk0 o.hu1 m (z₂ ▸ blue)
  have bound := fitBdry_source_high_blue_counts w top.hk0 o.hu1 m (z₂ ▸ blue) 2
  rw [z₁,Nat.zero_add] at len
  rw [z₁,Nat.add_zero] at bound
  exact ⟨A,B,m,ah,red,bgt,len,bound⟩
private lemma extreme_top_count {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    {A B : List ℕ} (m : (A,B)∈c.F) (tall : 1 ≤ countGe B j) (len : A.length ≤ w.w_star) :
    2 + c.X.card ≤ countGe B j := by
  obtain ⟨i,hi,ai,bi⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t,ht,at',bt⟩ := fitBdry_source_drops top.hk0 m
  obtain ⟨zeroA,zeroB⟩ := fitBdry_single_rest_zero w single
  have a : w.a'=c.n.drop i := by
    change w.a.drop w.W₁ = _
    rw [zeroA, List.drop_zero, ai]
  have b : w.b'=c.m.drop ((c.d-i)+c.X.card) := by
    change w.b.drop (w.W₂+c.X.card) = _
    rw [zeroB, Nat.zero_add, bi, List.drop_drop]
  have eqA {L : List ℕ} {t : ℕ} (eq : L=c.n.drop t) (pos : 1≤L.length) :
      L.length+t=c.n.length := by
    rw [eq, List.length_drop] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have eqB {L : List ℕ} {t : ℕ} (eq : L=c.m.drop t) (pos : 1≤countGe L j) :
      countGe L j+t=countGe c.m j := by
    rw [eq, ns_countGe_drop_antitone c.hm.2.2] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have vj : w.v=j := by linarith only [o.hu1,w.huv]
  have yj := w.hyv_lo.trans_eq (congrArg (countGe w.b') vj)
  have width := w.hWh
  change layerW c.F j=(w.W₁+w.W₂+c.X.card)+(countGe w.a' w.u+countGe w.b' w.v-1) at width
  rw [o.hu1,vj,countGe_one_eq_length w.ha'] at width
  have mass : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  have trapped := (mem_trappedLayers_iff.mp w.hhT).2
  have pos := isValidSeq_length_pos w.ha'
  have needed : w.w_star+2 ≤ w.a'.length+countGe w.b' j := by
    linarith only [width,mass,trapped,Nat.zero_le (layerW c.F' j),
      Nat.sub_add_cancel (pos.trans (Nat.le_add_right w.a'.length (countGe w.b' j)))]
  linarith only [eqA a pos, eqA at' (isValidSeq_length_pos (c.hF_val _ m).1),
    eqB bt tall, eqB b ((by decide : 1≤2).trans yj), needed, len,
    Nat.sub_add_cancel (c.hS i hi), Nat.sub_add_cancel (c.hS t ht)]
private lemma refined_charge {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B)∈c.F) {j L X : ℕ}
    (many : 2+X ≤ countGe B j) (one : 1 ≤ countGe B L) (high : j ≤ L) :
    ∃ k, k < A.length ∧ 1+2*((L-1)/2)+2*((j-1)/2)*(1+X) ≤ k-k/c.D := by
  classical
  have val := (c.hF_val _ m).2
  let i : Fin B.length := ⟨0, isValidSeq_length_pos val⟩
  have first : L ≤ B[i] := (getElem_ge_iff_lt_countGe val.2.2 i.isLt L).mpr one
  let H := (univ : Finset (Fin B.length)).filter (fun x => j ≤ B[x])
  have mem : i ∈ H := mem_filter.mpr ⟨mem_univ _, high.trans first⟩
  have pop : H.card=countGe B j := (countGe_eq_card_fin B j).symm
  let v := fun x : Fin B.length => (B[x]-1)/2
  have charge : (H.erase i).card*((j-1)/2) ≤ ∑ x ∈ H.erase i, v x := by
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro x hx
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (mem_filter.mp (mem_of_mem_erase hx)).2 1)
  have first_charge : (L-1)/2 ≤ v i := Nat.div_le_div_right (Nat.sub_le_sub_right first 1)
  have all := sum_le_sum_of_subset (f := v) (subset_univ H)
  have erase := sum_erase_add H v mem
  have size : (1+X)*((j-1)/2) ≤ (H.erase i).card*((j-1)/2) := by
    apply Nat.mul_le_mul_right
    rw [card_erase_of_mem mem, pop]
    omega
  have sums : (L-1)/2 + ((j-1)/2)*(1+X) ≤ ∑ x, v x := by
    rw [Nat.mul_comm ((j-1)/2)]
    linarith only [charge,first_charge,all,erase,size]
  obtain ⟨k,ks,cpw⟩ := fitBdry_source_parity_charge_index top m
  change 1+2*(∑ x, v x) ≤ k-k/c.D at cpw
  refine ⟨k,ks,?_⟩
  calc
    1+2*((L-1)/2)+2*((j-1)/2)*(1+X) = 1+2*((L-1)/2+((j-1)/2)*(1+X)) := by ring
    _ ≤ k-k/c.D := by linarith only [sums,cpw]
theorem fitBdry_extreme_single_size {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) :
    c.D+3+2*((j-1)/2)*c.X.card ≤ w.w_star := by
  obtain ⟨A,B,m,_,_,one,len,_⟩ := fitBdry_extreme_top_shape top w o single hj large
  have cut := fitBdry_open_anchor_cutoff w top o
  have b := fitBdry_single_boundary_zero top w single
  rw [b, Nat.add_zero] at cut
  have above : j ≤ c.D+3-j := by omega
  have two := extreme_top_count top w o single m (one.trans (countGe_antitone_nat B above)) len
  obtain ⟨k,ks,charge⟩ := refined_charge top m two one above
  have parity := (c.hK_bounds w.hK).2.1
  change (c.D-w.b_star)%2=0 at parity
  rw [b, Nat.sub_zero] at parity
  have top_charge : 2*((c.D+3-j-1)/2)+2*((j-1)/2)=c.D := by omega
  have total : c.D+1+2*((j-1)/2)*c.X.card ≤ k-k/c.D := by
    rw [Nat.mul_add,Nat.mul_one] at charge
    linarith only [charge,top_charge]
  have kd : c.D ≤ k := by
    linarith only [total, Nat.sub_le k (k/c.D), Nat.zero_le (2*((j-1)/2)*c.X.card)]
  have dpos : 0 < c.D := (by decide : 0<5).trans_le c.hD5
  have kd1 : 1 ≤ k/c.D := (Nat.le_div_iff_mul_le dpos).mpr (by simpa only [Nat.one_mul] using kd)
  have out := Nat.sub_add_cancel (Nat.div_le_self k c.D)
  linarith only [total,kd1,out,ks,len]
end Erdos561
end Mod221
section Mod222
open Finset
namespace Erdos561
private lemma mixed_capacity {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) :
    countGe w.a' 2+countGe w.b' 3 ≤ w.w_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hx : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  have cap := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3 ≤ w.a.length at cap
  have zero := (fitBdry_single_rest_zero w single).1
  have eq : w.a'=w.a := by change w.a.drop w.W₁=_; rw [zero,List.drop_zero]
  have blue : countGe w.b' 3 ≤ countGe w.b 3 := by
    change countGe (w.b.drop _) 3 ≤ _
    rw [ns_countGe_drop_antitone w.hb.2.2]
    exact Nat.sub_le ..
  rw [← eq] at cap
  linarith only [cap,blue,Nat.zero_le (countGe w.b 3),hx,fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO,
    Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
lemma fitBdry_single_raw_capacity {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) :
    countGe c.n 2+countGe c.m 3 ≤ c.d+c.Δ := by
  obtain ⟨i,hi,aa,bb⟩ := fitBdry_k0_witness_shift w top.hk0
  have a : countGe w.a' 2=countGe c.n 2-(i+w.W₁) := by
    change countGe (w.a.drop _) 2=_
    rw [aa,List.drop_drop,ns_countGe_drop_antitone c.hn.2.2]
  have b : countGe w.b' 3=countGe c.m 3-((c.d-i)+(w.W₂+c.X.card)) := by
    change countGe (w.b.drop _) 3=_
    rw [bb,List.drop_drop,ns_countGe_drop_antitone c.hm.2.2]
  have sub (x y : ℕ) : x ≤ x-y+y := by omega
  have mass : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  linarith only [a,b,sub (countGe c.n 2) (i+w.W₁),sub (countGe c.m 3) ((c.d-i)+(w.W₂+c.X.card)),
    mass,Nat.sub_add_cancel (c.hS i hi),mixed_capacity top w o single]
lemma shiftFam_mem_of_positive_counts {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d t U V k : ℕ} {S : Finset ℕ} (hk : k=0) (ht : t∈S) (a : t<countGe n U) (b : d-t<countGe m V) :
    (n.drop t,m.drop (d-t))∈shiftFam n m d S k := by
  subst k
  have ne {l : List ℕ} {i u : ℕ} (v : i<countGe l u) : l.drop i ≠ [] := by
    intro nil
    have e := congrArg List.length nil
    rw [List.length_drop,List.length_nil] at e
    have bound : countGe l u≤l.length := List.length_filter_le ..
    omega
  exact mem_shiftFam_iff.mpr ⟨⟨ne a,ne b⟩,t,ht,0,le_rfl,
    (dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))).symm,
    (dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))).symm⟩
private lemma residual_head_separation {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) {t : ℕ} (ht : t∈c.S')
    (a : t<countGe c.n j) (b : c.d+c.Δ-t<countGe c.m 2) : False := by
  obtain ⟨i,hi,z,hz,rfl⟩ := mem_finsetAdd_iff.mp ht
  have zle : z≤c.Δ := achievableSet_le_delta c.hnd hz
  have ile := c.hS i hi
  have ai : i<countGe c.n j := (Nat.le_add_right ..).trans_lt a
  have bi : c.d-i<countGe c.m 2 := by omega
  have mem : (c.n.drop i,c.m.drop (c.d-i))∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 hi ai bi
  have blue : 1≤countGe (c.m.drop (c.d-i)) 2 := by rw [ns_countGe_drop_antitone c.hm.2.2]; omega
  have no := fitBdry_extreme_source_separation top w o single hj large mem blue
  rw [ns_countGe_drop_antitone c.hn.2.2] at no
  omega
private lemma outside_covered {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) (above : j<h)
    (hh : h ∈ Icc 2 c.D) (out : h∉c.T) : IsZOCovered c h := by
  have le : layerW c.F h ≤ c.Δ+layerW c.F' h :=
    Nat.le_of_not_gt (fun gt => out (mem_trappedLayers_iff.mpr ⟨hh,gt⟩))
  by_cases pos : 1≤layerW c.F' h
  swap
  · rw [Nat.eq_zero_of_not_pos pos,Nat.add_zero] at le
    exact ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  have hh2 := (mem_Icc.mp hh).1
  obtain ⟨t,ht,U,V,u,v,eq,ar,br,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS'
    ((by decide : 1≤2).trans hh2) pos
  rw [top.hk0,Nat.add_zero] at eq
  have mem : (c.n.drop t,c.m.drop (c.d+c.Δ-t)) ∈ c.F' := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht ar br
  have va := (c.hF'_val _ mem).1
  have vb := (c.hF'_val _ mem).2
  let A := c.n.drop t
  let B := c.m.drop (c.d+c.Δ-t)
  have a : 1 ≤ countGe A U := by dsimp only [A]; rw [ns_countGe_drop_antitone c.hn.2.2]; omega
  have b : 1 ≤ countGe B V := by dsimp only [B]; rw [ns_countGe_drop_antitone c.hm.2.2]; omega
  have same : layerW c.F' h=countGe A U+countGe B V-1 := by
    change layerW c.F' h=_ at width
    dsimp only [A,B]
    rw [width,ns_countGe_drop_antitone c.hn.2.2,ns_countGe_drop_antitone c.hm.2.2]
    have rt := c.hS' t ht
    omega
  by_cases pu : U=1
  · have vh : V=h := by omega
    rw [pu,vh,countGe_one_eq_length va] at same
    have tau := arrows_starForest_v1_le_tauAB vb va (arrows_symm (c.hH_arr _ mem)) hh2 (vh ▸ b) (isValidSeq_length_pos va)
    rw [Nat.add_comm] at tau
    exact ⟨h-1,0,Nat.add_zero _,Or.inr (Or.inl rfl),by linarith only [tau,same,le]⟩
  by_cases pv : V=1
  · have uh : U=h := by omega
    rw [pv,uh,countGe_one_eq_length vb] at same
    have tau := arrows_starForest_v1_le_tauAB va vb (c.hH_arr _ mem) hh2 (uh ▸ a) (isValidSeq_length_pos vb)
    exact ⟨h-1,0,Nat.add_zero _,Or.inr (Or.inl rfl),by linarith only [tau,same,le]⟩
  have v2 : V=2 := by
    by_contra ne
    have a2 := ar.trans_le (countGe_antitone_nat c.n (show 2≤U by omega))
    have b3 := br.trans_le (countGe_antitone_nat c.m (show 3≤V by omega))
    have cap := fitBdry_single_raw_capacity top w o single
    linarith only [a2,b3,cap,Nat.sub_add_cancel (c.hS' t ht)]
  exact False.elim (residual_head_separation top w o single hj large ht
    (ar.trans_le (countGe_antitone_nat c.n (show j≤U by omega))) (v2 ▸ br))
theorem fitBdry_extreme_above_pure {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (above : j<h) (hh : h∈Icc 2 c.D) (hn : ¬IsZOCovered c h) :
    layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
  have trapped : h∈c.T := Classical.byContradiction (fun out =>
    hn (outside_covered top w o single hj large above hh out))
  let z := c.witness_of_mem_T trapped
  have v2 : 2≤z.v := lt_of_le_of_ne z.hv1 (Ne.symm (hno h trapped hn z))
  have compare := fitBdry_open_multi_compare_witness w z top.hk0
  have pure : z.u=1 := by
    by_contra ne
    have u2 : 2≤z.u := lt_of_le_of_ne z.hu1 (Ne.symm ne)
    have v : z.v=2 := by
      by_contra oth
      have cap := mixed_capacity top w o single
      have ua := countGe_antitone_nat w.a' u2
      have vb := countGe_antitone_nat w.b' (show 3≤z.v by omega)
      have positive : c.Δ<layerW c.F h := Nat.lt_of_not_ge (fun sm =>
        hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,sm.trans (Nat.le_add_right ..)⟩)
      linarith only [cap,ua,vb,compare,positive,Nat.sub_le (countGe w.a' z.u+countGe w.b' z.v) 1]
    have uj : j≤z.u := by have eq := z.huv; omega
    have red : 1 ≤ countGe z.a z.u := by
      have hp := z.hxu_lo
      change c.X.card+2 ≤ countGe (z.a.drop z.W₁) z.u at hp
      rw [ns_countGe_drop_antitone z.ha.2.2] at hp
      omega
    have blue : 1 ≤ countGe z.b 2 := by
      have hp := z.hyv_lo
      change 2 ≤ countGe (z.b.drop _) z.v at hp
      rw [v,ns_countGe_drop_antitone z.hb.2.2] at hp
      omega
    have no := fitBdry_extreme_source_separation top w o single hj large z.hmem blue
    exact Nat.not_lt_zero _ (no ▸ (red.trans (countGe_antitone_nat z.a uj)))
  have vh : z.v=h := by linarith only [pure,z.huv]
  rw [pure,vh,countGe_one_eq_length w.ha'] at compare
  exact compare
theorem fitBdry_extreme_slice_before {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (z : FitBdryViolatingSlice w h) : 3≤h ∧ h<j := by
  have hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2 := by
    rw [fitBdry_single_boundary_zero top w single,gap2Q,Nat.add_zero]
    omega
  have lo : 3≤h := by
    have ht := (mem_Icc.mp z.hh).1
    have neq : h≠2 := fun eq => z.hnotZO (eq ▸ fitBdry_y2_gt_q2_ZO2 top w hno hit)
    omega
  refine ⟨lo,?_⟩
  by_contra! ge
  have pure : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
    rcases lt_or_eq_of_le ge with up | rfl
    · exact fitBdry_extreme_above_pure top w o single hj large hno up z.hh z.hnotZO
    · have hb := fitBdry_open_multi_compare_witness w w top.hk0
      rw [o.hu1,show w.v=j by linarith only [o.hu1,w.huv],countGe_one_eq_length w.ha'] at hb
      exact hb
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have bound := (fitBdry_open_multi_anchor_bound w hs z.hnotZO pure).1
  have trunc (x y : ℕ) : x ≤ x-y+y := by omega
  linarith only [bound,z.hgt,trunc (countGe w.b' h) (w.w_star+1-w.a'.length)]
end Erdos561
end Mod222
section Mod223
open Finset
namespace Erdos561
private lemma supported_prefix {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j)
    (h2 : 2≤h) (source : ∃ t∈c.S,t<countGe c.n h ∧ c.d-t<countGe c.m 2) :
    layerW c.F h≤c.Δ+layerW c.F' h ∧
    (3≤h → layerW c.F h≤c.Δ+tauAB c.H (h-1) 0) := by
  obtain ⟨t,ht,red,blue⟩ := source
  have short : w.a'.length ≤ w.w_star := by
    linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have mass : w.w_star+c.X.card=c.Δ := by
    have a := w.hsumΔ
    change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at a
    simpa only [za,zb,Nat.zero_add,Nat.add_zero] using a
  have aa : w.a'=w.a := by change w.a.drop w.W₁=_; rw [za,List.drop_zero]
  have bb : w.b'=w.b.drop c.X.card := by change w.b.drop (w.W₂+c.X.card)=_; rw [zb,Nat.zero_add]
  rw [aa] at packing short
  rw [bb,ns_countGe_drop_antitone w.hb.2.2] at large packing
  have y3 := countGe_antitone_nat w.b hj
  have charge := fitBdry_count_two_layers w.b (by decide : 2≤3)
  change countGe w.b 2+1*countGe w.b 3 ≤ excessSum w.b at charge
  rw [Nat.one_mul] at charge
  have long := ((fitBdry_source_matching_obstruction top w.hmem).1).resolve_left
    (show ¬excessSum w.b < w.a.length by omega)
  obtain ⟨i,hi,ai,bi⟩ := fitBdry_k0_witness_shift w top.hk0
  have ai2 : countGe c.n 2 ≤ countGe w.a 2+i := by
    rw [ai,ns_countGe_drop_antitone c.hn.2.2]; omega
  have bi2 : countGe w.b 2+(c.d-i)=countGe c.m 2 := by
    rw [bi,ns_countGe_drop_antitone c.hm.2.2] at large ⊢
    omega
  have blen : w.b.length+(c.d-i)=c.m.length := by
    have pos := isValidSeq_length_pos w.hb
    rw [bi,List.length_drop] at pos ⊢
    omega
  have td := c.hS t ht
  have id := c.hS i hi
  have kill (u : ℕ) (u2 : 2≤u) : countGe c.n u+countGe c.m 2 ≤ countGe c.n h+c.m.length := by
    have n2 := countGe_antitone_nat c.n u2
    omega
  have keep : c.d+c.Δ-t<c.m.length := by omega
  have rt : t∈c.S' := by simpa only [za,Nat.add_zero] using fitBdry_shift_mem_S' w ht
  have mr := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 rt red ((countGe_one_eq_length c.hm).symm ▸ keep)
  have val := c.hF'_val _ mr
  have red' : 1≤countGe (c.n.drop t) h := by rw [ns_countGe_drop_antitone c.hn.2.2]; omega
  have tau := arrows_starForest_v1_le_tauAB val.1 val.2 (c.hH_arr _ mr)
    (show 2≤h by omega) red' (isValidSeq_length_pos val.2)
  change countGe (c.n.drop t) h+(c.m.drop (c.d+c.Δ-t)).length-1 ≤ tauAB c.H (h-1) 0 at tau
  rw [ns_countGe_drop_antitone c.hn.2.2,List.length_drop] at tau
  have pureBlue (h3 : 3≤h) : c.n.length+countGe c.m h ≤ countGe c.n h+c.m.length := by
    have an := isValidSeq_length_pos w.ha
    have al := congrArg List.length ai
    rw [List.length_drop] at al
    have bh : countGe c.m h ≤ countGe w.b 3+(c.d-i) := by
      have bh3 := countGe_antitone_nat c.m h3
      rw [bi,ns_countGe_drop_antitone c.hm.2.2]
      omega
    omega
  have residual := layerW_shiftFam_ge_of_UV (k := c.k) c.hn c.hm c.hS' rt
    (show 1≤h by omega) (show 1≤h by omega) (by decide : 1≤1)
    (by rw [top.hk0,Nat.add_zero]) red ((countGe_one_eq_length c.hm).symm ▸ keep)
  change countGe c.n h+countGe c.m 1-(c.d+c.Δ)-1 ≤ layerW c.F' h at residual
  rw [countGe_one_eq_length c.hm] at residual
  have alt (two : h=2) : countGe c.n 1+countGe c.m 2-(c.d+c.Δ)-1 ≤ layerW c.F' h := by
    subst h
    have ar : i < countGe c.n 1 := by
      have pos := isValidSeq_length_pos w.ha
      rw [ai,List.length_drop] at pos
      rw [countGe_one_eq_length c.hn]
      omega
    have ri : i∈c.S' := by simpa only [za,Nat.add_zero] using fitBdry_shift_mem_S' w hi
    exact layerW_shiftFam_ge_of_UV c.hn c.hm c.hS' ri (by decide) (by decide) (by decide)
      (by rw [top.hk0]) ar (by omega)
  by_cases free : layerW c.F h≤c.Δ
  · exact ⟨free.trans (Nat.le_add_right ..),fun _ => free.trans (Nat.le_add_right ..)⟩
  obtain ⟨_,_,U,V,u,v,eq,_,_,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS
    (show 1≤h by omega) (show 1≤layerW c.F h by omega)
  change layerW c.F h = countGe c.n U+countGe c.m V-c.d-1 at width
  rw [top.hk0,Nat.add_zero] at eq
  by_cases first : h=2 ∧ U=1
  · rw [first.2,show V=2 by have := first.1; omega] at width
    have bound := alt first.1
    exact ⟨by omega,fun impossible => by have := first.1; omega⟩
  have fin : layerW c.F h+c.d+1≤countGe c.n h+c.m.length := by
    by_cases v1 : V=1
    · rw [v1,show U=h by omega,countGe_one_eq_length c.hm] at width
      omega
    by_cases u1 : U=1
    · rw [u1,show V=h by omega,countGe_one_eq_length c.hn] at width
      have bound := pureBlue (by omega)
      omega
    by_cases vtwo : V=2
    · have cmp := kill U (by omega)
      rw [vtwo] at width
      omega
    have n2 := countGe_antitone_nat c.n (show 2≤U by omega)
    have m3 := countGe_antitone_nat c.m (show 3≤V by omega)
    have small := fitBdry_single_raw_capacity top w o single
    omega
  exact ⟨by omega,fun _ => by omega⟩
theorem fitBdry_extreme_mixed_source {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬IsZOCovered c h)
    (mixed : ¬layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    layerW c.F h+c.d+1 ≤ countGe c.n (h-1)+countGe c.m 2 ∧
    ∃ t ∈ c.S, t<countGe c.n (h-1) ∧ c.d-t<countGe c.m 2 := by
  have high : c.Δ < layerW c.F h := by
    by_contra! le
    exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  obtain ⟨U,V,hu,hv,eq,bnd,raw,src⟩ := fitBdry_nonZO_uv_with_source top.hk0 w hno hh hn
  have u2 : 2≤U := by
    by_contra! small
    rw [show U=1 by omega,show V=h by omega,countGe_one_eq_length w.ha'] at bnd
    exact mixed bnd
  have vtwo : V=2 := by
    by_contra ne
    have ac := countGe_antitone_nat c.n u2
    have bc := countGe_antitone_nat c.m (show 3≤V by omega)
    linarith only [ac,bc,raw,high,fitBdry_single_raw_capacity top w o single]
  have ue : U=h-1 := by omega
  rw [ue,vtwo] at raw src
  exact ⟨raw,src⟩
theorem fitBdry_extreme_mixed_frontier {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬IsZOCovered c h)
    (mixed : ¬layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    (∃ t ∈ c.S, t<countGe c.n (h-1) ∧ c.d-t<countGe c.m 2) ∧
    ¬∃ t ∈ c.S, t<countGe c.n h ∧ c.d-t<countGe c.m 2 := by
  obtain ⟨_,src⟩ := fitBdry_extreme_mixed_source top w o single hno hh hn mixed
  have h3 : 3≤h := by
    by_contra! low
    have two : h=2 := by have := (mem_Icc.mp hh).1; omega
    have trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2 := by
      rw [fitBdry_single_boundary_zero top w single,gap2Q,Nat.add_zero]
      omega
    exact hn (two ▸ fitBdry_y2_gt_q2_ZO2 top w hno trigger)
  refine ⟨src,?_⟩
  intro support
  have covered := supported_prefix top w o single hj large packing (mem_Icc.mp hh).1 support
  exact hn ⟨h-1,0,Nat.add_zero _,Or.inr (Or.inl rfl),covered.2 h3⟩
private lemma violating_mixed {c : CaseIICtx} {j r : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r) :
    ¬layerW c.F r+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' r-1) := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hp := isValidSeq_length_pos w.ha'
  have hz := z.hgt
  omega
theorem fitBdry_extreme_unique_mixed {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (z : FitBdryViolatingSlice w r) {h : ℕ} (hh : h∈Icc 2 c.D) (hn : ¬IsZOCovered c h)
    (different : h≠r) : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
  by_contra absent
  obtain ⟨left,noLeft⟩ := fitBdry_extreme_mixed_frontier top w o single hj large packing hno hh hn absent
  obtain ⟨right,noRight⟩ := fitBdry_extreme_mixed_frontier top w o single hj large packing hno z.hh z.hnotZO (violating_mixed w o z)
  have mono {u v : ℕ} (uv : u≤v) :
      (∃ t∈c.S,t<countGe c.n v ∧ c.d-t<countGe c.m 2) →
      (∃ t∈c.S,t<countGe c.n u ∧ c.d-t<countGe c.m 2) := by
    rintro ⟨t,ht,ar,bl⟩
    exact ⟨t,ht,ar.trans_le (countGe_antitone_nat c.n uv),bl⟩
  rcases lt_or_gt_of_ne different with less|more
  · exact noLeft (mono (by omega : h≤r-1) right)
  · exact noRight (mono (by omega : r≤h-1) left)
theorem fitBdry_extreme_prefix_before {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (z : FitBdryViolatingSlice w r) {h : ℕ} (pos : 1≤h) (below : h<r) :
    layerW c.F h ≤ c.Δ+layerW c.F' h ∧
      (3≤h → layerW c.F h ≤ c.Δ+tauAB c.H (h-1) 0) := by
  by_cases one : h=1
  · subst h
    exact ⟨c.h1_untrapped,fun small => by omega⟩
  obtain ⟨⟨t,ht,red,blue⟩,_⟩ := fitBdry_extreme_mixed_frontier top w o single hj large packing
    hno z.hh z.hnotZO (violating_mixed w o z)
  exact supported_prefix top w o single hj large packing (by omega)
    ⟨t,ht,red.trans_le (countGe_antitone_nat c.n (by omega : h≤r-1)),blue⟩
end Erdos561
end Mod223
section Mod224
namespace Erdos561
open Finset
open scoped Classical
private lemma cross_ones {c : CaseIICtx} {r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c 3) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1) :
    c.m.length-countGe c.m 2 < countGe w.b' 3 := by
  obtain ⟨u,v,hu,hv,eq,bound,raw,t,mem,red,blue⟩ :=
    fitBdry_nonZO_uv_with_source top.hk0 w hno z.hh z.hnotZO
  have gt := z.hgt
  have sh : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have u2 : 2≤u := by
    by_contra! small
    have ou : u=1 := by omega
    rw [ou,show v=r by omega,countGe_one_eq_length w.ha'] at bound
    omega
  have row := layerW_shiftFam_ge_of_UV (k:=c.k) c.hn c.hm c.hS mem ((by decide : 1≤2).trans (mem_Icc.mp z.hh).1)
    (U:=u) (V:=v) hu (by omega) (by rw [top.hk0];omega) red blue
  change _≤layerW c.F r at row
  have rawEq : layerW c.F r=countGe c.n u+countGe c.m v-c.d-1 := by omega
  have v2 : v=2 := by
    by_contra nv
    have cut := fitBdry_anchor_mixed_third top w o (by decide) u2 (by omega : 3≤v) rawEq
    omega
  have anchor := fitBdry_open_mixed_anchor_eq w o.hu1
  have u3 : 3≤u := by
    by_contra! low
    have er : r=3 := by omega
    rw [er] at gt
    have y : 2≤countGe w.b' 3 := by
      have h := w.hyv_lo
      change 2≤countGe w.b' w.v at h
      rwa [show w.v=3 by have := w.huv;have := o.hu1;omega] at h
    omega
  subst v
  have rr : t<countGe c.n 3 := red.trans_le (countGe_antitone_nat c.n u3)
  have bl := Nat.lt_of_lt_of_le blue (List.length_filter_le ..)
  have low := layerW_shiftFam_ge_of_UV (h:=3) (k:=c.k) c.hn c.hm c.hS mem (by decide)
    (U:=3) (V:=1) (by decide) (by decide) (by rw [top.hk0]) rr ((countGe_one_eq_length c.hm).symm ▸ bl)
  change _≤layerW c.F 3 at low
  rw [countGe_one_eq_length c.hm] at low
  have order := countGe_antitone_nat c.n u3
  have len : countGe c.m 2≤c.m.length := List.length_filter_le ..
  have y := w.hyv_lo
  change 2≤countGe w.b' w.v at y
  rw [show w.v=3 by have := w.huv;have := o.hu1;omega] at y
  clear * - raw low order gt anchor sh len y
  omega
set_option maxHeartbeats 600000 in
theorem fitBdry_five_cross_credit {c : CaseIICtx} {r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c 3) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (big : w.w_star+2≤countGe w.b' 2) (pack : 3*countGe w.b' 3≤w.w_star)
    (degree : c.D=5) (need : c.need=3) (bonus : 3≤c.Bonus)
    (last : layerW c.F 5=countGe c.n 4+countGe c.m 2-c.d-1)
    (source : ∃t∈c.S,t<countGe c.n 2 ∧ c.d-t<countGe c.m 5) :
    min (countGe w.b' 3) (2*(w.w_star+1-w.a'.length)-excessSum w.a') ≤
      c.Bonus+(c.Δ-layerW c.F c.D) := by
  have ones := cross_ones top w o z hno
  obtain ⟨t,mem,red,blue⟩ := source
  have eqt := c.hS t mem
  have low := layerW_shiftFam_ge_of_UV (h:=6) (k:=c.k) c.hn c.hm c.hS mem (by decide)
    (U:=2) (V:=5) (by decide) (by decide) (by rw [top.hk0]) red blue
  change _≤layerW c.F 6 at low
  have upper : layerW c.F 6=3 := by simpa only [degree] using top.hneed_eq.symm.trans need
  rw [upper] at low
  have src := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 mem red blue
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  change (A,B)∈c.F at src
  have ar : countGe A 2=countGe c.n 2-t := ns_countGe_drop_antitone c.hn.2.2 _ _
  have br (i) : countGe B i=countGe c.m i-(c.d-t) := ns_countGe_drop_antitone c.hm.2.2 _ _
  have al : A.length=c.n.length-t := List.length_drop
  have bl : B.length=c.m.length-(c.d-t) := List.length_drop
  obtain ⟨i,hi,ai,bi⟩ := fitBdry_k0_witness_shift w top.hk0
  have eqi := c.hS i hi
  have aw (v) : countGe w.a v=countGe c.n v-i := by rw [ai,ns_countGe_drop_antitone c.hn.2.2]
  have bw (v) : countGe w.b v=countGe c.m v-(c.d-i) := by rw [bi,ns_countGe_drop_antitone c.hm.2.2]
  have wl : w.b.length=c.m.length-(c.d-i) := by rw [bi,List.length_drop]
  have wa : w.a.length=c.n.length-i := by rw [ai,List.length_drop]
  have ba (v) : countGe w.b' v=countGe w.b v-(w.W₂+c.X.card) := ns_countGe_drop_antitone w.hb.2.2 _ _
  have charge := fitBdry_count_two_layers w.b (by decide : 2≤3)
  simp only [Nat.reduceSub,Nat.one_mul] at charge
  have b2 := ba 2
  have b3 := ba 3
  have u := bw 2
  have fit := (fitBdry_source_matching_obstruction top w.hmem).1
  have long : excessSum w.b < w.a.length := by
    rcases fit with yes|no
    · exact yes
    · clear * - charge no b2 big ones u wl b3 pack
      omega
  have sh : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have drop : w.a'.length=w.a.length-w.W₁ := List.length_drop
  have nz := isValidSeq_length_pos w.ha'
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have raw : layerW c.F 5≤countGe w.a 4+countGe w.b 2-1 := by have := aw 4;omega
  have AN := countGe_antitone_nat c.n (by decide : 2≤4)
  have BM := countGe_antitone_nat c.m (by decide : 2≤5)
  have alt := (fitBdry_source_matching_obstruction top src).1
  have cp := fitBdry_count_two_layers B (by decide : 2≤5)
  change countGe B 2+3*countGe B 5≤excessSum B at cp
  have b2t := br 2
  have b5t := br 5
  rw [degree]
  have first : layerW c.F 5+countGe w.b' 3+2≤countGe w.a 4+w.a.length := by
    clear * - raw charge long b3 big b2
    omega
  have redLength : w.a.length+(w.w_star+1-w.a'.length)≤c.Δ+1 := by
    clear * - drop nz mass sh
    omega
  by_cases empty : countGe w.a 4=0
  · clear * - first redLength empty bonus
    omega
  have inside := aw 4
  have topSize : layerW c.F 5+countGe B 5≤countGe B 2+3 := by
    clear * - last AN BM b2t b5t low red blue eqt
    omega
  rcases alt with short | many
  · have second : layerW c.F 5+countGe w.a 4≤w.a.length+1 := by
      clear * - topSize short cp ar b5t blue low red al wa inside AN empty eqt
      omega
    clear * - first redLength second bonus
    omega
  · have tiny : layerW c.F 5≤countGe w.b' 3+1 := by
      clear * - topSize cp many b2t b5t ones bl blue BM
      omega
    clear * - tiny pack mass bonus
    omega
end Erdos561
end Mod224
section Mod225
namespace Erdos561
private lemma three_mass {c : CaseIICtx} {j h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (hn : ¬IsZOCovered c h)
    (bound : layerW c.F h+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (hu : 2 ≤ U) (three : 3≤V) : w.a'.length+6+2*(w.W₂+c.X.card) ≤ w.W₁ := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have x2 : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  have budget : countGe w.a' U+w.a'.length ≤ w.w_star := by
    linarith only [countGe_antitone_nat w.a' hu,x2,fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO,
      Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
  have hd : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun q =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,q.trans (Nat.le_add_right ..)⟩)
  have ypos : w.a'.length+2 ≤ countGe w.b' V := by
    have both : 1 ≤ countGe w.a' U+countGe w.b' V := by
      by_contra hn
      have ze := Nat.eq_zero_of_not_pos hn
      have bad := bound
      rw [ze,Nat.zero_sub,Nat.add_zero] at bad
      linarith only [bad,hd,Nat.zero_le w.w_star]
    linarith only [budget,hd,bound,Nat.sub_add_cancel both]
  have y3 : w.a'.length+2 ≤ countGe w.b' 3 := ypos.trans (countGe_antitone_nat w.b' three)
  let P := w.W₂+c.X.card
  have drop : countGe w.b' 3 + P=countGe w.b 3 := by
    change w.a'.length+2 ≤ countGe (w.b.drop P) 3 at y3
    change countGe (w.b.drop P) 3+P=countGe w.b 3
    rw [ns_countGe_drop_antitone w.hb.2.2] at y3 ⊢
    exact Nat.sub_add_cancel (by omega)
  have len : w.a'.length+w.W₁=w.a.length := by
    have pos := isValidSeq_length_pos w.ha'
    change 1 ≤ (w.a.drop w.W₁).length at pos
    change (w.a.drop w.W₁).length+w.W₁=w.a.length
    rw [List.length_drop] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have cpw := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3 ≤ w.a.length at cpw
  change w.a'.length+6+2*P ≤ w.W₁
  linarith only [y3,drop,len,cpw]
theorem fitBdry_violating_three_mass {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w h)
    (three : 3 ≤ z.V) : w.a'.length+6+2*(w.W₂+c.X.card) ≤ w.W₁ := by
  exact three_mass top w o z.hnotZO z.hbound z.hU three
theorem fitBdry_single_violating_blue_le_two {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w h)
    (single : c.Ks.length=1) : z.V ≤ 2 := by
  by_contra! high
  have req := fitBdry_violating_three_mass top w o z high
  rw [(fitBdry_single_rest_zero w single).1] at req
  linarith only [req,Nat.zero_le w.a'.length,Nat.zero_le (w.W₂+c.X.card)]
end Erdos561
end Mod225
section Mod226
open Finset
namespace Erdos561
structure FitBdryOnlyWide {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) where
  M : ℕ
  hM : 3 ≤ M
  beforeAnchor : M+1 < j
  donor : FitBdryViolatingSlice w (M+1)
  red : 3 ≤ donor.U
  blue : 2 ≤ donor.V
  trigger : gap2Q w.w_star w.b_star donor.V < countGe w.b' donor.V
  lower : ∀ h ∈ Icc 4 M, IsZOCovered c h
  upper : ∀ h ∈ Icc (M+2) c.D, ¬IsZOCovered c h →
    layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)
  prefixFails : ¬ ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h
  second : donor.V=2 → layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1)
  components : 3 ≤ donor.V → w.a'.length+6+2*(w.W₂+c.X.card) ≤ w.W₁
theorem fitBdry_open_only_wide_or {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (dom3 : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (wide : FitBdryMixedWide w) : c.Goal ∨ Nonempty (FitBdryOnlyWide w) := by
  classical
  by_cases done : c.Goal
  · exact Or.inl done
  have h3 := Classical.byContradiction (fun hn => done (fitBdry_open_wide_nonZO_three_close top w o hno big hit hw wide hn))
  obtain ⟨g,hg,ng,bad,_,U,V,hU,hV,uv,_,size,dom,trig,_⟩ := wide
  let I := (Icc 4 c.D).filter (fun h => ¬IsZOCovered c h)
  have gmem : g ∈ I := mem_filter.mpr ⟨hg,ng⟩
  have ne : I.Nonempty := ⟨g,gmem⟩
  let s := I.min' ne
  obtain ⟨hs,ns⟩ := mem_filter.mp (I.min'_mem ne)
  have hs4 := (mem_Icc.mp hs).1
  have hsD := (mem_Icc.mp hs).2
  have sg : s ≤ g := I.min'_le g gmem
  have mid (h : ℕ) (hm : h ∈ Icc 4 (s-1)) : IsZOCovered c h := by
    by_contra hn
    have low : s ≤ h := I.min'_le h (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (mem_Icc.mp hm).2.trans ((Nat.sub_le ..).trans hsD)⟩,hn⟩)
    have up := (mem_Icc.mp hm).2
    omega
  have eq : s=g := le_antisymm sg (Nat.le_of_not_gt (fun lt => done (fitBdry_open_wide_later_close top w o hno big hit hw h3
    hs4 hsD ns mid lt (mem_Icc.mp hg).2 hU hV uv size dom trig)))
  let M := s-1
  have hM : 3 ≤ M := by change 3 ≤ s-1; omega
  have hm : M+1=g := (Nat.sub_add_cancel ((by decide : 1 ≤ 4).trans hs4)).trans eq
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,(countGe_antitone_nat w.b' hV).trans hw]
  have HD : M+1 ≤ c.D := hm ▸ (mem_Icc.mp hg).2
  rw [← hm] at ng uv dom bad
  obtain solved | ⟨anchor,tail⟩ := fitBdry_open_wide_only_tail top w o hno big hit hw h3 hM HD ng mid hU hV hx dom bad
  · exact Or.inl solved
  have prefixFails :=  fun low => done (fitBdry_open_wide_prefix_close top w o hno big hit hw h3 hM HD ng mid
    hU hV uv size dom trig bad low)
  let donor : FitBdryViolatingSlice w (M+1) :=
    ⟨U,V,mem_Icc.mpr ⟨by omega,HD⟩,ng,bad,(by decide : 2 ≤ 3).trans hU,
      (by decide : 1 ≤ 2).trans hV,uv,dom,fun one => False.elim (by omega)⟩
  refine Or.inr ⟨⟨M,hM,anchor,donor,hU,hV,trig,mid,tail,prefixFails,?_,
    fitBdry_violating_three_mass top w o donor⟩⟩
  intro hv
  change V=2 at hv
  have eqU : U=M := by omega
  exact (fitBdry_open_prefix_or_blue_two (M := M) top w o big dom3 hit (eqU ▸ hx)).resolve_left prefixFails
end Erdos561
end Mod226
section Mod227
open Finset
open scoped Classical
namespace Erdos561
private theorem pure_cutoff {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2 ≤ h) (hn : ¬IsZOCovered c h)
    (dom : layerW c.F h ≤ c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length))) :
    2*h ≤ c.D+w.b_star := by
  have short : w.a'.length ≤ w.w_star := by have := w.hK_card; have := o.hfitA; omega
  apply fitBdry_open_pure_cutoff w short hh hn
  have wide : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun le =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  omega
theorem fitBdry_open_opposite_nonZO_cutoff {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬IsZOCovered c h) : 2*h ≤ c.D := by
  rcases fitBdry_match_opposite_cover top w v o p single hh hn with blue | red
  · simpa only [fitBdry_single_boundary_zero top w single,Nat.add_zero] using
      pure_cutoff w o (mem_Icc.mp hh).1 hn blue
  · rw [← swap_layerW_F] at red
    have nz : ¬IsZOCovered c.swap h := fun hz => hn ((isZOCovered_swap_iff c h).mp hz)
    change 2*h ≤ c.swap.D
    simpa only [fitBdry_single_boundary_zero top.swap v single,Nat.add_zero] using
      pure_cutoff v p (mem_Icc.mp hh).1 nz red
end Erdos561
end Mod227
section Mod228
open Finset
open scoped Classical
namespace Erdos561
theorem fitBdry_matching_peel_with_debits (c : CaseIICtx) (gain cost : ℕ → ℕ)
    (point : ∀ h ∈ Icc 2 c.D, ∃ a b, a+b=h-1 ∧ layerW c.F h+gain h ≤ c.Δ+tauAB c.H a b+cost h)
    (pay : layerW c.F 1+(∑ h ∈ Icc 2 c.D, cost h) ≤
      c.Δ+matchingNum c.H+c.Bonus+∑ h ∈ Icc 2 c.D, gain h) : c.Goal := by
  let I := Icc 2 c.D
  let a := fun h => if hh : h∈I then (point h hh).choose else 0
  let b := fun h => if hh : h∈I then (point h hh).choose_spec.choose else 0
  have specs (h : ℕ) (hh : h ∈ I) :
      a h+b h=h-1 ∧ layerW c.F h+gain h ≤ c.Δ+tauAB c.H (a h) (b h)+cost h := by
    simpa only [a,b,dif_pos hh] using (point h hh).choose_spec.choose_spec
  have edge := simultaneous_nu_tauAB_peel c.H c.D a b (fun h hh => (specs h hh).1)
  have highSum := sum_le_sum (s := I) (fun h hh => (specs h hh).2)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at highSum
  have one : Icc 1 c.D = insert 1 I := by
    ext h; simp only [I,mem_insert,mem_Icc]; have := c.hD5; omega
  have d1 : I.card*c.Δ+c.Δ=c.D*c.Δ := by
    rw [← Nat.succ_mul, show I.card.succ=c.D by dsimp only [I]; rw [Nat.card_Icc]; have := c.hD5; omega]
  have hbon : c.Bonus + c.need = c.E_const := Nat.sub_add_cancel ((Nat.le_add_right _ _).trans c.hneed)
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  unfold CaseIICtx.Goal
  rw [one,sum_insert (by simp [I])]
  change matchingNum c.H + (∑ h∈I,tauAB c.H (a h) (b h)) ≤ c.H.edgeSet.ncard at edge
  linarith only [highSum,d1,he,hbon,edge,pay]
noncomputable def fitBdrySplitSlack (c : CaseIICtx) (h : ℕ) : ℕ :=
  (Icc 0 (h-1)).sup fun a => c.Δ+tauAB c.H a (h-1-a)-layerW c.F h
theorem fitBdry_split_slack_swap (c : CaseIICtx) (h : ℕ) :
    fitBdrySplitSlack c.swap h=fitBdrySplitSlack c h := by
  unfold fitBdrySplitSlack
  rw [swap_layerW_F]
  rfl
theorem fitBdry_split_slack {c : CaseIICtx} {h a b : ℕ} (pair : a+b=h-1) :
    c.Δ+tauAB c.H a b-layerW c.F h ≤ fitBdrySplitSlack c h := by
  have mem : a∈Icc 0 (h-1) := mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
  simpa only [fitBdrySplitSlack,show h-1-a=b by omega] using
    (le_sup (f:=fun a => c.Δ+tauAB c.H a (h-1-a)-layerW c.F h) mem)
theorem fitBdry_positive_split_slack {c : CaseIICtx} {h : ℕ} (positive : fitBdrySplitSlack c h ≠ 0) :
    ∃ a b, a+b=h-1 ∧ layerW c.F h+fitBdrySplitSlack c h ≤ c.Δ+tauAB c.H a b := by
  obtain ⟨a,ha,eq⟩ := exists_mem_eq_sup (Icc 0 (h-1)) (nonempty_Icc.mpr (Nat.zero_le _))
    (fun a => c.Δ+tauAB c.H a (h-1-a)-layerW c.F h)
  change fitBdrySplitSlack c h = _ at eq
  have hi := (mem_Icc.mp ha).2
  exact ⟨a,h-1-a,by omega,by omega⟩
end Erdos561
end Mod228
section Mod229
open Finset
open scoped Classical
namespace Erdos561
noncomputable def fitBdryEndpointDebit (c : CaseIICtx) (h : ℕ) : ℕ :=
  layerW c.F h - (c.Δ + tauAB c.H 0 (h-1))
def fitBdryEndpointPays {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) (h : ℕ) : Prop :=
  layerW c.F h ≤ c.Δ + (countGe w.b' h - (w.w_star+1-w.a'.length))
theorem fitBdry_endpoint_spec {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2 ≤ h) (hn : ¬IsZOCovered c h) (dom : fitBdryEndpointPays w h) :
    layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) ∧
      2 * fitBdryEndpointDebit c h ≤ countGe w.b' h := by
  let C := w.w_star+1-w.a'.length
  let y := countGe w.b' h
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have hc : C + w.a'.length = w.w_star+1 := Nat.sub_add_cancel (hs.trans (Nat.le_succ _))
  have fail : c.Δ+tauAB c.H 0 (h-1) < layerW c.F h := lt_of_not_ge
    (fun le => hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le⟩)
  change layerW c.F h ≤ c.Δ+(y-C) at dom
  have cy : C≤y := by
    by_contra! less
    rw [Nat.sub_eq_zero_of_le less.le,Nat.add_zero] at dom
    linarith only [dom,fail,Nat.zero_le (tauAB c.H 0 (h-1))]
  have sum : 1 ≤ w.a'.length+y := (isValidSeq_length_pos w.ha').trans (Nat.le_add_right ..)
  have countBound := fitBdry_U_bound w o.hfitA hh
  change y ≤ 2*C-excessSum w.a'+tauAB c.H 0 (h-1) at countBound
  refine ⟨?_,?_⟩
  · change _ ≤ c.Δ+(w.a'.length+y-1)
    linarith only [hc,Nat.sub_add_cancel sum,dom,Nat.sub_add_cancel cy]
  · unfold fitBdryEndpointDebit
    change _ ≤ y
    linarith only [countBound,dom,Nat.sub_add_cancel cy,Nat.sub_add_cancel fail.le,
      Nat.sub_le (2*C) (excessSum w.a'),Nat.zero_le (tauAB c.H 0 (h-1))]
private theorem endpoint_sum {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (P : Finset ℕ)
    (spec : ∀ h ∈ P, 2 ≤ h ∧ ¬IsZOCovered c h ∧ fitBdryEndpointPays w h) :
    2*(∑ h ∈ P, fitBdryEndpointDebit c h)+(w.w_star+1-w.a'.length)+1 ≤ max w.w_star (2*w.b_star-2) := by
  by_cases ne : P.Nonempty
  · let r := P.min' ne
    have hr := P.min'_mem ne
    obtain ⟨r2,notZO,pays⟩ := spec r hr
    have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
    have pure := (fitBdry_endpoint_spec w o r2 notZO pays).1
    have pack := fitBdry_open_budget_reserve w hs r2 notZO pure
    have twice := (Nat.mul_le_mul_right (countGe w.b' r) r2).trans (fitBdry_open_filtered_mul ..)
    have packed : (w.b'.filter (fun x => decide (r ≤ x))).sum ≤ max w.w_star (2*w.b_star-2) := by
      by_cases le : w.b_star ≤ w.w_star+1-countGe w.b' r
      · rw [Nat.sub_eq_zero_of_le le,Nat.add_zero] at pack
        exact pack.trans (le_max_left ..)
      have y := fitBdry_countGe_le_wstar_of_not_ZO w r2 notZO pays
      have pos := Nat.sub_add_cancel (Nat.le_succ_of_le y)
      omega
    have degrees := fitBdry_open_tail_degrees ((by decide : 1≤2).trans r2) P (fun h hh => P.min'_le h hh) w.b'
    have compare := (fitBdry_open_multi_anchor_bound w hs notZO pure).1
    have gt : c.Δ < layerW c.F r := lt_of_not_ge (fun le =>
      notZO ⟨0,r-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
    have firstCount : (w.w_star+1-w.a'.length)+1 ≤ countGe w.b' r := by linarith only [gt,compare]
    have reserve := Nat.mul_le_mul (by omega : 1≤r-1) firstCount
    have total := sum_le_sum (s := P) (fun h hh =>
      (fitBdry_endpoint_spec w o (spec h hh).1 (spec h hh).2.1 (spec h hh).2.2).2)
    rw [← Finset.mul_sum] at total
    rw [Nat.one_mul] at reserve
    linarith only [degrees,packed,total,reserve]
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,Nat.mul_zero,Nat.zero_add]
    have len : 2≤w.a'.length := by
      have hw := w.hxu_lo
      change c.X.card + 2 ≤ countGe w.a' w.u at hw
      exact (le_trans (Nat.le_add_left ..) hw).trans (List.length_filter_le ..)
    have size := (c.hK_bounds w.hK).2.2.1
    change 3≤w.w_star at size
    omega
theorem fitBdry_orientation_debit_bound {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (P : Finset ℕ)
    (spec : ∀ h ∈ P, 2 ≤ h ∧ ¬IsZOCovered c h ∧
      layerW c.F h ≤ c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length))) :
    2*(∑ h ∈ P, (layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))))+
      (w.w_star+1-w.a'.length)+1 ≤ max w.w_star (2*w.b_star-2) := endpoint_sum w o P spec
private theorem combined_endpoint_sum {c : CaseIICtx} {j k : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (Z : Finset ℕ) (spec : ∀ h ∈ Z, 2 ≤ h ∧ ¬IsZOCovered c h ∧ (fitBdryEndpointPays w h ∨ fitBdryEndpointPays v h)) :
    2*(∑ h ∈ Z, fitBdryEndpointDebit c h)+(w.w_star+1-w.a'.length)+(v.w_star+1-v.a'.length)+2 ≤
      max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2) := by
  classical
  let P := Z.filter (fun h => fitBdryEndpointPays w h)
  have left := endpoint_sum w o P (fun h hh => by
    obtain ⟨hz,pay⟩ := mem_filter.mp hh
    exact ⟨(spec h hz).1,(spec h hz).2.1,pay⟩)
  have right := endpoint_sum v p (Z \ P) (fun h hh => by
    obtain ⟨hz,out⟩ := mem_sdiff.mp hh
    obtain ⟨lo,nonzo,pay⟩ := spec h hz
    exact ⟨lo,fun z => nonzo ((isZOCovered_swap_iff c h).mp z),
      pay.resolve_left (fun yes => out (mem_filter.mpr ⟨hz,yes⟩))⟩)
  have debit : fitBdryEndpointDebit c.swap = fitBdryEndpointDebit c := by
    funext h
    simp only [fitBdryEndpointDebit,swap_layerW_F]
    rfl
  rw [debit] at right
  have parts := sum_sdiff (s₁ := P) (s₂ := Z) (f := fitBdryEndpointDebit c) (filter_subset ..)
  linarith only [left,right,parts]
private theorem filtered_debit_sum (c : CaseIICtx) (I Z : Finset ℕ) (sub : Z ⊆ I) :
    (∑ h ∈ I, if h ∈ Z then fitBdryEndpointDebit c h else 0) = ∑ h ∈ Z, fitBdryEndpointDebit c h := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
theorem fitBdry_first_matching_excess {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) :
    layerW c.F 1+excessSum w.a' ≤ c.Δ+matchingNum c.H+(w.w_star+1-w.a'.length) := by
  let C := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have width := fitBdry_k0_W1_le w top.hk0
  have len := isValidSeq_length_pos w.hb'
  have countBound := fitBdry_U_bound_one w o.hfitA
  change w.b'.length ≤ (2*C-excessSum w.a')+_ at countBound
  have pos : 1 ≤ c.Δ+w.a'.length+w.b'.length := len.trans (Nat.le_add_left ..)
  change _ ≤ c.Δ+matchingNum c.H+C
  have id : C+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (hs.trans (Nat.le_succ _))
  have small := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  change excessSum w.a' < C at small
  omega
private theorem first_matching {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) :
    layerW c.F 1 ≤ c.Δ+matchingNum c.H+(w.w_star+1-w.a'.length) := by
  have kept := fitBdry_first_matching_excess top w o
  omega
private theorem endpoint_of_witness {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : TrappedWitness c h)
    (one : z.u=1) (nonzo : ¬IsZOCovered c h) : fitBdryEndpointPays w h := by
  have d := fitBdry_open_multi_compare_witness w z top.hk0
  rw [one,show z.v=h by linarith only [one,z.huv],countGe_one_eq_length w.ha'] at d
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have raw := (fitBdry_open_multi_anchor_bound w hs nonzo d).1
  unfold fitBdryEndpointPays
  omega
private theorem either_endpoint {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (hh : h∈Icc 2 c.D) (no : ¬HasTauBound c h) : fitBdryEndpointPays w h ∨ fitBdryEndpointPays v h := by
  have hz : ¬IsZOCovered c h := fun eq => no eq.toHasTauBound
  have ht : h∈c.T := by_contra fun out => no (untrapped_hasTauBound c hh out)
  let z := c.witness_of_mem_T ht
  by_cases one : z.u=1
  · exact .inl (endpoint_of_witness top w o z one hz)
  have y : z.v=1 := by
    by_contra bad
    have u2 := lt_of_le_of_ne z.hu1 (Ne.symm one)
    have v2 := lt_of_le_of_ne z.hv1 (Ne.symm bad)
    exact no ⟨z.u-1,z.v-1,by have := z.huv; omega,noTrig_layerW_le_add_tauAB c ht z u2 v2⟩
  obtain ⟨s,hs,_,hn⟩ := trappedWitness_swap_blue z y hz
  exact .inr (endpoint_of_witness top.swap v p s hs hn)
theorem fitBdry_uncovered_endpoint {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (hh : h∈Icc 2 c.D) (no : ¬HasTauBound c h) :
    layerW c.F h≤c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) ∨
    layerW c.swap.F h≤c.swap.Δ+(countGe v.b' h-(v.w_star+1-v.a'.length)) :=
  either_endpoint top w v o p hh no
theorem fitBdry_double_split_budget {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (budget : max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2) ≤
      2*(c.Bonus+(∑ h ∈ Icc 2 c.D, fitBdrySplitSlack c h)+1)) : c.Goal := by
  classical
  let I := Icc 2 c.D
  let Z := I.filter (fun h => ¬HasTauBound c h)
  have charged := combined_endpoint_sum w v o p Z (fun h hh => by
    obtain ⟨hi,hn⟩ := mem_filter.mp hh
    exact ⟨(mem_Icc.mp hi).1,fun zo => hn zo.toHasTauBound,either_endpoint top w v o p hi hn⟩)
  let cost := fun h => if h ∈ Z then fitBdryEndpointDebit c h else 0
  let gain := fitBdrySplitSlack c
  have point (h : ℕ) (hh : h ∈ I) :
      ∃ a b, a+b=h-1 ∧ layerW c.F h+gain h ≤ c.Δ+tauAB c.H a b+cost h := by
    by_cases empty : gain h=0
    swap
    · obtain ⟨a,b,eq,paid⟩ := fitBdry_positive_split_slack empty
      exact ⟨a,b,eq,paid.trans (Nat.le_add_right ..)⟩
    rw [empty,Nat.add_zero]
    by_cases hn : HasTauBound c h
    · obtain ⟨a,b,sum,le⟩ := hn
      exact ⟨a,b,sum,le.trans (Nat.le_add_right ..)⟩
    · have hz : h∈Z := mem_filter.mpr ⟨hh,hn⟩
      exact ⟨0,h-1,Nat.zero_add _,by simp only [cost,if_pos hz,fitBdryEndpointDebit]; omega⟩
  have total := filtered_debit_sum c I Z (filter_subset ..)
  change (∑ h ∈ I, cost h) = _ at total
  have firstW := first_matching top w o
  have firstV := first_matching top.swap v p
  rw [swap_layerW_F] at firstV
  change layerW c.F 1 ≤ c.Δ+matchingNum c.H+(v.w_star+1-v.a'.length) at firstV
  have pay : layerW c.F 1 + (∑ h∈I, cost h) ≤ c.Δ+matchingNum c.H+c.Bonus+∑ h∈I,gain h := by
    change max w.w_star (2*w.b_star-2)+max v.w_star (2*v.b_star-2) ≤ 2*(c.Bonus+(∑ h∈I,gain h)+1) at budget
    linarith only [charged,total,firstW,firstV,budget]
  exact fitBdry_matching_peel_with_debits c gain cost point pay
theorem fitBdry_double_matching_hitting_budget {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (budget : max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2) ≤
      2*(c.Bonus+(∑ h ∈ Icc 2 c.D, (c.Δ+tauAB c.H 0 (h-1)-layerW c.F h))+1)) : c.Goal := by
  apply fitBdry_double_split_budget top w v o p
  have le := sum_le_sum (s:=Icc 2 c.D)
    (fun h _ => fitBdry_split_slack (c:=c) (h:=h) (Nat.zero_add (h-1)))
  linarith only [budget,le]
theorem fitBdry_double_matching_budget {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (budget : max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2) ≤
      2*(c.Bonus+(∑ h ∈ Icc 2 c.D, (c.Δ-layerW c.F h))+1)) : c.Goal := by
  apply fitBdry_double_matching_hitting_budget top w v o p
  have term h : c.Δ-layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)-layerW c.F h :=
    Nat.sub_le_sub_right (Nat.le_add_right ..) _
  have total := sum_le_sum (s := Icc 2 c.D) (fun h _ => term h)
  linarith only [total,budget]
private theorem endpoint_sum_three {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (j3 : 3≤j) (P : Finset ℕ)
    (spec : ∀ h ∈ P, 3 ≤ h ∧ ¬IsZOCovered c h ∧ fitBdryEndpointPays w h) :
    2*(∑ h ∈ P, fitBdryEndpointDebit c h)+2*(w.w_star+1-w.a'.length)+2 ≤ w.w_star := by
  let Q := insert j P
  have allQ (h) (hh : h ∈ Q) : 3 ≤ h ∧ ¬IsZOCovered c h ∧ fitBdryEndpointPays w h := by
    rcases mem_insert.mp hh with rfl|hp
    · exact ⟨j3,o.hnotZO,endpoint_of_witness top w o w o.hu1 o.hnotZO⟩
    · exact spec h hp
  have nonempty : Q.Nonempty := ⟨j,mem_insert_self ..⟩
  let r := Q.min' nonempty
  obtain ⟨r3,nz,ep⟩ := allQ r (Q.min'_mem nonempty)
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have pure := (fitBdry_endpoint_spec w o ((by decide : 2≤3).trans r3) nz ep).1
  have packed := fitBdry_open_budget_pack_three top w hs r3 nz pure
  have degrees := fitBdry_open_tail_degrees ((by decide : 1≤3).trans r3) Q (fun h hh => Q.min'_le h hh) w.b'
  have compare := (fitBdry_open_multi_anchor_bound w hs nz pure).1
  have gt : c.Δ < layerW c.F r := lt_of_not_ge (fun le =>
    nz ⟨0,r-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  have firstCount : (w.w_star+1-w.a'.length)+1 ≤ countGe w.b' r := by linarith only [gt,compare]
  have reserve := Nat.mul_le_mul (by omega : 2≤r-1) firstCount
  have total := sum_le_sum (s := Q) (fun h hh =>
    (fitBdry_endpoint_spec w o ((by decide : 2≤3).trans (allQ h hh).1) (allQ h hh).2.1 (allQ h hh).2.2).2)
  rw [← Finset.mul_sum] at total
  have sub : P ⊆ Q := subset_insert ..
  have smaller := sum_le_sum_of_subset_of_nonneg (f := fitBdryEndpointDebit c) sub (fun _ _ _ => Nat.zero_le _)
  linarith only [degrees,packed,total,reserve,smaller]
theorem fitBdry_blue_split_budget_or {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ z : TrappedWitness c h, z.v ≠ 1)
    (trigger : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (budget : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1) ∨ (c.D+w.b_star≤7 ∧ min (countGe w.b' j) (2*(w.w_star+1-w.a'.length)-excessSum w.a')≤c.Bonus+
      (c.Δ+tauAB c.H 0 1-layerW c.F 2)+(∑ h∈Icc 3 c.D,fitBdrySplitSlack c h))) : c.Goal := by
  classical
  let I := Icc 2 c.D
  let J := Icc 3 c.D
  let Z := I.filter (fun h => ¬HasTauBound c h)
  let cost := fun h => if h ∈ Z then fitBdryEndpointDebit c h else 0
  let credit := c.Δ+tauAB c.H 0 1-layerW c.F 2
  let gain := fun h => if h=2 then credit else fitBdrySplitSlack c h
  have zo2 := fitBdry_y2_gt_q2_ZO2 top w hno trigger
  have bound2 := fitBdry_open_multi_two_bound zo2
  have j3 : 3 ≤ j := by
    have j2 := w.hh_bounds.1
    exact lt_of_le_of_ne j2 (fun eq => o.hnotZO (eq ▸ zo2))
  have endpoint (h) (hh : h∈Z) : 3≤h ∧ ¬IsZOCovered c h ∧ fitBdryEndpointPays w h := by
    obtain ⟨hi,no⟩ := mem_filter.mp hh
    have h2 := (mem_Icc.mp hi).1
    have nz := fun zo : IsZOCovered c h => no zo.toHasTauBound
    have pure := Classical.byContradiction (fun bad => no (fitBdry_open_multi_mixed_tau w top.hk0 hno hi nz bad))
    have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
    have raw := (fitBdry_open_multi_anchor_bound w hs nz pure).1
    refine ⟨lt_of_le_of_ne h2 (fun eq => nz (eq ▸ zo2)),nz,?_⟩
    unfold fitBdryEndpointPays
    omega
  apply fitBdry_matching_peel_with_debits c gain cost
  · intro h hh
    by_cases eq : h=2
    · subst h
      refine ⟨0,1,rfl,?_⟩
      simp only [gain,if_pos rfl,credit,Nat.add_sub_of_le bound2]
      exact Nat.le_add_right ..
    have g : gain h=fitBdrySplitSlack c h := if_neg eq
    rw [g]
    by_cases empty : fitBdrySplitSlack c h=0
    swap
    · obtain ⟨a,b,ab,paid⟩ := fitBdry_positive_split_slack empty
      exact ⟨a,b,ab,paid.trans (Nat.le_add_right ..)⟩
    rw [empty,Nat.add_zero]
    by_cases hn : HasTauBound c h
    · obtain ⟨a,b,sum,up⟩ := hn
      exact ⟨a,b,sum,up.trans (Nat.le_add_right ..)⟩
    · have hz : h∈Z := mem_filter.mpr ⟨hh,hn⟩
      exact ⟨0,h-1,Nat.zero_add _,by simp only [cost,if_pos hz,fitBdryEndpointDebit]; omega⟩
  · have total := filtered_debit_sum c I Z (filter_subset ..)
    change (∑ h ∈ I, cost h) = _ at total
    have eq : I = insert 2 J := by
      ext h; simp only [I,J,mem_insert,mem_Icc]; have := c.hD5; omega
    have g : (∑ h ∈ I,gain h) = credit+∑ h ∈ J,fitBdrySplitSlack c h := by
      rw [eq,sum_insert (by simp [J])]
      simp only [gain,if_pos rfl,Nat.add_left_cancel_iff]
      apply sum_congr rfl
      intro h hh
      exact if_neg (by have := (mem_Icc.mp hh).1; omega)
    have first := first_matching top w o
    change layerW c.F 1+(∑ h ∈ I,cost h) ≤ c.Δ+matchingNum c.H+c.Bonus+∑ h ∈ I,gain h
    rcases budget with budget | ⟨low,budget⟩
    · have charged := endpoint_sum_three top w o j3 Z endpoint
      change w.w_star ≤ 2*(c.Bonus+credit+(∑ h ∈ J,fitBdrySplitSlack c h)+1) at budget
      linarith only [total,g,first,budget,charged]
    · have cap := fitBdry_open_anchor_cutoff w top o
      have anchor := endpoint_of_witness top w o w o.hu1 o.hnotZO
      have fit := o.hfitA
      have hs : w.a'.length≤w.w_star := by linarith only [fit,w.hK_card,Nat.zero_le (excessSum w.a')]
      have sub : Z⊆{j} := by
        intro h hh
        obtain ⟨hh3,hn,hp⟩ := endpoint h hh
        have h2 : 2≤h := by omega
        have pure := (fitBdry_endpoint_spec w o h2 hn hp).1
        have hc := fitBdry_open_pure_cutoff w hs h2 hn pure
        exact mem_singleton.mpr (by omega)
      have le := sum_le_sum_of_subset_of_nonneg (f:=fitBdryEndpointDebit c) sub (fun _ _ _ => Nat.zero_le _)
      rw [sum_singleton] at le
      have pure := (fitBdry_endpoint_spec w o (by omega) o.hnotZO anchor).1
      have above : c.Δ < layerW c.F j := by
        by_contra! sm
        exact o.hnotZO ⟨0,j-1,Nat.zero_add _,.inl rfl,sm.trans (Nat.le_add_right ..)⟩
      have pos := isValidSeq_length_pos w.ha'
      change (∑ h∈Z,fitBdryEndpointDebit c h) ≤ layerW c.F j-(c.Δ+tauAB c.H 0 (j-1)) at le
      have y := fitBdry_U_bound w o.hfitA (show 2≤j by omega)
      change countGe w.b' j≤2*(w.w_star+1-w.a'.length)-excessSum w.a'+tauAB c.H 0 (j-1) at y
      have ex := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
      change min (countGe w.b' j) (2*(w.w_star+1-w.a'.length)-excessSum w.a') ≤ c.Bonus+credit+(∑ h∈J,fitBdrySplitSlack c h) at budget
      omega
theorem fitBdry_blue_split_budget {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ z : TrappedWitness c h, z.v ≠ 1)
    (trigger : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (budget : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1)) : c.Goal :=
  fitBdry_blue_split_budget_or top w o hno trigger (.inl budget)
end Erdos561
end Mod229
section Mod230
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem fitBdry_eleven_pure {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) {A B : Finset (Fin c.N)}
    (a : A∈c.Ks.toFinset.erase w.K_star) (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (degree : c.D=11) (endpoint : layerW c.F 10≤tauAB c.G 9 0) :
    let gain := fun k : ℕ => k-(5*(2*k+1)/12+1)
    gain w.w_star+gain (A.card/2)+gain (B.card/2)≤fitBdrySplitSlack c 10 := by
  classical
  intro gain
  let S := c.Ks.toFinset
  have cover K (hk : K∈S) : ∃ Q⊆K, 12*Q.card≤5*K.card+12 ∧
      ∀ z∈K,z∉Q→2≤degIn c.G Q z := by
    have mem := List.mem_toFinset.mp hk
    have bound := (c.hK_bounds mem).2.2.2
    have defect := top.hbdry3 _ mem
    rw [degree] at bound defect
    exact fitBdry_two_neighbor_set_eleven c.G K (by omega) (by omega)
  let part := fun K => if mem : K∈S then (cover K mem).choose else ∅
  let Q := S.biUnion part
  have hit K (mem : K∈c.Ks) z (hz : z∈K) (out : z∉Q) : 2≤degIn c.G Q z := by
    have hk : K∈S := List.mem_toFinset.mpr mem
    have sub : (cover K hk).choose⊆Q := by
      intro y hy
      exact mem_biUnion.mpr ⟨K,hk,by simpa only [part,dif_pos hk] using hy⟩
    exact ((cover K hk).choose_spec.2.2 z hz (fun hy=>out (sub hy))).trans
      (card_le_card (filter_subset_filter _ sub))
  have tau := fitBdry_component_pure_tau (c:=c) (h:=9) Q hit (by omega)
  let saved := fun K : Finset (Fin c.N) => gain (K.card/2)
  have cost K (mem : K∈S) : saved K+(part K).card≤K.card/2 := by
    have hk := List.mem_toFinset.mp mem
    have bound := (c.hK_bounds hk).2.2.2
    have odd := c.hodd K hk
    have est := (cover K mem).choose_spec.2.1
    simp only [part,dif_pos mem,saved,gain]
    omega
  have total := sum_le_sum cost
  rw [sum_add_distrib] at total
  have wt : (∑ K∈S,K.card/2)+c.X.card=c.Δ := by rw [List.sum_toFinset _ c.hnd];rfl
  have small : Q.card≤∑K∈S,(part K).card := card_biUnion_le
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have am := mem_erase.mp a
  have bm := mem_erase.mp b
  have bm' := mem_erase.mp bm.2
  have sub : {B,A,w.K_star}⊆S := insert_subset bm'.2 (insert_subset am.2 (singleton_subset_iff.mpr star))
  have gain3 := sum_le_sum_of_subset_of_nonneg (f:=saved) sub (fun _ _ _ => Nat.zero_le _)
  simp only [sum_insert (show B∉{A,w.K_star} by simp [bm.1,bm'.1]),
    sum_insert (show A∉{w.K_star} by simp [am.1]),sum_singleton] at gain3
  change gain (B.card/2)+(gain (A.card/2)+gain w.w_star)≤_ at gain3
  have slack := fitBdry_split_slack (c:=c) (h:=10) (a:=9) (b:=0) rfl
  omega
end Erdos561
end Mod230
