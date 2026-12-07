import Mathlib
import Conjectures.Erdos.P1144.Erdos1144PublicAdapter
import Conjectures.Erdos.P1144.Part47
import Conjectures.Erdos.P1144.Part54

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.
-- Includes the Erdős #520 development by Sigurd Høystad.
-- https://github.com/saasom/Erdos520
-- Includes PrimeNumberTheoremAnd release v4.36.0.
-- https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/releases/tag/v4.36.0
-- Sieve and Brun–Titchmarsh contributions by Arend Mellendijk.
-- Copyright notices from the source modules are retained.
-- Apache-2.0 license text is supplied in the repository LICENSE.
-- Third-party notices are recorded at https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6/THIRD_PARTY_NOTICES.md

theorem Conjectures.Erdos.P1144 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let f (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (if p ∈ S then (-1 : ℝ) else 1) ^ (m.factorization p);
let partialSum (S : Finset ℕ) (n : ℕ) := ∑ m ∈ Finset.Icc 1 n, f S m;
∀ B M : ℕ, Tendsto (fun X : ℕ =>
  let Ω := (Finset.range (X+1)).powerset;
  ((Ω.filter (fun S => ∃ n ∈ Finset.Icc (max 1 M) X,
    (B : ℝ) * Real.sqrt n < partialSum S n)).card : ℝ) / Ω.card) atTop (𝓝 1)
)) := by
  apply Erdos1144Desk.from_public_theorem
  obtain ⟨p, hp, hcross⟩ := Erdos.Problem1144.candidate_scheduledGaussianRobustCrossing_certificate
  exact Erdos.Problem1144.erdos1144_of_candidateScheduledGaussianRobustCrossing
    (α := 7 / 6) (β := 5 / 4) (κ := 18) (ρ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hcross
