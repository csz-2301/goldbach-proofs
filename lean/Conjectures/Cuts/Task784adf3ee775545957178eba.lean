import Conjectures.Cuts.Task784adf3ee775545957178eba.M39Stage2B07C02
import Conjectures.Cuts.Task784adf3ee775545957178eba.M42Stage3P03

theorem Conjectures.Cuts.Task784adf3ee775545957178eba :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (13 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  have hpsi := T784.LogSplit.MonotonicityBridge.psi_lower_of_grid
    T784G4.Spec.g T784G4.Const.nGrid (by decide)
    T784G4.Stage3.grid_endpoints.1 T784G4.Stage3.grid_endpoints.2
    T784G4.Stage3.all_grid_lower_ineqs
  exact T784.TailTransfer.lower_1e12_1e13_of_psi hpsi
