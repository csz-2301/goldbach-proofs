import Mathlib

/-!
Ported from MrMineev/erdos725 (Apache-2.0 License, commit HEAD).
Adapted for the pinned toolchain and bundle structure.
-/

/-!
# Erdős Problem 725: the count of Latin rectangles

The definitions `Erdos725.IsLatinRectangle` and `Erdos725.L` below are copied verbatim from
`FormalConjectures/ErdosProblems/725.lean` of `google-deepmind/formal-conjectures`
(commit `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`), under the licence above. Only these two
definitions are copied; that library is not a dependency of this project, because it is
pinned to an older toolchain.
-/

namespace Erdos725

/-- `M` is a $k\times n$ Latin rectangle: `M i j` is the entry in row `i` and column `j`, the
entries are in `Fin n` (standing for $\{1,\dots,n\}$), every row is a permutation of the
entries, and no entry is repeated in a column. -/
abbrev IsLatinRectangle {k n : ℕ} (M : Fin k → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (M i)) ∧ ∀ j, Function.Injective fun i ↦ M i j

/-- $L(k,n)$ is the number of $k\times n$ Latin rectangles. Rows, columns and entries are
labelled and the rows are ordered. It is $0$ for $k>n\geq 1$ and $1$ for $k=0$. -/
noncomputable def L (k n : ℕ) : ℕ :=
  Nat.card {M : Fin k → Fin n → Fin n // IsLatinRectangle M}

end Erdos725
