module

public import Erdos563.Definitions

/-!
# Bridge to the upstream definitions of Erdős #563

`google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/563.lean`, defines
`Erdos563.HasBalancedSubsets` and `Erdos563.F`.  The file is pinned at its last commit,
`6fbb54f24ccc2e64dcfaffc28c58950e377110d2`, and was byte-identical on `main` on 22 December 2026.  The two
definitions below are that text, word for word, in their own namespace and with their own
`open scoped Classical in`.
`scripts/check_statements.py` compares them with the verbatim copy of the file kept under `upstream/`
whose SHA-256 is recorded in `NOTICE`.

The two theorems at the end state, and the kernel confirms by `rfl`, that the copies of
`Erdos563/Definitions.lean` (`Erdos563Struct.HasBalancedSubsets`, `Erdos563Struct.F`) are these
definitions.  So every theorem of this project about `Erdos563Struct.F` is a theorem about the upstream
`Erdos563.F`.

This repository imports Mathlib only and does not depend on the FormalConjectures package: the comparison
with the upstream file is the byte comparison of `scripts/check_statements.py`, not a Lean proof against
that package.  The upstream statement `Erdos563.erdos_563` is not restated here and not proved.
-/

@[expose] public section

open scoped Classical

namespace Erdos563

open scoped Classical in
/--
A 2-coloring of $K_n$ (represented by graph $G$ on $\mathrm{Fin}\; n$) is balanced on subsets
of size at least $m$ with parameter $\alpha$ if every $X \subseteq [n]$ with $|X| \geq m$
contains more than $\alpha \binom{|X|}{2}$ edges of each color.
-/
def HasBalancedSubsets (n : ℕ) (m : ℕ) (α : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (X : Finset (Fin n)), m ≤ X.card →
    α * (X.card.choose 2 : ℝ) < ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) ∧
    ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) < (1 - α) * (X.card.choose 2 : ℝ)

open scoped Classical in
/--
$F(n,\alpha)$ is the smallest $m$ such that there exists a 2-coloring of the edges of $K_n$
so that every $X\subseteq [n]$ with $|X|\geq m$ contains more than $\alpha\binom{|X|}{2}$
edges of each color.
-/
noncomputable def F (n : ℕ) (α : ℝ) : ℕ :=
  sInf {m | ∃ (G : SimpleGraph (Fin n)), HasBalancedSubsets n m α G}

end Erdos563

namespace Erdos563Struct

/-- `Erdos563Struct.HasBalancedSubsets` is `Erdos563.HasBalancedSubsets`. -/
theorem upstream_hasBalancedSubsets :
    @Erdos563Struct.HasBalancedSubsets = @Erdos563.HasBalancedSubsets := rfl

/-- `Erdos563Struct.F` is `Erdos563.F`. -/
theorem upstream_F : Erdos563Struct.F = Erdos563.F := rfl

end Erdos563Struct

end
