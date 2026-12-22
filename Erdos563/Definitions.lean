module

public import Mathlib

/-!
# Erdős Problem #563: the upstream definitions, copied verbatim

`google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/563.lean` (commit `2b2948b7`,
byte-identical at `ca8965d` and `6fbb54f2`), defines `Erdos563.HasBalancedSubsets` and `Erdos563.F`.
The two definitions below are copies word for word, in the namespace `Erdos563Struct`.
`Upstream.lean` proves with `rfl` that they are the upstream
definitions, so every theorem of this folder about `Erdos563Struct.F` is a theorem about the
upstream `Erdos563.F`.

This file adds auxiliary definitions.  `edgeCount G X` is the number of edges of `G` inside the
finite vertex set `X`, defined as a cardinal of a set, without any decidability instance, so that
it is the same term for abstract graphs and for the concrete graphs of `Table.lean`.
`edgeCount_eq_card` computes it as the cardinality of a filtered edge finset when the adjacency
is decidable (this is what `decide` evaluates on a concrete graph), and `edgeCount_eq` identifies
it with the number the upstream definition uses.
-/

@[expose] public section

open scoped Classical

namespace Erdos563Struct

variable {n : ℕ}

/-- Verbatim copy of `Erdos563.HasBalancedSubsets` (formal-conjectures `2b2948b7`):
a 2-colouring of `K_n` (represented by the graph `G` on `Fin n`) is balanced on subsets of
size at least `m` with parameter `α` if every `X ⊆ [n]` with `|X| ≥ m` contains more than
`α * binom |X| 2` edges of each color. -/
def HasBalancedSubsets (n : ℕ) (m : ℕ) (α : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (X : Finset (Fin n)), m ≤ X.card →
    α * (X.card.choose 2 : ℝ) < ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) ∧
    ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) < (1 - α) * (X.card.choose 2 : ℝ)

/-- Verbatim copy of `Erdos563.F` (formal-conjectures `2b2948b7`): the smallest `m` such that
there exists a 2-coloring of the edges of $K_n$ so that every $X\subseteq [n]$ with $|X|\geq m$
contains more than $\alpha \binom{|X|}{2}$ edges of each color. -/
noncomputable def F (n : ℕ) (α : ℝ) : ℕ :=
  sInf {m | ∃ (G : SimpleGraph (Fin n)), HasBalancedSubsets n m α G}

/-- The number of edges of `G` with both ends in `X`: the cardinality of the set of these
edges.  No decidability instance is needed. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : ℕ :=
  {e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.toFinset ⊆ X}.ncard

/-- `edgeCount` is the cardinality of the filtered edge finset, for a decidable adjacency.  On a
concrete graph of `Table.lean` (decidable adjacency, `Classical` not opened) `decide` evaluates
the right-hand side. -/
theorem edgeCount_eq_card (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) [DecidableRel G.Adj] :
    edgeCount G X = (G.edgeFinset.filter fun e : Sym2 (Fin n) => e.toFinset ⊆ X).card := by
  classical
  rw [edgeCount]
  have h : {e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.toFinset ⊆ X}
      = ((G.edgeFinset.filter fun e : Sym2 (Fin n) => e.toFinset ⊆ X) : Set (Sym2 (Fin n))) := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [h, Set.ncard_coe_finset]

/-- `edgeCount` is the number of edges of the induced graph that the upstream definition uses. -/
theorem edgeCount_eq {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    edgeCount G X = (G.induce (X : Set (Fin n))).edgeFinset.card := by
  classical
  rw [edgeCount_eq_card]
  exact SimpleGraph.card_filter_edgeFinset_toFinset_subset X

/-- The condition of the upstream definition on one set `X`. -/
def BalancedCard (α : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Prop :=
  α * (X.card.choose 2 : ℝ) < (edgeCount G X : ℝ) ∧
    (edgeCount G X : ℝ) < (1 - α) * (X.card.choose 2 : ℝ)

theorem hasBalancedSubsets_iff {n : ℕ} {m : ℕ} {α : ℝ} {G : SimpleGraph (Fin n)} :
    HasBalancedSubsets n m α G ↔ ∀ X : Finset (Fin n), m ≤ X.card → BalancedCard α G X := by
  constructor
  · intro h X hX
    exact ⟨by rw [edgeCount_eq]; exact (h X hX).1, by rw [edgeCount_eq]; exact (h X hX).2⟩
  · intro h X hX
    rw [← edgeCount_eq]
    exact ⟨(h X hX).1, (h X hX).2⟩

end Erdos563Struct

end
