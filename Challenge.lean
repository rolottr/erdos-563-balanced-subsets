module

public import Mathlib

/-!
# Challenge: Erdős Problem #563 (`F(n, α)`, balanced 2-colourings of `K_n`)

[Erdős Problem #563](https://www.erdosproblems.com/563) asks whether, for every `0 ≤ α < 1/2`,
`F(n, α) ~ c_α log n` for a constant `c_α`. In
[`FormalConjectures/ErdosProblems/563.lean`](https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/ErdosProblems/563.lean)
of google-deepmind/formal-conjectures the open statement is `erdos_563`, over the two definitions
`Erdos563.HasBalancedSubsets` and `Erdos563.F` (commit `6fbb54f24ccc2e64dcfaffc28c58950e377110d2`, the last one that touched the file).
**The problem is open and is not claimed here.**

This file states forty-four theorems of the repository, each left as a `sorry` hole here and proved in
`Solution.lean`. The definitions they mention are copied word for word from the project files
(`HasBalancedSubsets`, `F`, `edgeCount`, `BalancedCard` from `Erdos563/Definitions.lean`; `winLo`, `winHi`
from `Erdos563/Propagation.lean`), so that this file depends on Mathlib only; `HasBalancedSubsets` and
`F` are the upstream definitions word for word. The explanatory docstrings are in the project files.

Write `e(X)` for the number of red edges inside a vertex set `X`: `F(n, α)` is the least `m` such that
some 2-colouring of `K_n` has `α binom |X| 2 < e(X) < (1 - α) binom |X| 2` for every `X` with `|X| ≥ m`;
`n + 1` is the vacuous value.

* Heredity `hasBalancedSubsets_iff_card_eq` (only the `m`-sets matter, `m ≥ 2`); the basic lower
  bounds `F_le_succ`, `two_le_F`, `three_le_F`, `four_le_F_ramsey`.
* The jump to the vacuous value, exactly: `F_eq_succ_iff`, `F_eq_succ_iff_odd`, `F_eq_succ_iff_even`,
  `F_half`.  The plateau `F_eq_zero_of_lt` and monotonicity `F_mono_alpha`.
* Obstructions: `F_gt_of_no_integer`, `F_gt_of_constant_of_not_dvd`, `edgeCount_in_propagated_window`,
  `F_gt_of_window_dead`, with the instances `four_le_F`, `five_le_F`, `six_le_F`, `seven_le_F`,
  `eight_le_F`, and the five bounds `seven_le_F_of_two_fifths`, `eleven_le_F`, `thirteen_le_F`,
  `seventeen_le_F`, `twentythree_le_F` (`erdos_563_propagation_bounds`).
* The table for `n ≤ 8`: `erdos_563_exact_small_values` (thirty cells, twenty-nine exact) and the
  bracket `F_eight_bounds` (`6 ≤ F(8, α) ≤ 7` on `[2/5, 7/15)`); since v0.2.0 also the closed cell
  `F_eight_seven_of_two_fifths` (`F(8, α) = 7` there), `7 ≤ F(8, α)` for `α ≥ 2/5` (`seven_le_F_eight`)
  and the complete table `erdos_563_exact_small_values_complete` (thirty exact cells).
* The uniform window-death theorem (v0.2.0): for every odd `D = 2k + 1` the symmetric window
  `[k² + k + 1, k² + 2k]` of size `D + 1` has the closed forms `winLo_symmetric`, `winHi_symmetric`, is
  non-empty below the size `2D` (`symmetric_window_alive`) and empty there (`symmetric_window_death`); hence
  `D + 2 ≤ F(n, α)` for `n ≥ 2D`, `α ≥ (D - 1)/(2D)` (`F_ge_of_symmetric_window`), in closed form
  `2⌊(1 - α)/(1 - 2α)⌋ + 1 ≤ F(n, α)` for `n ≥ 4⌊(1 - α)/(1 - 2α)⌋ - 2` (`F_ge_of_floor`,
  `F_ge_of_floor_exact`), above the Ramsey bound (`symmetric_window_beats_ramsey`).  Five of these
  statements are bundled in `erdos_563_uniform_window_bound`: the death, the non-emptiness below
  the size `2D`, the bound in `D`, the bound `F_ge_of_floor` with the parameter `k'` free, and the
  Ramsey comparison; the two closed forms and `F_ge_of_floor_exact` are stated separately.
* Erdős–Szekeres `es_aux`, `card_lt_pow_of_hasBalancedSubsets`, and `F_gt_log` (`log n / log 4 < F(n, α)`);
  `hasBalancedSubsets_zero_iff` (`F(n, 0)` and Ramsey numbers).

Not claimed: the asymptotic statement `erdos_563`, any upper bound of order `log n`, and any lower bound
with a dependence on `α` beyond the family `D + 2 ≤ F(n, α)` above.
-/

@[expose] public section

namespace Erdos563Struct

section Definitions

variable {n : ℕ}

open scoped Classical

/-- Copied word for word from `Erdos563/Definitions.lean`. -/
def HasBalancedSubsets (n : ℕ) (m : ℕ) (α : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (X : Finset (Fin n)), m ≤ X.card →
    α * (X.card.choose 2 : ℝ) < ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) ∧
    ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) < (1 - α) * (X.card.choose 2 : ℝ)

/-- Copied word for word from `Erdos563/Definitions.lean`. -/
noncomputable def F (n : ℕ) (α : ℝ) : ℕ :=
  sInf {m | ∃ (G : SimpleGraph (Fin n)), HasBalancedSubsets n m α G}

/-- Copied word for word from `Erdos563/Definitions.lean`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : ℕ :=
  {e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.toFinset ⊆ X}.ncard

/-- Copied word for word from `Erdos563/Definitions.lean`. -/
def BalancedCard (α : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Prop :=
  α * (X.card.choose 2 : ℝ) < (edgeCount G X : ℝ) ∧
    (edgeCount G X : ℝ) < (1 - α) * (X.card.choose 2 : ℝ)

end Definitions

section DoubleCount

variable {n : ℕ}

open scoped Classical

/-- The statement of `hasBalancedSubsets_iff_card_eq_thm` (`Erdos563/DoubleCount.lean`), copied word
  for word. -/
theorem hasBalancedSubsets_iff_card_eq {α : ℝ} {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n)) :
    HasBalancedSubsets n m α G ↔ ∀ X : Finset (Fin n), X.card = m → BalancedCard α G X := by
  sorry

end DoubleCount

section Structural

variable {n : ℕ} {α : ℝ}

open scoped Classical

/-- The statement of `F_le_succ_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem F_le_succ : F n α ≤ n + 1 := by
  sorry

/-- The statement of `two_le_F_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem two_le_F (hn : 1 ≤ n) : 2 ≤ F n α := by
  sorry

/-- The statement of `three_le_F_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem three_le_F (hn : 2 ≤ n) (hα : 0 ≤ α) : 3 ≤ F n α := by
  sorry

/-- The statement of `F_eq_succ_iff_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem F_eq_succ_iff :
    F n α = n + 1 ↔ ∀ e : ℕ, e ≤ n.choose 2 →
      (e : ℝ) ≤ α * (n.choose 2 : ℝ) ∨ (1 - α) * (n.choose 2 : ℝ) ≤ (e : ℝ) := by
  sorry

/-- The statement of `F_eq_succ_iff_odd_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem F_eq_succ_iff_odd (hn : 2 ≤ n) (hC : n.choose 2 % 2 = 1) :
    F n α = n + 1 ↔ 1 / 2 - 1 / (2 * (n.choose 2 : ℝ)) ≤ α := by
  sorry

/-- The statement of `F_eq_succ_iff_even_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem F_eq_succ_iff_even (hn : 2 ≤ n) (hC : n.choose 2 % 2 = 0) :
    F n α = n + 1 ↔ 1 / 2 ≤ α := by
  sorry

/-- The statement of `F_half_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem F_half : F n (1 / 2) = n + 1 := by
  sorry

/-- The statement of `F_eq_zero_of_lt_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem F_eq_zero_of_lt (hn : 3 ≤ n) (hα0 : 0 ≤ α)
    (hα : α < 1 / (n.choose 2 : ℝ)) : F n α = F n 0 := by
  sorry

/-- The statement of `F_mono_alpha_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem F_mono_alpha {α' : ℝ} (hαα : α ≤ α') : F n α ≤ F n α' := by
  sorry

/-- The statement of `F_gt_of_no_integer_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem F_gt_of_no_integer {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (h : ∀ e : ℕ, ¬ (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ))) :
    m < F n α := by
  sorry

/-- The statement of `F_gt_of_constant_of_not_dvd_thm` (`Erdos563/Structural.lean`), copied word for
  word. -/
theorem F_gt_of_constant_of_not_dvd (m k t : ℕ) (hm : 3 ≤ m) (hmk : m ≤ k) (hkn : k ≤ n)
    (h : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      e = t)
    (hd : ¬ m.choose 2 ∣ t * k.choose 2) : m < F n α := by
  sorry

/-- The statement of `five_le_F_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem five_le_F (hα : 1 / 3 ≤ α) (hn : 6 ≤ n) : 5 ≤ F n α := by
  sorry

/-- The statement of `six_le_F_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem six_le_F (hα : 2 / 5 ≤ α) (hn : 6 ≤ n) : 6 ≤ F n α := by
  sorry

/-- The statement of `seven_le_F_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem seven_le_F (hα : 7 / 15 ≤ α) (hn : 6 ≤ n) : 7 ≤ F n α := by
  sorry

/-- The statement of `eight_le_F_thm` (`Erdos563/Structural.lean`), copied word for word. -/
theorem eight_le_F (hα : 10 / 21 ≤ α) (hn : 7 ≤ n) : 8 ≤ F n α := by
  sorry

end Structural

section Propagation

variable {n : ℕ} {α : ℝ}

open scoped Classical

/-- Copied word for word from `Erdos563/Propagation.lean`. -/
def winLo (m a : ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => ((m + i + 1) * winLo m a i + (m + i - 1) - 1) / (m + i - 1)

/-- Copied word for word from `Erdos563/Propagation.lean`. -/
def winHi (m b : ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 => (m + i + 1) * winHi m b i / (m + i - 1)

/-- The statement of `edgeCount_in_propagated_window_thm` (`Erdos563/Propagation.lean`), copied word
  for word. -/
theorem edgeCount_in_propagated_window (m a b : ℕ) (hm : 3 ≤ m) (G : SimpleGraph (Fin n))
    (_hmn : m ≤ n)
    (h : ∀ W : Finset (Fin n), W.card = m → a ≤ edgeCount G W ∧ edgeCount G W ≤ b) :
    ∀ i : ℕ, m + i ≤ n → ∀ Z : Finset (Fin n), Z.card = m + i →
      winLo m a i ≤ edgeCount G Z ∧ edgeCount G Z ≤ winHi m b i := by
  sorry

/-- The statement of `F_gt_of_window_dead_thm` (`Erdos563/Propagation.lean`), copied word for word. -/
theorem F_gt_of_window_dead (m a b j : ℕ) (hm : 3 ≤ m) (hmj : m ≤ j) (hjn : j ≤ n)
    (hdead : winHi m b (j - m) < winLo m a (j - m))
    (hwin : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      a ≤ e ∧ e ≤ b) : m < F n α := by
  sorry

/-- The statement of `seven_le_F_of_two_fifths_thm` (`Erdos563/Propagation.lean`), copied word for
  word. -/
theorem seven_le_F_of_two_fifths (hα : 2 / 5 ≤ α) (hn : 10 ≤ n) : 7 ≤ F n α := by
  sorry

/-- The statement of `eleven_le_F_thm` (`Erdos563/Propagation.lean`), copied word for word. -/
theorem eleven_le_F (hα : 7 / 15 ≤ α) (hn : 14 ≤ n) : 11 ≤ F n α := by
  sorry

/-- The statement of `thirteen_le_F_thm` (`Erdos563/Propagation.lean`), copied word for word. -/
theorem thirteen_le_F (hα : 7 / 15 ≤ α) (hn : 22 ≤ n) : 13 ≤ F n α := by
  sorry

/-- The statement of `seventeen_le_F_thm` (`Erdos563/Propagation.lean`), copied word for word. -/
theorem seventeen_le_F (hα : 7 / 15 ≤ α) (hn : 30 ≤ n) : 17 ≤ F n α := by
  sorry

/-- The statement of `twentythree_le_F_thm` (`Erdos563/Propagation.lean`), copied word for word. -/
theorem twentythree_le_F (hα : 10 / 21 ≤ α) (hn : 42 ≤ n) : 23 ≤ F n α := by
  sorry

/-- The statement of `erdos_563_propagation_bounds_thm` (`Erdos563/Propagation.lean`), copied word
  for word. -/
theorem erdos_563_propagation_bounds :
    (∀ n : ℕ, 10 ≤ n → ∀ α : ℝ, 2 / 5 ≤ α → 7 ≤ F n α) ∧
    (∀ n : ℕ, 14 ≤ n → ∀ α : ℝ, 7 / 15 ≤ α → 11 ≤ F n α) ∧
    (∀ n : ℕ, 22 ≤ n → ∀ α : ℝ, 7 / 15 ≤ α → 13 ≤ F n α) ∧
    (∀ n : ℕ, 30 ≤ n → ∀ α : ℝ, 7 / 15 ≤ α → 17 ≤ F n α) ∧
    (∀ n : ℕ, 42 ≤ n → ∀ α : ℝ, 10 / 21 ≤ α → 23 ≤ F n α) := by
  sorry

end Propagation

section Ramsey

variable {n : ℕ} {α : ℝ}

open scoped Classical

/-- The statement of `es_aux_thm` (`Erdos563/Ramsey.lean`), copied word for word. -/
theorem es_aux : ∀ N k l : ℕ, k + l = N → ∀ (V : Type) [DecidableEq V] [Fintype V]
    (G : SimpleGraph V), 1 ≤ k → 1 ≤ l → (k + l - 2).choose (k - 1) ≤ Fintype.card V →
    ∃ X : Finset V, (X.card = k ∧ ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∨
      (X.card = l ∧ ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b) := by
  sorry

/-- The statement of `four_le_F_ramsey_thm` (`Erdos563/Ramsey.lean`), copied word for word. -/
theorem four_le_F_ramsey (hn : 6 ≤ n) (hα : 0 ≤ α) : 4 ≤ F n α := by
  sorry

/-- The statement of `card_lt_pow_of_hasBalancedSubsets_thm` (`Erdos563/Ramsey.lean`), copied word
  for word. -/
theorem card_lt_pow_of_hasBalancedSubsets (G : SimpleGraph (Fin n)) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) (hα : 0 ≤ α) (hG : HasBalancedSubsets n m α G) : n < 4 ^ (m - 1) := by
  sorry

/-- The statement of `F_gt_log_thm` (`Erdos563/Ramsey.lean`), copied word for word. -/
theorem F_gt_log (hn : 1 ≤ n) (hα : 0 ≤ α) : Real.log n / Real.log 4 < (F n α : ℝ) := by
  sorry

/-- The statement of `hasBalancedSubsets_zero_iff_thm` (`Erdos563/Ramsey.lean`), copied word for
  word. -/
theorem hasBalancedSubsets_zero_iff {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n)) :
    HasBalancedSubsets n m 0 G ↔ ∀ X : Finset (Fin n), X.card = m →
      ¬ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∧ ¬ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b) := by
  sorry

end Ramsey

section Table

variable {n : ℕ} {α : ℝ}

/-- The statement of `four_le_F_thm` (`Erdos563/Table.lean`), copied word for word. -/
theorem four_le_F (hα : 1 / 3 ≤ α) (hn : 3 ≤ n) : 4 ≤ F n α := by
  sorry

/-- The statement of `F_eight_bounds_thm` (`Erdos563/Table.lean`), copied word for word. -/
theorem F_eight_bounds (hα : 2 / 5 ≤ α) (hα' : α < 7 / 15) : 6 ≤ F 8 α ∧ F 8 α ≤ 7 := by
  sorry

/-- The statement of `erdos_563_exact_small_values_thm` (`Erdos563/Table.lean`), copied word for
  word. -/
theorem erdos_563_exact_small_values :
    (∀ α : ℝ, 0 ≤ α → α < 1 / 3 → F 3 α = 3 ∧ F 4 α = 3 ∧ F 5 α = 3 ∧ F 6 α = 4 ∧
      F 7 α = 4 ∧ F 8 α = 4) ∧
    (∀ α : ℝ, 1 / 3 ≤ α → α < 2 / 5 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 5 ∧
      F 7 α = 5 ∧ F 8 α = 5) ∧
    (∀ α : ℝ, 2 / 5 ≤ α → α < 7 / 15 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 6 ∧
      F 7 α = 6 ∧ 6 ≤ F 8 α ∧ F 8 α ≤ 7) ∧
    (∀ α : ℝ, 7 / 15 ≤ α → α < 10 / 21 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 7 ∧
      F 7 α = 7 ∧ F 8 α = 7) ∧
    (∀ α : ℝ, 10 / 21 ≤ α → α < 1 / 2 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 7 ∧
      F 7 α = 8 ∧ F 8 α = 8) := by
  sorry

end Table

section Symmetric

variable {n : ℕ} {α : ℝ}

/-- The statement of `winLo_symmetric_thm` (`Erdos563/Symmetric.lean`), copied word for word. -/
theorem winLo_symmetric (k i : ℕ) (hi : i + 2 ≤ 2 * k + 2) :
    2 * winLo (2 * k + 2) (k * k + k + 1) i + k = (2 * k + 2 + i).choose 2 + i / 2 + 1 := by
  sorry

/-- The statement of `winHi_symmetric_thm` (`Erdos563/Symmetric.lean`), copied word for word. -/
theorem winHi_symmetric (k i : ℕ) (hi : i + 2 ≤ 2 * k + 2) :
    2 * winHi (2 * k + 2) (k * k + 2 * k) i + i / 2 + 1 = (2 * k + 2 + i).choose 2 + k := by
  sorry

/-- The statement of `symmetric_window_alive_thm` (`Erdos563/Symmetric.lean`), copied word for word. -/
theorem symmetric_window_alive (k i : ℕ) (hi : i + 1 ≤ 2 * k) :
    winLo (2 * k + 2) (k * k + k + 1) i ≤ winHi (2 * k + 2) (k * k + 2 * k) i := by
  sorry

/-- The statement of `symmetric_window_death_thm` (`Erdos563/Symmetric.lean`), copied word for word. -/
theorem symmetric_window_death (k : ℕ) :
    winHi (2 * k + 2) (k * k + 2 * k) (2 * k) + 1 = winLo (2 * k + 2) (k * k + k + 1) (2 * k) := by
  sorry

/-- The statement of `F_ge_of_symmetric_window_thm` (`Erdos563/Symmetric.lean`), copied word for word. -/
theorem F_ge_of_symmetric_window (k : ℕ) (hα : (k : ℝ) / (2 * k + 1) ≤ α) (hn : 4 * k + 2 ≤ n) :
    2 * k + 3 ≤ F n α := by
  sorry

/-- The statement of `F_ge_of_floor_thm` (`Erdos563/Symmetric.lean`), copied word for word. -/
theorem F_ge_of_floor (hα : α < 1 / 2) (k' : ℕ) (hk' : (k' : ℝ) ≤ (1 - α) / (1 - 2 * α))
    (hn : 4 * k' - 2 ≤ n) : 2 * k' + 1 ≤ F n α := by
  sorry

/-- The statement of `F_ge_of_floor_exact_thm` (`Erdos563/Symmetric.lean`), copied word for word. -/
theorem F_ge_of_floor_exact (hα : α < 1 / 2)
    (hn : 4 * Nat.floor ((1 - α) / (1 - 2 * α)) - 2 ≤ n) :
    2 * Nat.floor ((1 - α) / (1 - 2 * α)) + 1 ≤ F n α := by
  sorry

/-- The statement of `symmetric_window_beats_ramsey_thm` (`Erdos563/Symmetric.lean`), copied word for
word. -/
theorem symmetric_window_beats_ramsey (k : ℕ) : Real.log (4 * k + 2) / Real.log 4 < 2 * k + 1 := by
  sorry

/-- The statement of `erdos_563_uniform_window_bound_thm` (`Erdos563/Symmetric.lean`), copied word for
word. -/
theorem erdos_563_uniform_window_bound :
    (∀ k : ℕ, winHi (2 * k + 2) (k * k + 2 * k) (2 * k) + 1 = winLo (2 * k + 2) (k * k + k + 1) (2 * k)) ∧
      (∀ (k : ℕ) (i : ℕ), i + 1 ≤ 2 * k →
        winLo (2 * k + 2) (k * k + k + 1) i ≤ winHi (2 * k + 2) (k * k + 2 * k) i) ∧
      (∀ (k : ℕ) (n : ℕ), 4 * k + 2 ≤ n → ∀ α : ℝ, (k : ℝ) / (2 * k + 1) ≤ α → 2 * k + 3 ≤ F n α) ∧
      (∀ n : ℕ, ∀ α : ℝ, α < 1 / 2 → ∀ k' : ℕ, (k' : ℝ) ≤ (1 - α) / (1 - 2 * α) →
        4 * k' - 2 ≤ n → 2 * k' + 1 ≤ F n α) ∧
      (∀ k : ℕ, Real.log (4 * k + 2) / Real.log 4 < 2 * k + 1) := by
  sorry

end Symmetric

section Eight

variable {n : ℕ} {α : ℝ}

/-- The statement of `seven_le_F_eight_thm` (`Erdos563/Eight.lean`), copied word for word. -/
theorem seven_le_F_eight (hα : 2 / 5 ≤ α) : 7 ≤ F 8 α := by
  sorry

/-- The statement of `F_eight_seven_of_two_fifths_thm` (`Erdos563/Eight.lean`), copied word for word. -/
theorem F_eight_seven_of_two_fifths (hα : 2 / 5 ≤ α) (hα' : α < 7 / 15) : F 8 α = 7 := by
  sorry

/-- The statement of `erdos_563_exact_small_values_complete_thm` (`Erdos563/Eight.lean`), copied word for
word. -/
theorem erdos_563_exact_small_values_complete :
    (∀ α : ℝ, 0 ≤ α → α < 1 / 3 → F 3 α = 3 ∧ F 4 α = 3 ∧ F 5 α = 3 ∧ F 6 α = 4 ∧
      F 7 α = 4 ∧ F 8 α = 4) ∧
    (∀ α : ℝ, 1 / 3 ≤ α → α < 2 / 5 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 5 ∧
      F 7 α = 5 ∧ F 8 α = 5) ∧
    (∀ α : ℝ, 2 / 5 ≤ α → α < 7 / 15 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 6 ∧
      F 7 α = 6 ∧ F 8 α = 7) ∧
    (∀ α : ℝ, 7 / 15 ≤ α → α < 10 / 21 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 7 ∧
      F 7 α = 7 ∧ F 8 α = 7) ∧
    (∀ α : ℝ, 10 / 21 ≤ α → α < 1 / 2 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 7 ∧
      F 7 α = 8 ∧ F 8 α = 8) := by
  sorry

end Eight

end Erdos563Struct

end
