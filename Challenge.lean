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

This file states seventy-one theorems of the repository, each left as a `sorry` hole here and proved in
`Solution.lean`. The definitions they mention are copied word for word from the project files
(`HasBalancedSubsets`, `F`, `edgeCount`, `BalancedCard` from `Erdos563/Definitions.lean`; `winLo`, `winHi`
from `Erdos563/Propagation.lean`; `subsets`, `adjacentPairs`, `Q` from `Erdos563/Variance.lean`; `leafSize`,
`minShift`, `leafBound`, `sumBound` from `Erdos563/Shift.lean`), so that
this file depends on Mathlib only; `HasBalancedSubsets` and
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
* The exact three-regime dichotomy of every initially nonempty symmetric window (v0.3.0, `Erdos563/Regimes.lean`): for `m ≥ 3`
  and `a + b = binom m 2` the window `[a, b]` of width `σ = b − a` propagated by `winLo` / `winHi` is
  dying, subcritical or supercritical according as `σ < ⌊m/2⌋`, `⌊m/2⌋ ≤ σ ≤ m − 2`, or `σ ≥ m − 1`:
  in the dying regime (`m = 2k + 1` odd, `m = 2k + 2` even) it is empty by exactly one at the size
  `m + 2σ + 1` (`dying_window_odd`) or `m + 2σ + 2` (`dying_window_even`; that it is non-empty at every
  earlier size is `dying_from_odd` of the same file, not restated here); in the
  subcritical regime it is non-empty at every size, with the widths `σ + t` and `σ + t + 1` along the
  even and the odd steps (`subcritical_window_odd`, `subcritical_window_even`); in the supercritical
  regime it is non-empty at every size (`supercritical_window`).  Hence `m < F(n, α)` for every `α`-window
  of size `m` in the dying range once `n` is large enough (`F_gt_of_dichotomy`), in particular
  `m < F(n, α)` whenever `(1 − 2α)·binom m 2 ≤ ⌊m/2⌋` and `n ≥ m + 2⌊m/2⌋` (`F_ge_of_dichotomy`).
  Constant `1` in `(1 − 2α)⁻¹` is the ceiling of the window method: the windows of the subcritical and of
  the supercritical regime never die, and an `α`-window that is empty at its own size (as at `m = 3`,
  `α = 1/3`) is an obstruction without any propagation step (`F_gt_of_no_integer`).
* The second-order obstruction in the subcritical range (v0.3.0, `Erdos563/Variance.lean`,
  `Erdos563/Subcritical.lean`): the exact second moment of the edge counts of the `j`-subsets
  (`sum_edgeCount_sq_subsets`: `∑ e(X)² = E·C(n−2,j−2) + T·C(n−3,j−3) + (E² − E − T)·C(n−4,j−4)` with
  `T = ∑ deg(v)(deg(v) − 1)`), Cauchy–Schwarz on the degrees (`cauchy_degrees`), the exact two-term
  identity `Q_identity` for the variance `Q = ∑ (n(n−1) e(X) − j(j−1) E)²`, the lower bound `Q_lower` and
  the upper bound `Q_upper` (from the window widths), and the polynomial inequality `C6_inequality` that
  makes them incompatible for `j = 10m + 1`, `n ≥ 100j`, `m ≥ 10`.  Hence `m < F(n, α)` for `0 ≤ α`,
  `m ≥ 10` and `n ≥ 100(10m + 1)` whenever the `α`-window of size `m` has the width
  `σ = binom m 2 − 2⌊α · binom m 2⌋ − 2` with `⌊m/2⌋ ≤ σ ≤ m − 2` (`F_gt_of_subcritical`: the whole
  subcritical range), in particular whenever `⌊m/2⌋ + 2 ≤ (1 − 2α)·binom m 2 ≤ m − 1` (`F_gt_of_delta`), and
  the constant-`2` corollary `⌊2/(1 − 2α)⌋ < F(n, α)` for `0 ≤ α < 1/2`, `⌊2/(1 − 2α)⌋ ≥ 10`,
  `n ≥ 100(10⌊2/(1 − 2α)⌋ + 1)` (`F_gt_of_floor_two_delta`): against the constant `1` of the window
  method, `2⌊(1 − α)/(1 − 2α)⌋ + 1 ≤ F(n, α)`.
* The shifted-window recursion (v0.4.0, `Erdos563/Shift.lean`): a lower bound of order `log n` whose
  constant depends on `α`.  `window_shift`: if every `k`-set of a vertex set `S` has between `a` and `b`
  edges, then for every vertex `v ∈ S` the `(k − 1)`-sets of `S ∖ {v}` inside the neighbourhood of `v` have
  between `a − (k − 1)` and `b − (k − 1)` edges and those outside it between `a` and `b`.
  `card_lt_choose_of_window` (the leaf bound): a graph whose `k`-sets have between `a` and `b` edges with
  `1 ≤ a`, `b + 1 ≤ binom k 2` and `b < binom l 2` for some `l ≤ k` has fewer than `binom (k + l − 2) (k − 1)`
  vertices.  `leafSize b = (⌊√(8b + 1)⌋ + 3)/2` is the least `l` with `binom l 2 > b`
  (`leafSize_choose_two_gt`, `leafSize_pred_choose_two_le`), `leafBound k b = binom (k + leafSize b − 2) (k − 1)`,
  `minShift k r = r k + r(r − 1)/2`, and `sumBound k t b = ∑_{r ≤ t} binom t r · leafBound k (b − minShift k r)`.
  `card_lt_sum_of_window`: `S.card < sumBound (k − t) t b` if the largest shift `binom k 2 − binom (k − t) 2`
  of `t` steps stays below `a` and `b + 1 ≤ binom (k − t) 2`; `card_lt_two_pow_of_window`: then
  `S.card < 2^(2k − t − 2)`, below the Erdős–Szekeres bound `4^(k − 1)` for `t ≥ 1`.  For `F`:
  `F_gt_of_shift`: `m < F(n, α)` once `2^(2m − t − 2) ≤ n` for a depth `t` with `t + 2 ≤ m` and
  `(1 − α) binom m 2 + 1 ≤ binom (m − t) 2`; `F_gt_of_sqrt`: with `q = ⌈√(1 − α) m⌉`, `m < F(n, α)` once
  `q + 1 ≤ m` and `2^(m + q − 1) ≤ n`; `F_ge_log_sqrt`: for `0 < α < 1/2` and
  `2^((⌈4/α⌉ + 1)(1 + √(1 − α))) ≤ n`, `⌊log n / log 2 / (1 + √(1 − α))⌋ ≤ F(n, α)`; `F_gt_log_of_alpha`:
  for `0 < α < 1/2` and `2^(4(1 + √(1 − α))/(1 − √(1 − α))) ≤ n`, `log n / log 4 + 1 < F(n, α)`;
  `erdos_563_shift_bound` bundles five of them.

Not claimed: the asymptotic statement `erdos_563`, any upper bound of order `log n`, and any lower bound
with a dependence on `α` beyond the families above (`D + 2 ≤ F(n, α)`, `2⌊(1 − α)/(1 − 2α)⌋ + 1 ≤ F(n, α)`,
`⌊2/(1 − 2α)⌋ < F(n, α)`, and `c(α) log n` with `c(α) = 1/(1 + √(1 − α))` in base 2); the threshold
`n ≥ 100(10m + 1)` is not meant to be sharp, nor are the thresholds of the log form.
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

section Regimes

open scoped Classical

/-- The statement of `dying_window_odd_thm` (`Erdos563/Regimes.lean`), copied word for word. -/
theorem dying_window_odd (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ) (hk : 1 ≤ k)
    (hmk : m = 2 * k + 1) (hσ : σ + 1 ≤ k) (hA : 2 * a + σ = m.choose 2) :
    winHi m b (2 * σ + 1) + 1 = winLo m a (2 * σ + 1) := by
  sorry

/-- The statement of `dying_window_even_thm` (`Erdos563/Regimes.lean`), copied word for word. -/
theorem dying_window_even (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ) (hk : 1 ≤ k)
    (hmk : m = 2 * k + 2) (hσ : σ ≤ k) (hA : 2 * a + σ = m.choose 2) :
    winHi m b (2 * σ + 2) + 1 = winLo m a (2 * σ + 2) := by
  sorry

/-- The statement of `subcritical_window_odd_thm` (`Erdos563/Regimes.lean`), copied word for word. -/
theorem subcritical_window_odd (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ) (hk : 1 ≤ k)
    (hmk : m = 2 * k + 1) (hkσ : k ≤ σ) (hσ : σ + 1 ≤ 2 * k) (hA : 2 * a + σ = m.choose 2) :
    (∀ t : ℕ, 2 * winLo m a (2 * t) + (σ + t) = (m + 2 * t).choose 2 ∧
        2 * winLo m a (2 * t + 1) + (σ + t + 1) = (m + 2 * t + 1).choose 2) ∧
      ∀ i : ℕ, winLo m a i ≤ winHi m b i := by
  sorry

/-- The statement of `subcritical_window_even_thm` (`Erdos563/Regimes.lean`), copied word for word. -/
theorem subcritical_window_even (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ)
    (hk : 1 ≤ k) (hmk : m = 2 * k + 2) (hkσ : k + 1 ≤ σ) (hσ : σ + 2 ≤ 2 * k + 2)
    (hA : 2 * a + σ = m.choose 2) :
    (2 * winLo m a 1 + σ = (m + 1).choose 2 ∧
      ∀ t : ℕ, 2 * winLo m a (1 + 2 * t) + (σ + t) = (m + 1 + 2 * t).choose 2 ∧
        2 * winLo m a (1 + 2 * t + 1) + (σ + t + 1) = (m + 1 + 2 * t + 1).choose 2) ∧
      ∀ i : ℕ, winLo m a i ≤ winHi m b i := by
  sorry

/-- The statement of `supercritical_window_thm` (`Erdos563/Regimes.lean`), copied word for word. -/
theorem supercritical_window (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (s : ℕ)
    (hσ : (m - 1) + 2 * a + s = m.choose 2) (i : ℕ) :
    (m + i - 1) + 2 * winLo m a i ≤ (m + i).choose 2 ∧ winLo m a i ≤ winHi m b i := by
  sorry

variable {n : ℕ} {α : ℝ}

/-- The statement of `F_gt_of_dichotomy_thm` (`Erdos563/Regimes.lean`), copied word for word. -/
theorem F_gt_of_dichotomy (m : ℕ) (α : ℝ) (hm : 3 ≤ m)
    (hwin : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      (Nat.floor (α * (m.choose 2 : ℝ))) + 1 ≤ e ∧
        e + (Nat.floor (α * (m.choose 2 : ℝ))) + 2 ≤ m.choose 2 + 1)
    (hσ : 2 * (m.choose 2 - 2 * (Nat.floor (α * (m.choose 2 : ℝ))) - 2) < 2 * (m / 2))
    (hn : m + 2 * (m.choose 2 - 2 * (Nat.floor (α * (m.choose 2 : ℝ))) - 2) + 2 ≤ n) :
    m < F n α := by
  sorry

/-- The statement of `F_ge_of_dichotomy_thm` (`Erdos563/Regimes.lean`), copied word for word. -/
theorem F_ge_of_dichotomy (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 3 ≤ m)
    (hαC : (1 - 2 * α) * (m.choose 2 : ℝ) ≤ ((m / 2 : ℕ) : ℝ))
    (hn : m + 2 * (m / 2) ≤ n) : m < F n α := by
  sorry

end Regimes

section Variance

variable {n : ℕ}

open scoped Classical

/-- Copied word for word from `Erdos563/Variance.lean`. -/
def subsets (n j : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard j

/-- Copied word for word from `Erdos563/Variance.lean`. -/
noncomputable def adjacentPairs (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n) × Sym2 (Fin n)) :=
  G.edgeFinset.offDiag.filter (fun p => (p.1.toFinset ∩ p.2.toFinset).Nonempty)

/-- Copied word for word from `Erdos563/Variance.lean`. -/
noncomputable def Q (G : SimpleGraph (Fin n)) (j : ℕ) : ℤ :=
  ∑ X ∈ subsets n j,
    (((n * (n - 1) : ℕ) : ℤ) * (edgeCount G X : ℤ)
      - ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ))^2

/-- The statement of `sum_edgeCount_sq_subsets_thm` (`Erdos563/Variance.lean`), copied word for word. -/
theorem sum_edgeCount_sq_subsets (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) :
    (∑ X ∈ subsets n j, (edgeCount G X)^2)
      = G.edgeFinset.card * (n - 2).choose (j - 2)
        + (adjacentPairs G).card * (n - 3).choose (j - 3)
        + ((G.edgeFinset.offDiag.card - (adjacentPairs G).card) * (n - 4).choose (j - 4)) := by
  sorry

/-- The statement of `cauchy_degrees_thm` (`Erdos563/Variance.lean`), copied word for word. -/
theorem cauchy_degrees (G : SimpleGraph (Fin n)) :
    4 * (G.edgeFinset.card : ℤ) ^ 2 ≤ (n : ℤ) * ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ)
      + 2 * (n : ℤ) * (G.edgeFinset.card : ℤ) := by
  sorry

/-- The statement of `Q_identity_thm` (`Erdos563/Variance.lean`), copied word for word. -/
theorem Q_identity (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) (hjn : j + 1 ≤ n) :
    (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ)) * Q G j
      = (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
          * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
          * (G.edgeFinset.card : ℤ) * (((n * (n - 1) : ℕ) : ℤ) - 2 * (G.edgeFinset.card : ℤ))
        + ((n.choose j : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ) * (((j - 2 : ℕ) : ℤ))
            * (((n - j : ℕ) : ℤ)) * (((n - 1 : ℕ) : ℤ))
            * (((n : ℕ) : ℤ) * ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ)
                + 2 * ((n : ℕ) : ℤ) * (G.edgeFinset.card : ℤ)
                - 4 * (G.edgeFinset.card : ℤ) ^ 2) := by
  sorry

/-- The statement of `Q_upper_thm` (`Erdos563/Variance.lean`), copied word for word. -/
theorem Q_upper (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j)
    (σj σn : ℕ)
    (hwin : ∀ X ∈ subsets n j,
      2 * (edgeCount G X : ℕ) ≤ (j.choose 2 : ℕ) + σj
      ∧ (j.choose 2 : ℕ) ≤ 2 * (edgeCount G X : ℕ) + σj)
    (hE1 : 2 * (G.edgeFinset.card : ℕ) ≤ (n.choose 2 : ℕ) + σn)
    (hE2 : (n.choose 2 : ℕ) ≤ 2 * (G.edgeFinset.card : ℕ) + σn) :
    4 * ((j * (j - 1) : ℕ) : ℤ) * Q G j
      ≤ (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
          * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
              + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2 := by
  sorry

/-- The statement of `Q_lower_thm` (`Erdos563/Variance.lean`), copied word for word. -/
theorem Q_lower (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) :
    (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
        * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
        * (G.edgeFinset.card : ℤ) * (((n * (n - 1) : ℕ) : ℤ) - 2 * (G.edgeFinset.card : ℤ))
      ≤ (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ)) * Q G j := by
  sorry

end Variance

section Subcritical

variable {n : ℕ} {α : ℝ}

open scoped Classical

/-- The statement of `C6_inequality_thm` (`Erdos563/Subcritical.lean`), copied word for word. -/
theorem C6_inequality (m n j σj σn : ℕ) (hm : 10 ≤ m) (hj : j = 10 * m + 1) (hn : 100 * j ≤ n)
    (hσj : 2 * σj ≤ j + m - 3) (hσn : 2 * σn ≤ n + m - 3) :
    2 * (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ))
        * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
            + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ)) ^ 2
      < ((j * (j - 1) : ℕ) : ℤ) * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
          * ((((n * (n - 1) : ℕ) : ℤ)) ^ 2 - 4 * ((σn : ℕ) : ℤ) ^ 2) := by
  sorry

/-- The statement of `F_gt_of_subcritical_thm` (`Erdos563/Subcritical.lean`), copied word for word. -/
theorem F_gt_of_subcritical (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 10 ≤ m)
    (hσlo : m / 2 ≤ m.choose 2 - 2 * Nat.floor (α * (m.choose 2 : ℝ)) - 2)
    (hσhi : m.choose 2 - 2 * Nat.floor (α * (m.choose 2 : ℝ)) - 2 + 2 ≤ m)
    (hn : 100 * (10 * m + 1) ≤ n) : m < F n α := by
  sorry

/-- The statement of `F_gt_of_delta_thm` (`Erdos563/Subcritical.lean`), copied word for word. -/
theorem F_gt_of_delta (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 10 ≤ m)
    (hlo : ((m / 2 + 2 : ℕ) : ℝ) ≤ (1 - 2 * α) * (m.choose 2 : ℝ))
    (hhi : (1 - 2 * α) * (m.choose 2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ))
    (hn : 100 * (10 * m + 1) ≤ n) : m < F n α := by
  sorry

/-- The statement of `F_gt_of_floor_two_delta_thm` (`Erdos563/Subcritical.lean`), copied word for word. -/
theorem F_gt_of_floor_two_delta (α : ℝ) (hα : 0 ≤ α) (hαhalf : α < 1 / 2)
    (m : ℕ) (hm : 10 ≤ m) (hmfloor : m = Nat.floor (2 / (1 - 2 * α)))
    (hn : 100 * (10 * m + 1) ≤ n) : m < F n α := by
  sorry

end Subcritical

section ShiftSplit

variable {n : ℕ}

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

open scoped Classical

/-- The statement of `window_shift_thm` (`Erdos563/Shift.lean`), copied word for word. -/
theorem window_shift {S : Finset (Fin n)} {k a b : ℕ} (hk : 2 ≤ k) {v : Fin n} (hv : v ∈ S)
    (hwin : ∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) :
    (∀ Y ⊆ (S.erase v).filter (fun u => G.Adj v u), Y.card = k - 1 →
        a - (k - 1) ≤ edgeCount G Y ∧ edgeCount G Y ≤ b - (k - 1)) ∧
    ∀ Y ⊆ (S.erase v).filter (fun u => ¬ G.Adj v u), Y.card = k - 1 →
      a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b := by
  sorry

end ShiftSplit

section Shift

variable {n : ℕ}

open scoped Classical

/-- Copied word for word from `Erdos563/Shift.lean`. -/
def leafSize (b : ℕ) : ℕ := (Nat.sqrt (8 * b + 1) + 3) / 2

/-- Copied word for word from `Erdos563/Shift.lean`. -/
def minShift (k r : ℕ) : ℕ := r * k + r * (r - 1) / 2

/-- Copied word for word from `Erdos563/Shift.lean`. -/
def leafBound (k b : ℕ) : ℕ := (k + leafSize b - 2).choose (k - 1)

/-- Copied word for word from `Erdos563/Shift.lean`. -/
def sumBound (k t b : ℕ) : ℕ := ∑ r ∈ Finset.range (t + 1), t.choose r * leafBound k (b - minShift k r)

/-- The statement of `card_lt_choose_of_window_thm` (`Erdos563/Shift.lean`), copied word
  for word. -/
theorem card_lt_choose_of_window (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {k a b l : ℕ}
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : b + 1 ≤ k.choose 2) (hlk : l ≤ k) (hbl : b < l.choose 2)
    (hwin : ∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) :
    S.card < (k + l - 2).choose (k - 1) := by
  sorry

/-- The statement of `leafSize_choose_two_gt_thm` (`Erdos563/Shift.lean`), copied word for
  word. -/
theorem leafSize_choose_two_gt (b : ℕ) : b < (leafSize b).choose 2 := by
  sorry

/-- The statement of `leafSize_pred_choose_two_le_thm` (`Erdos563/Shift.lean`), copied
  word for word. -/
theorem leafSize_pred_choose_two_le (b : ℕ) : ((leafSize b) - 1).choose 2 ≤ b := by
  sorry

/-- The statement of `card_lt_sum_of_window_thm` (`Erdos563/Shift.lean`), copied word for word. -/
theorem card_lt_sum_of_window :
    ∀ (t k : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a b : ℕ), 1 ≤ a → t + 2 ≤ k →
      k.choose 2 - (k - t).choose 2 + 1 ≤ a → b + 1 ≤ (k - t).choose 2 →
      (∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) →
      S.card < sumBound (k - t) t b := by
  sorry

/-- The statement of `card_lt_two_pow_of_window_thm` (`Erdos563/Shift.lean`), copied word
  for word. -/
theorem card_lt_two_pow_of_window (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k t a b : ℕ)
    (ha : 1 ≤ a) (htk : t + 2 ≤ k) (hMa : k.choose 2 - (k - t).choose 2 + 1 ≤ a)
    (hMb : b + 1 ≤ (k - t).choose 2)
    (hwin : ∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) :
    S.card < 2 ^ (2 * k - t - 2) := by
  sorry

/-- The statement of `F_gt_of_shift_thm` (`Erdos563/Shift.lean`), copied word for word. -/
theorem F_gt_of_shift (m t : ℕ) (α : ℝ) (hα : 0 ≤ α) (htk : t + 2 ≤ m)
    (hC : (1 - α) * (m.choose 2 : ℝ) + 1 ≤ ((m - t).choose 2 : ℝ))
    (hn : 2 ^ (2 * m - t - 2) ≤ n) : m < F n α := by
  sorry

/-- The statement of `F_gt_of_sqrt_thm` (`Erdos563/Shift.lean`), copied word for word. -/
theorem F_gt_of_sqrt (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hαhalf : α < 1 / 2) (hm : 2 ≤ m)
    (hq : Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) + 1 ≤ m)
    (hn : 2 ^ (m + Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) - 1) ≤ n) : m < F n α := by
  sorry

/-- The statement of `F_ge_log_sqrt_thm` (`Erdos563/Shift.lean`), copied word for word. -/
theorem F_ge_log_sqrt (n : ℕ) (α : ℝ) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (hn : (2 : ℝ) ^ (((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α))) ≤ n) :
    Nat.floor (Real.log n / Real.log 2 / (1 + Real.sqrt (1 - α))) ≤ F n α := by
  sorry

/-- The statement of `F_gt_log_of_alpha_thm` (`Erdos563/Shift.lean`), copied word for word. -/
theorem F_gt_log_of_alpha (n : ℕ) (α : ℝ) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (hn : (2 : ℝ) ^ (4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α))) ≤ n) :
    Real.log n / Real.log 4 + 1 < (F n α : ℝ) := by
  sorry

/-- The statement of `erdos_563_shift_bound_thm` (`Erdos563/Shift.lean`), copied word for word. -/
theorem erdos_563_shift_bound :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k t a b : ℕ), 1 ≤ a → t + 2 ≤ k →
        k.choose 2 - (k - t).choose 2 + 1 ≤ a → b + 1 ≤ (k - t).choose 2 →
        (∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) → S.card < 2 ^ (2 * k - t - 2)) ∧
    (∀ (n m t : ℕ) (α : ℝ), 0 ≤ α → t + 2 ≤ m →
        (1 - α) * (m.choose 2 : ℝ) + 1 ≤ ((m - t).choose 2 : ℝ) → 2 ^ (2 * m - t - 2) ≤ n → m < F n α) ∧
    (∀ (n m : ℕ) (α : ℝ), 0 ≤ α → α < 1 / 2 → 2 ≤ m → Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) + 1 ≤ m →
        2 ^ (m + Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) - 1) ≤ n → m < F n α) ∧
    (∀ (n : ℕ) (α : ℝ), 0 < α → α < 1 / 2 →
        (2 : ℝ) ^ (((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α))) ≤ n →
        Nat.floor (Real.log n / Real.log 2 / (1 + Real.sqrt (1 - α))) ≤ F n α) ∧
    ∀ (n : ℕ) (α : ℝ), 0 < α → α < 1 / 2 →
      (2 : ℝ) ^ (4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α))) ≤ n →
        Real.log n / Real.log 4 + 1 < (F n α : ℝ) := by
  sorry

end Shift

end Erdos563Struct

end
