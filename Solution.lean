module

public import Erdos563.Witnesses
public import Erdos563.Subcritical
public import Erdos563.Shift

/-!
# Solution: Erdős Problem #563 (`F(n, α)`, balanced 2-colourings of `K_n`)

Proves the seventy-one theorems stated in `Challenge.lean`. Each proof applies a backing theorem of the
project to its arguments: theorems with their `_thm` names in `Erdos563/DoubleCount.lean`,
`Erdos563/Structural.lean`, `Erdos563/Propagation.lean`, `Erdos563/Ramsey.lean`, `Erdos563/Table.lean`,
`Erdos563/Symmetric.lean`, `Erdos563/Eight.lean`, `Erdos563/Regimes.lean`, `Erdos563/Variance.lean`,
`Erdos563/Subcritical.lean` and `Erdos563/Shift.lean`,
over the definitions `HasBalancedSubsets`, `F`, `edgeCount`, `BalancedCard` (`Erdos563/Definitions.lean`),
`winLo`, `winHi` (`Erdos563/Propagation.lean`), `subsets`, `adjacentPairs`, `Q`
(`Erdos563/Variance.lean`) and `leafSize`, `minShift`, `leafBound`, `sumBound` (`Erdos563/Shift.lean`).
The statements are the same as in `Challenge.lean`, and
the definitions they mention are those of the files whose text `Challenge.lean` copies.

There is no `sorry`, `admit` or `native_decide` in this file or in anything it imports, and the seventy-one
theorems depend at most on `propext`, `Classical.choice` and `Quot.sound` (`scripts/lean_gate.py` checks
this out of band). `Erdos563/Upstream.lean` proves by `rfl` that `Erdos563Struct.F` and
`Erdos563Struct.HasBalancedSubsets` are the upstream definitions. Nothing here decides `erdos_563`.
-/

@[expose] public section

namespace Erdos563Struct

section DoubleCount

variable {n : ℕ}

open scoped Classical

/-- Proved from `hasBalancedSubsets_iff_card_eq_thm` (`Erdos563/DoubleCount.lean`); the statement is
  that of `Challenge.lean`. -/
theorem hasBalancedSubsets_iff_card_eq {α : ℝ} {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n)) :
    HasBalancedSubsets n m α G ↔ ∀ X : Finset (Fin n), X.card = m → BalancedCard α G X :=
  hasBalancedSubsets_iff_card_eq_thm hm G

end DoubleCount

section Structural

variable {n : ℕ} {α : ℝ}

open scoped Classical

/-- Proved from `F_le_succ_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_le_succ : F n α ≤ n + 1 :=
  F_le_succ_thm

/-- Proved from `two_le_F_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem two_le_F (hn : 1 ≤ n) : 2 ≤ F n α :=
  two_le_F_thm hn

/-- Proved from `three_le_F_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem three_le_F (hn : 2 ≤ n) (hα : 0 ≤ α) : 3 ≤ F n α :=
  three_le_F_thm hn hα

/-- Proved from `F_eq_succ_iff_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_eq_succ_iff :
    F n α = n + 1 ↔ ∀ e : ℕ, e ≤ n.choose 2 →
      (e : ℝ) ≤ α * (n.choose 2 : ℝ) ∨ (1 - α) * (n.choose 2 : ℝ) ≤ (e : ℝ) :=
  F_eq_succ_iff_thm

/-- Proved from `F_eq_succ_iff_odd_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_eq_succ_iff_odd (hn : 2 ≤ n) (hC : n.choose 2 % 2 = 1) :
    F n α = n + 1 ↔ 1 / 2 - 1 / (2 * (n.choose 2 : ℝ)) ≤ α :=
  F_eq_succ_iff_odd_thm hn hC

/-- Proved from `F_eq_succ_iff_even_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_eq_succ_iff_even (hn : 2 ≤ n) (hC : n.choose 2 % 2 = 0) :
    F n α = n + 1 ↔ 1 / 2 ≤ α :=
  F_eq_succ_iff_even_thm hn hC

/-- Proved from `F_half_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_half : F n (1 / 2) = n + 1 :=
  F_half_thm

/-- Proved from `F_eq_zero_of_lt_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_eq_zero_of_lt (hn : 3 ≤ n) (hα0 : 0 ≤ α)
    (hα : α < 1 / (n.choose 2 : ℝ)) : F n α = F n 0 :=
  F_eq_zero_of_lt_thm hn hα0 hα

/-- Proved from `F_mono_alpha_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_mono_alpha {α' : ℝ} (hαα : α ≤ α') : F n α ≤ F n α' :=
  F_mono_alpha_thm hαα

/-- Proved from `F_gt_of_no_integer_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_gt_of_no_integer {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (h : ∀ e : ℕ, ¬ (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ))) :
    m < F n α :=
  F_gt_of_no_integer_thm hm hmn h

/-- Proved from `F_gt_of_constant_of_not_dvd_thm` (`Erdos563/Structural.lean`); the statement is
  that of `Challenge.lean`. -/
theorem F_gt_of_constant_of_not_dvd (m k t : ℕ) (hm : 3 ≤ m) (hmk : m ≤ k) (hkn : k ≤ n)
    (h : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      e = t)
    (hd : ¬ m.choose 2 ∣ t * k.choose 2) : m < F n α :=
  F_gt_of_constant_of_not_dvd_thm m k t hm hmk hkn h hd

/-- Proved from `five_le_F_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem five_le_F (hα : 1 / 3 ≤ α) (hn : 6 ≤ n) : 5 ≤ F n α :=
  five_le_F_thm hα hn

/-- Proved from `six_le_F_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem six_le_F (hα : 2 / 5 ≤ α) (hn : 6 ≤ n) : 6 ≤ F n α :=
  six_le_F_thm hα hn

/-- Proved from `seven_le_F_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem seven_le_F (hα : 7 / 15 ≤ α) (hn : 6 ≤ n) : 7 ≤ F n α :=
  seven_le_F_thm hα hn

/-- Proved from `eight_le_F_thm` (`Erdos563/Structural.lean`); the statement is that of
  `Challenge.lean`. -/
theorem eight_le_F (hα : 10 / 21 ≤ α) (hn : 7 ≤ n) : 8 ≤ F n α :=
  eight_le_F_thm hα hn

end Structural

section Propagation

variable {n : ℕ} {α : ℝ}

open scoped Classical

/-- Proved from `edgeCount_in_propagated_window_thm` (`Erdos563/Propagation.lean`); the statement is
  that of `Challenge.lean`. -/
theorem edgeCount_in_propagated_window (m a b : ℕ) (hm : 3 ≤ m) (G : SimpleGraph (Fin n))
    (_hmn : m ≤ n)
    (h : ∀ W : Finset (Fin n), W.card = m → a ≤ edgeCount G W ∧ edgeCount G W ≤ b) :
    ∀ i : ℕ, m + i ≤ n → ∀ Z : Finset (Fin n), Z.card = m + i →
      winLo m a i ≤ edgeCount G Z ∧ edgeCount G Z ≤ winHi m b i :=
  edgeCount_in_propagated_window_thm m a b hm G _hmn h

/-- Proved from `F_gt_of_window_dead_thm` (`Erdos563/Propagation.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_gt_of_window_dead (m a b j : ℕ) (hm : 3 ≤ m) (hmj : m ≤ j) (hjn : j ≤ n)
    (hdead : winHi m b (j - m) < winLo m a (j - m))
    (hwin : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      a ≤ e ∧ e ≤ b) : m < F n α :=
  F_gt_of_window_dead_thm m a b j hm hmj hjn hdead hwin

/-- Proved from `seven_le_F_of_two_fifths_thm` (`Erdos563/Propagation.lean`); the statement is that
  of `Challenge.lean`. -/
theorem seven_le_F_of_two_fifths (hα : 2 / 5 ≤ α) (hn : 10 ≤ n) : 7 ≤ F n α :=
  seven_le_F_of_two_fifths_thm hα hn

/-- Proved from `eleven_le_F_thm` (`Erdos563/Propagation.lean`); the statement is that of
  `Challenge.lean`. -/
theorem eleven_le_F (hα : 7 / 15 ≤ α) (hn : 14 ≤ n) : 11 ≤ F n α :=
  eleven_le_F_thm hα hn

/-- Proved from `thirteen_le_F_thm` (`Erdos563/Propagation.lean`); the statement is that of
  `Challenge.lean`. -/
theorem thirteen_le_F (hα : 7 / 15 ≤ α) (hn : 22 ≤ n) : 13 ≤ F n α :=
  thirteen_le_F_thm hα hn

/-- Proved from `seventeen_le_F_thm` (`Erdos563/Propagation.lean`); the statement is that of
  `Challenge.lean`. -/
theorem seventeen_le_F (hα : 7 / 15 ≤ α) (hn : 30 ≤ n) : 17 ≤ F n α :=
  seventeen_le_F_thm hα hn

/-- Proved from `twentythree_le_F_thm` (`Erdos563/Propagation.lean`); the statement is that of
  `Challenge.lean`. -/
theorem twentythree_le_F (hα : 10 / 21 ≤ α) (hn : 42 ≤ n) : 23 ≤ F n α :=
  twentythree_le_F_thm hα hn

/-- Proved from `erdos_563_propagation_bounds_thm` (`Erdos563/Propagation.lean`); the statement is
  that of `Challenge.lean`. -/
theorem erdos_563_propagation_bounds :
    (∀ n : ℕ, 10 ≤ n → ∀ α : ℝ, 2 / 5 ≤ α → 7 ≤ F n α) ∧
    (∀ n : ℕ, 14 ≤ n → ∀ α : ℝ, 7 / 15 ≤ α → 11 ≤ F n α) ∧
    (∀ n : ℕ, 22 ≤ n → ∀ α : ℝ, 7 / 15 ≤ α → 13 ≤ F n α) ∧
    (∀ n : ℕ, 30 ≤ n → ∀ α : ℝ, 7 / 15 ≤ α → 17 ≤ F n α) ∧
    (∀ n : ℕ, 42 ≤ n → ∀ α : ℝ, 10 / 21 ≤ α → 23 ≤ F n α) :=
  erdos_563_propagation_bounds_thm

end Propagation

section Ramsey

variable {n : ℕ} {α : ℝ}

open scoped Classical

/-- Proved from `es_aux_thm` (`Erdos563/Ramsey.lean`); the statement is that of `Challenge.lean`. -/
theorem es_aux : ∀ N k l : ℕ, k + l = N → ∀ (V : Type) [DecidableEq V] [Fintype V]
    (G : SimpleGraph V), 1 ≤ k → 1 ≤ l → (k + l - 2).choose (k - 1) ≤ Fintype.card V →
    ∃ X : Finset V, (X.card = k ∧ ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∨
      (X.card = l ∧ ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b) :=
  es_aux_thm

/-- Proved from `four_le_F_ramsey_thm` (`Erdos563/Ramsey.lean`); the statement is that of
  `Challenge.lean`. -/
theorem four_le_F_ramsey (hn : 6 ≤ n) (hα : 0 ≤ α) : 4 ≤ F n α :=
  four_le_F_ramsey_thm hn hα

/-- Proved from `card_lt_pow_of_hasBalancedSubsets_thm` (`Erdos563/Ramsey.lean`); the statement is
  that of `Challenge.lean`. -/
theorem card_lt_pow_of_hasBalancedSubsets (G : SimpleGraph (Fin n)) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) (hα : 0 ≤ α) (hG : HasBalancedSubsets n m α G) : n < 4 ^ (m - 1) :=
  card_lt_pow_of_hasBalancedSubsets_thm G hm hmn hα hG

/-- Proved from `F_gt_log_thm` (`Erdos563/Ramsey.lean`); the statement is that of `Challenge.lean`. -/
theorem F_gt_log (hn : 1 ≤ n) (hα : 0 ≤ α) : Real.log n / Real.log 4 < (F n α : ℝ) :=
  F_gt_log_thm hn hα

/-- Proved from `hasBalancedSubsets_zero_iff_thm` (`Erdos563/Ramsey.lean`); the statement is that of
  `Challenge.lean`. -/
theorem hasBalancedSubsets_zero_iff {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n)) :
    HasBalancedSubsets n m 0 G ↔ ∀ X : Finset (Fin n), X.card = m →
      ¬ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∧ ¬ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b) :=
  hasBalancedSubsets_zero_iff_thm hm G

end Ramsey

section Table

variable {n : ℕ} {α : ℝ}

/-- Proved from `four_le_F_thm` (`Erdos563/Table.lean`); the statement is that of `Challenge.lean`. -/
theorem four_le_F (hα : 1 / 3 ≤ α) (hn : 3 ≤ n) : 4 ≤ F n α :=
  four_le_F_thm hα hn

/-- Proved from `F_eight_bounds_thm` (`Erdos563/Table.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_eight_bounds (hα : 2 / 5 ≤ α) (hα' : α < 7 / 15) : 6 ≤ F 8 α ∧ F 8 α ≤ 7 :=
  F_eight_bounds_thm hα hα'

/-- Proved from `erdos_563_exact_small_values_thm` (`Erdos563/Table.lean`); the statement is that of
  `Challenge.lean`. -/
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
      F 7 α = 8 ∧ F 8 α = 8) :=
  erdos_563_exact_small_values_thm

end Table

section Symmetric

variable {n : ℕ} {α : ℝ}

/-- Proved from `winLo_symmetric_thm` (`Erdos563/Symmetric.lean`); the statement is that of
  `Challenge.lean`. -/
theorem winLo_symmetric (k i : ℕ) (hi : i + 2 ≤ 2 * k + 2) :
    2 * winLo (2 * k + 2) (k * k + k + 1) i + k = (2 * k + 2 + i).choose 2 + i / 2 + 1 :=
  winLo_symmetric_thm k i hi

/-- Proved from `winHi_symmetric_thm` (`Erdos563/Symmetric.lean`); the statement is that of
  `Challenge.lean`. -/
theorem winHi_symmetric (k i : ℕ) (hi : i + 2 ≤ 2 * k + 2) :
    2 * winHi (2 * k + 2) (k * k + 2 * k) i + i / 2 + 1 = (2 * k + 2 + i).choose 2 + k :=
  winHi_symmetric_thm k i hi

/-- Proved from `symmetric_window_alive_thm` (`Erdos563/Symmetric.lean`); the statement is that of
  `Challenge.lean`. -/
theorem symmetric_window_alive (k i : ℕ) (hi : i + 1 ≤ 2 * k) :
    winLo (2 * k + 2) (k * k + k + 1) i ≤ winHi (2 * k + 2) (k * k + 2 * k) i :=
  symmetric_window_alive_thm k i hi

/-- Proved from `symmetric_window_death_thm` (`Erdos563/Symmetric.lean`); the statement is that of
  `Challenge.lean`. -/
theorem symmetric_window_death (k : ℕ) :
    winHi (2 * k + 2) (k * k + 2 * k) (2 * k) + 1 = winLo (2 * k + 2) (k * k + k + 1) (2 * k) :=
  symmetric_window_death_thm k

/-- Proved from `F_ge_of_symmetric_window_thm` (`Erdos563/Symmetric.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_ge_of_symmetric_window (k : ℕ) (hα : (k : ℝ) / (2 * k + 1) ≤ α) (hn : 4 * k + 2 ≤ n) :
    2 * k + 3 ≤ F n α :=
  F_ge_of_symmetric_window_thm k hα hn

/-- Proved from `F_ge_of_floor_thm` (`Erdos563/Symmetric.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_ge_of_floor (hα : α < 1 / 2) (k' : ℕ) (hk' : (k' : ℝ) ≤ (1 - α) / (1 - 2 * α))
    (hn : 4 * k' - 2 ≤ n) : 2 * k' + 1 ≤ F n α :=
  F_ge_of_floor_thm hα k' hk' hn

/-- Proved from `F_ge_of_floor_exact_thm` (`Erdos563/Symmetric.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_ge_of_floor_exact (hα : α < 1 / 2)
    (hn : 4 * Nat.floor ((1 - α) / (1 - 2 * α)) - 2 ≤ n) :
    2 * Nat.floor ((1 - α) / (1 - 2 * α)) + 1 ≤ F n α :=
  F_ge_of_floor_exact_thm hα hn

/-- Proved from `symmetric_window_beats_ramsey_thm` (`Erdos563/Symmetric.lean`); the statement is that of
  `Challenge.lean`. -/
theorem symmetric_window_beats_ramsey (k : ℕ) : Real.log (4 * k + 2) / Real.log 4 < 2 * k + 1 :=
  symmetric_window_beats_ramsey_thm k

/-- Proved from `erdos_563_uniform_window_bound_thm` (`Erdos563/Symmetric.lean`); the statement is that of
  `Challenge.lean`. -/
theorem erdos_563_uniform_window_bound :
    (∀ k : ℕ, winHi (2 * k + 2) (k * k + 2 * k) (2 * k) + 1 = winLo (2 * k + 2) (k * k + k + 1) (2 * k)) ∧
      (∀ (k : ℕ) (i : ℕ), i + 1 ≤ 2 * k →
        winLo (2 * k + 2) (k * k + k + 1) i ≤ winHi (2 * k + 2) (k * k + 2 * k) i) ∧
      (∀ (k : ℕ) (n : ℕ), 4 * k + 2 ≤ n → ∀ α : ℝ, (k : ℝ) / (2 * k + 1) ≤ α → 2 * k + 3 ≤ F n α) ∧
      (∀ n : ℕ, ∀ α : ℝ, α < 1 / 2 → ∀ k' : ℕ, (k' : ℝ) ≤ (1 - α) / (1 - 2 * α) →
        4 * k' - 2 ≤ n → 2 * k' + 1 ≤ F n α) ∧
      (∀ k : ℕ, Real.log (4 * k + 2) / Real.log 4 < 2 * k + 1) :=
  erdos_563_uniform_window_bound_thm

end Symmetric

section Eight

variable {n : ℕ} {α : ℝ}

/-- Proved from `seven_le_F_eight_thm` (`Erdos563/Eight.lean`); the statement is that of `Challenge.lean`. -/
theorem seven_le_F_eight (hα : 2 / 5 ≤ α) : 7 ≤ F 8 α :=
  seven_le_F_eight_thm hα

/-- Proved from `F_eight_seven_of_two_fifths_thm` (`Erdos563/Eight.lean`); the statement is that of
  `Challenge.lean`. -/
theorem F_eight_seven_of_two_fifths (hα : 2 / 5 ≤ α) (hα' : α < 7 / 15) : F 8 α = 7 :=
  F_eight_seven_of_two_fifths_thm hα hα'

/-- Proved from `erdos_563_exact_small_values_complete_thm` (`Erdos563/Eight.lean`); the statement is that of
  `Challenge.lean`. -/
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
      F 7 α = 8 ∧ F 8 α = 8) :=
  erdos_563_exact_small_values_complete_thm

end Eight

section Regimes

open scoped Classical

/-- Proved from `dying_window_odd_thm` (`Erdos563/Regimes.lean`); the statement is that of `Challenge.lean`. -/
theorem dying_window_odd (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ) (hk : 1 ≤ k)
    (hmk : m = 2 * k + 1) (hσ : σ + 1 ≤ k) (hA : 2 * a + σ = m.choose 2) :
    winHi m b (2 * σ + 1) + 1 = winLo m a (2 * σ + 1) :=
  dying_window_odd_thm m a b hm hab k σ hk hmk hσ hA

/-- Proved from `dying_window_even_thm` (`Erdos563/Regimes.lean`); the statement is that of `Challenge.lean`. -/
theorem dying_window_even (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ) (hk : 1 ≤ k)
    (hmk : m = 2 * k + 2) (hσ : σ ≤ k) (hA : 2 * a + σ = m.choose 2) :
    winHi m b (2 * σ + 2) + 1 = winLo m a (2 * σ + 2) :=
  dying_window_even_thm m a b hm hab k σ hk hmk hσ hA

/-- Proved from `subcritical_window_odd_thm` (`Erdos563/Regimes.lean`); the statement is that of `Challenge.lean`. -/
theorem subcritical_window_odd (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ) (hk : 1 ≤ k)
    (hmk : m = 2 * k + 1) (hkσ : k ≤ σ) (hσ : σ + 1 ≤ 2 * k) (hA : 2 * a + σ = m.choose 2) :
    (∀ t : ℕ, 2 * winLo m a (2 * t) + (σ + t) = (m + 2 * t).choose 2 ∧
        2 * winLo m a (2 * t + 1) + (σ + t + 1) = (m + 2 * t + 1).choose 2) ∧
      ∀ i : ℕ, winLo m a i ≤ winHi m b i :=
  subcritical_window_odd_thm m a b hm hab k σ hk hmk hkσ hσ hA

/-- Proved from `subcritical_window_even_thm` (`Erdos563/Regimes.lean`); the statement is that of `Challenge.lean`. -/
theorem subcritical_window_even (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ)
    (hk : 1 ≤ k) (hmk : m = 2 * k + 2) (hkσ : k + 1 ≤ σ) (hσ : σ + 2 ≤ 2 * k + 2)
    (hA : 2 * a + σ = m.choose 2) :
    (2 * winLo m a 1 + σ = (m + 1).choose 2 ∧
      ∀ t : ℕ, 2 * winLo m a (1 + 2 * t) + (σ + t) = (m + 1 + 2 * t).choose 2 ∧
        2 * winLo m a (1 + 2 * t + 1) + (σ + t + 1) = (m + 1 + 2 * t + 1).choose 2) ∧
      ∀ i : ℕ, winLo m a i ≤ winHi m b i :=
  subcritical_window_even_thm m a b hm hab k σ hk hmk hkσ hσ hA

/-- Proved from `supercritical_window_thm` (`Erdos563/Regimes.lean`); the statement is that of `Challenge.lean`. -/
theorem supercritical_window (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (s : ℕ)
    (hσ : (m - 1) + 2 * a + s = m.choose 2) (i : ℕ) :
    (m + i - 1) + 2 * winLo m a i ≤ (m + i).choose 2 ∧ winLo m a i ≤ winHi m b i :=
  supercritical_window_thm m a b hm hab s hσ i

variable {n : ℕ} {α : ℝ}

/-- Proved from `F_gt_of_dichotomy_thm` (`Erdos563/Regimes.lean`); the statement is that of `Challenge.lean`. -/
theorem F_gt_of_dichotomy (m : ℕ) (α : ℝ) (hm : 3 ≤ m)
    (hwin : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      (Nat.floor (α * (m.choose 2 : ℝ))) + 1 ≤ e ∧
        e + (Nat.floor (α * (m.choose 2 : ℝ))) + 2 ≤ m.choose 2 + 1)
    (hσ : 2 * (m.choose 2 - 2 * (Nat.floor (α * (m.choose 2 : ℝ))) - 2) < 2 * (m / 2))
    (hn : m + 2 * (m.choose 2 - 2 * (Nat.floor (α * (m.choose 2 : ℝ))) - 2) + 2 ≤ n) :
    m < F n α :=
  F_gt_of_dichotomy_thm m α hm hwin hσ hn

/-- Proved from `F_ge_of_dichotomy_thm` (`Erdos563/Regimes.lean`); the statement is that of `Challenge.lean`. -/
theorem F_ge_of_dichotomy (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 3 ≤ m)
    (hαC : (1 - 2 * α) * (m.choose 2 : ℝ) ≤ ((m / 2 : ℕ) : ℝ))
    (hn : m + 2 * (m / 2) ≤ n) : m < F n α :=
  F_ge_of_dichotomy_thm m α hα hm hαC hn

end Regimes

section Variance

variable {n : ℕ}

open scoped Classical

/-- Proved from `sum_edgeCount_sq_subsets_thm` (`Erdos563/Variance.lean`); the statement is that of `Challenge.lean`. -/
theorem sum_edgeCount_sq_subsets (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) :
    (∑ X ∈ subsets n j, (edgeCount G X)^2)
      = G.edgeFinset.card * (n - 2).choose (j - 2)
        + (adjacentPairs G).card * (n - 3).choose (j - 3)
        + ((G.edgeFinset.offDiag.card - (adjacentPairs G).card) * (n - 4).choose (j - 4)) :=
  sum_edgeCount_sq_subsets_thm G j hj

/-- Proved from `cauchy_degrees_thm` (`Erdos563/Variance.lean`); the statement is that of `Challenge.lean`. -/
theorem cauchy_degrees (G : SimpleGraph (Fin n)) :
    4 * (G.edgeFinset.card : ℤ) ^ 2 ≤ (n : ℤ) * ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ)
      + 2 * (n : ℤ) * (G.edgeFinset.card : ℤ) :=
  cauchy_degrees_thm G

/-- Proved from `Q_identity_thm` (`Erdos563/Variance.lean`); the statement is that of `Challenge.lean`. -/
theorem Q_identity (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) (hjn : j + 1 ≤ n) :
    (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ)) * Q G j
      = (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
          * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
          * (G.edgeFinset.card : ℤ) * (((n * (n - 1) : ℕ) : ℤ) - 2 * (G.edgeFinset.card : ℤ))
        + ((n.choose j : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ) * (((j - 2 : ℕ) : ℤ))
            * (((n - j : ℕ) : ℤ)) * (((n - 1 : ℕ) : ℤ))
            * (((n : ℕ) : ℤ) * ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ)
                + 2 * ((n : ℕ) : ℤ) * (G.edgeFinset.card : ℤ)
                - 4 * (G.edgeFinset.card : ℤ) ^ 2) :=
  Q_identity_thm G j hj hjn

/-- Proved from `Q_upper_thm` (`Erdos563/Variance.lean`); the statement is that of `Challenge.lean`. -/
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
              + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2 :=
  Q_upper_thm G j hj σj σn hwin hE1 hE2

/-- Proved from `Q_lower_thm` (`Erdos563/Variance.lean`); the statement is that of `Challenge.lean`. -/
theorem Q_lower (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) :
    (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
        * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
        * (G.edgeFinset.card : ℤ) * (((n * (n - 1) : ℕ) : ℤ) - 2 * (G.edgeFinset.card : ℤ))
      ≤ (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ)) * Q G j :=
  Q_lower_thm G j hj

end Variance

section Subcritical

variable {n : ℕ} {α : ℝ}

open scoped Classical

/-- Proved from `C6_inequality_thm` (`Erdos563/Subcritical.lean`); the statement is that of `Challenge.lean`. -/
theorem C6_inequality (m n j σj σn : ℕ) (hm : 10 ≤ m) (hj : j = 10 * m + 1) (hn : 100 * j ≤ n)
    (hσj : 2 * σj ≤ j + m - 3) (hσn : 2 * σn ≤ n + m - 3) :
    2 * (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ))
        * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
            + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ)) ^ 2
      < ((j * (j - 1) : ℕ) : ℤ) * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
          * ((((n * (n - 1) : ℕ) : ℤ)) ^ 2 - 4 * ((σn : ℕ) : ℤ) ^ 2) :=
  C6_inequality_thm m n j σj σn hm hj hn hσj hσn

/-- Proved from `F_gt_of_subcritical_thm` (`Erdos563/Subcritical.lean`); the statement is that of `Challenge.lean`. -/
theorem F_gt_of_subcritical (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 10 ≤ m)
    (hσlo : m / 2 ≤ m.choose 2 - 2 * Nat.floor (α * (m.choose 2 : ℝ)) - 2)
    (hσhi : m.choose 2 - 2 * Nat.floor (α * (m.choose 2 : ℝ)) - 2 + 2 ≤ m)
    (hn : 100 * (10 * m + 1) ≤ n) : m < F n α :=
  F_gt_of_subcritical_thm m α hα hm hσlo hσhi hn

/-- Proved from `F_gt_of_delta_thm` (`Erdos563/Subcritical.lean`); the statement is that of `Challenge.lean`. -/
theorem F_gt_of_delta (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 10 ≤ m)
    (hlo : ((m / 2 + 2 : ℕ) : ℝ) ≤ (1 - 2 * α) * (m.choose 2 : ℝ))
    (hhi : (1 - 2 * α) * (m.choose 2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ))
    (hn : 100 * (10 * m + 1) ≤ n) : m < F n α :=
  F_gt_of_delta_thm m α hα hm hlo hhi hn

/-- Proved from `F_gt_of_floor_two_delta_thm` (`Erdos563/Subcritical.lean`); the statement is that of `Challenge.lean`. -/
theorem F_gt_of_floor_two_delta (α : ℝ) (hα : 0 ≤ α) (hαhalf : α < 1 / 2)
    (m : ℕ) (hm : 10 ≤ m) (hmfloor : m = Nat.floor (2 / (1 - 2 * α)))
    (hn : 100 * (10 * m + 1) ≤ n) : m < F n α :=
  F_gt_of_floor_two_delta_thm α hα hαhalf m hm hmfloor hn

end Subcritical

section ShiftSplit

variable {n : ℕ}

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

open scoped Classical

/-- Proved from `window_shift_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem window_shift {S : Finset (Fin n)} {k a b : ℕ} (hk : 2 ≤ k) {v : Fin n} (hv : v ∈ S)
    (hwin : ∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) :
    (∀ Y ⊆ (S.erase v).filter (fun u => G.Adj v u), Y.card = k - 1 →
        a - (k - 1) ≤ edgeCount G Y ∧ edgeCount G Y ≤ b - (k - 1)) ∧
    ∀ Y ⊆ (S.erase v).filter (fun u => ¬ G.Adj v u), Y.card = k - 1 →
      a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b :=
  window_shift_thm G hk hv hwin

end ShiftSplit

section Shift

variable {n : ℕ}

open scoped Classical

/-- Proved from `card_lt_choose_of_window_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem card_lt_choose_of_window (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {k a b l : ℕ}
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : b + 1 ≤ k.choose 2) (hlk : l ≤ k) (hbl : b < l.choose 2)
    (hwin : ∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) :
    S.card < (k + l - 2).choose (k - 1) :=
  card_lt_choose_of_window_thm G hk ha hb hlk hbl hwin

/-- Proved from `leafSize_choose_two_gt_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem leafSize_choose_two_gt (b : ℕ) : b < (leafSize b).choose 2 :=
  leafSize_choose_two_gt_thm b

/-- Proved from `leafSize_pred_choose_two_le_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem leafSize_pred_choose_two_le (b : ℕ) : ((leafSize b) - 1).choose 2 ≤ b :=
  leafSize_pred_choose_two_le_thm b

/-- Proved from `card_lt_sum_of_window_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem card_lt_sum_of_window :
    ∀ (t k : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a b : ℕ), 1 ≤ a → t + 2 ≤ k →
      k.choose 2 - (k - t).choose 2 + 1 ≤ a → b + 1 ≤ (k - t).choose 2 →
      (∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) →
      S.card < sumBound (k - t) t b :=
  fun t k G S a b ha htk hMa hMb hwin => card_lt_sum_of_window_thm t k G S a b ha htk hMa hMb hwin

/-- Proved from `card_lt_two_pow_of_window_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem card_lt_two_pow_of_window (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k t a b : ℕ)
    (ha : 1 ≤ a) (htk : t + 2 ≤ k) (hMa : k.choose 2 - (k - t).choose 2 + 1 ≤ a)
    (hMb : b + 1 ≤ (k - t).choose 2)
    (hwin : ∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) :
    S.card < 2 ^ (2 * k - t - 2) :=
  card_lt_two_pow_of_window_thm G S k t a b ha htk hMa hMb hwin

/-- Proved from `F_gt_of_shift_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem F_gt_of_shift (m t : ℕ) (α : ℝ) (hα : 0 ≤ α) (htk : t + 2 ≤ m)
    (hC : (1 - α) * (m.choose 2 : ℝ) + 1 ≤ ((m - t).choose 2 : ℝ))
    (hn : 2 ^ (2 * m - t - 2) ≤ n) : m < F n α :=
  F_gt_of_shift_thm m t α hα htk hC hn

/-- Proved from `F_gt_of_sqrt_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem F_gt_of_sqrt (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hαhalf : α < 1 / 2) (hm : 2 ≤ m)
    (hq : Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) + 1 ≤ m)
    (hn : 2 ^ (m + Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) - 1) ≤ n) : m < F n α :=
  F_gt_of_sqrt_thm m α hα hαhalf hm hq hn

/-- Proved from `F_ge_log_sqrt_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem F_ge_log_sqrt (n : ℕ) (α : ℝ) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (hn : (2 : ℝ) ^ (((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α))) ≤ n) :
    Nat.floor (Real.log n / Real.log 2 / (1 + Real.sqrt (1 - α))) ≤ F n α :=
  F_ge_log_sqrt_thm n α hα hαhalf hn

/-- Proved from `F_gt_log_of_alpha_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
theorem F_gt_log_of_alpha (n : ℕ) (α : ℝ) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (hn : (2 : ℝ) ^ (4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α))) ≤ n) :
    Real.log n / Real.log 4 + 1 < (F n α : ℝ) :=
  F_gt_log_of_alpha_thm n α hα hαhalf hn

/-- Proved from `erdos_563_shift_bound_thm` (`Erdos563/Shift.lean`); the statement is that of `Challenge.lean`. -/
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
        Real.log n / Real.log 4 + 1 < (F n α : ℝ) :=
  erdos_563_shift_bound_thm

end Shift

end Erdos563Struct

end
