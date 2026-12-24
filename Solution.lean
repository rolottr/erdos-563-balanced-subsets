module

public import Erdos563.Witnesses

/-!
# Solution: Erdős Problem #563 (`F(n, α)`, balanced 2-colourings of `K_n`)

Proves the forty-four theorems stated in `Challenge.lean`. Each proof applies a backing theorem of the
project to its arguments: theorems with their `_thm` names in `Erdos563/DoubleCount.lean`,
`Erdos563/Structural.lean`, `Erdos563/Propagation.lean`, `Erdos563/Ramsey.lean`, `Erdos563/Table.lean`, `Erdos563/Symmetric.lean` and `Erdos563/Eight.lean`,
over the definitions `HasBalancedSubsets`, `F`, `edgeCount`, `BalancedCard` (`Erdos563/Definitions.lean`)
and `winLo`, `winHi` (`Erdos563/Propagation.lean`). The statements are the same as in `Challenge.lean`, and
the definitions they mention are those of the files whose text `Challenge.lean` copies.

There is no `sorry`, `admit` or `native_decide` in this file or in anything it imports, and the forty-four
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

end Erdos563Struct

end
