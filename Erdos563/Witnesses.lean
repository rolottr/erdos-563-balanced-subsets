module

public import Erdos563.Table
public import Erdos563.Ramsey
public import Erdos563.Symmetric
public import Erdos563.Eight
public import Erdos563.Regimes
public import Erdos563.Subcritical

/-!
# Witnesses for Erdős #563: non-vacuity and small values, by `decide`

Every statement of this file is closed by `decide` or `norm_num` over the concrete definitions.
They are the non-vacuity witnesses of the statement check and the hand computations a reader can
compare with `tools/erdos563_finite_values.py`.
-/

@[expose] public section

namespace Erdos563Struct

/-! ### Non-vacuity: the hypotheses of the theorems hold together -/

example : (0 : ℝ) ≤ 1 / 3 ∧ (1 / 3 : ℝ) < 2 / 5 := by norm_num

example : (0 : ℝ) ≤ 2 / 5 ∧ (2 / 5 : ℝ) < 7 / 15 := by norm_num

example : (0 : ℝ) ≤ 7 / 15 ∧ (7 / 15 : ℝ) < 10 / 21 := by norm_num

example : (0 : ℝ) ≤ 10 / 21 ∧ (10 / 21 : ℝ) < 1 / 2 := by norm_num

example : (0 : ℝ) ≤ 1 / 6 ∧ (1 / 6 : ℝ) < 1 / 3 := by norm_num

example : 10 ≤ 42 ∧ 14 ≤ 42 ∧ 22 ≤ 42 ∧ 30 ≤ 42 := by decide

example : ∃ n : ℕ, 42 ≤ n := ⟨42, by decide⟩

/-- The two families of hypotheses of `F_gt_of_window_dead` hold together: an `α` above the
threshold and an `n` above the death size. -/
example : (7 / 15 : ℝ) ≤ 7 / 15 ∧ 30 ≤ 30 := by norm_num

/-! ### Small values of the definitions -/

example : edgeCount (⊤ : SimpleGraph (Fin 5)) (Finset.univ : Finset (Fin 5)) = 10 := by rw [edgeCount_eq_card]; decide

example : edgeCount (⊥ : SimpleGraph (Fin 5)) (Finset.univ : Finset (Fin 5)) = 0 := by rw [edgeCount_eq_card]; decide

example : edgeCount edge3 ({0, 1, 2} : Finset (Fin 3)) = 1 := by rw [edgeCount_eq_card]; decide

example : edgeCount path4 ({0, 1, 2} : Finset (Fin 4)) = 2 := by rw [edgeCount_eq_card]; decide

example : edgeCount path4 ({0, 2, 3} : Finset (Fin 4)) = 1 := by rw [edgeCount_eq_card]; decide

example : edgeCount pentagon ({0, 1, 2} : Finset (Fin 5)) = 2 := by rw [edgeCount_eq_card]; decide

example : edgeCount pentagon ({0, 2, 4} : Finset (Fin 5)) = 1 := by
  rw [edgeCount_eq_card]
  decide

example : edgeCount pentagon ({0, 1, 2, 3} : Finset (Fin 5)) = 3 := by rw [edgeCount_eq_card]; decide

example : edgeCount pentagon (Finset.univ : Finset (Fin 5)) = 5 := by rw [edgeCount_eq_card]; decide

example : edgeCount twoTriangles ({0, 1, 2, 3} : Finset (Fin 6)) = 3 := by rw [edgeCount_eq_card]; decide

example : edgeCount twoTriangles ({1, 2, 4, 5} : Finset (Fin 6)) = 2 := by rw [edgeCount_eq_card]; decide

example : edgeCount twoTriangles (Finset.univ : Finset (Fin 6)) = 6 := by rw [edgeCount_eq_card]; decide

example : edgeCount sevenEdges (Finset.univ : Finset (Fin 6)) = 7 := by rw [edgeCount_eq_card]; decide

example : edgeCount sevenEleven (Finset.univ : Finset (Fin 7)) = 11 := by rw [edgeCount_eq_card]; decide

example : edgeCount bipartite34 (Finset.univ : Finset (Fin 7)) = 12 := by rw [edgeCount_eq_card]; decide

example : edgeCount hepta ({0, 6} : Finset (Fin 7)) = 1 := by rw [edgeCount_eq_card]; decide

example : edgeCount hepta (Finset.univ : Finset (Fin 7)) = 10 := by rw [edgeCount_eq_card]; decide

example : edgeCount eightFourteen (Finset.univ : Finset (Fin 8)) = 14 := by rw [edgeCount_eq_card]; decide

example : edgeCount bipartite44 (Finset.univ : Finset (Fin 8)) = 16 := by rw [edgeCount_eq_card]; decide

example : edgeCount eightTen (Finset.univ : Finset (Fin 8)) = 14 := by rw [edgeCount_eq_card]; decide



/-! ### The propagated windows of the instances, as computed by the recursion -/

/-- Size `6` window `[7, 8]`: at size `9` the window is `[18, 18]`, at size `10` it is empty. -/
example : winLo 6 7 3 = 18 ∧ winHi 6 8 3 = 18 := by decide

example : winLo 6 7 4 = 23 ∧ winHi 6 8 4 = 22 := by decide

/-- Size `10` window `[22, 23]`: at size `13` the window is `[39, 39]`, at size `14` it is empty. -/
example : winLo 10 22 3 = 39 ∧ winHi 10 23 3 = 39 := by decide

example : winLo 10 22 4 = 46 ∧ winHi 10 23 4 = 45 := by decide

/-- Size `12` window `[31, 35]`: at size `21` the window is `[105, 105]`, at size `22` it is empty. -/
example : winLo 12 31 9 = 105 ∧ winHi 12 35 9 = 105 := by decide

example : winLo 12 31 10 = 116 ∧ winHi 12 35 10 = 115 := by decide

/-- Size `16` window `[57, 63]`: at size `17` the window is `[65, 71]`, at size `29` it is
`[203, 203]`, and at size `30` it is empty. -/
example : winLo 16 57 1 = 65 ∧ winHi 16 63 1 = 71 := by decide

example : winLo 16 57 13 = 203 ∧ winHi 16 63 13 = 203 := by decide

example : winLo 16 57 14 = 218 ∧ winHi 16 63 14 = 217 := by decide

/-- Size `22` window `[111, 120]`: at size `41` the window is `[410, 410]`, at size `42` it is empty. -/
example : winLo 22 111 19 = 410 ∧ winHi 22 120 19 = 410 := by decide

example : winLo 22 111 20 = 431 ∧ winHi 22 120 20 = 430 := by decide

/-- The window of size `16` for `α = 7 / 15` exactly: integers `e` with
`(7 / 15) * 120 < e < (8 / 15) * 120` are `57` to `63`. -/
example : (7 / 15 : ℝ) * 120 = 56 ∧ (1 - 7 / 15 : ℝ) * 120 = 64 := by norm_num

/-- The constant-count obstruction is the first level: the window `[3, 3]` of size `4` dies at
size `6` (`binom 4 2 * binom 6 2` is not a multiple of `binom 4 2` times an integer edge count). -/
example : winLo 4 3 2 = 8 ∧ winHi 4 3 2 = 7 := by decide

/-! ### The v0.2.0 additions: the uniform window bound and the last table cell -/

example : (2 / 5 : ℝ) ≤ 7 / 15 ∧ (7 / 15 : ℝ) ≤ 10 / 21 := by norm_num

/-- The hypotheses of `F_ge_of_symmetric_window` hold together (`k = 7`, `α = 7/15`, `n = 30`). -/
example : ∃ (k n : ℕ) (α : ℝ), 1 ≤ k ∧ (k : ℝ) / (2 * k + 1) ≤ α ∧ 4 * k + 2 ≤ n :=
  ⟨7, 30, 7 / 15, by norm_num, by norm_num, by norm_num⟩

/-- The hypotheses of `F_ge_of_floor` hold together (`k' = 8`, `α = 7/15`, `n = 30`). -/
example : ∃ (k' n : ℕ) (α : ℝ), α < 1 / 2 ∧ (k' : ℝ) ≤ (1 - α) / (1 - 2 * α) ∧ 4 * k' - 2 ≤ n :=
  ⟨8, 30, 7 / 15, by norm_num, by norm_num, by norm_num⟩

/-- The hypotheses of `F_ge_of_floor_exact` hold together (`α = 7/15`, `n = 30`): the parameter that
the theorem reads off from `α` is `8`. -/
example : (7 / 15 : ℝ) < 1 / 2 ∧
    Nat.floor ((1 - 7 / 15 : ℝ) / (1 - 2 * (7 / 15 : ℝ))) = 8 ∧ 4 * 8 - 2 ≤ (30 : ℕ) := by
  norm_num

/-- The guard of `symmetric_window_alive` holds at the last non-empty size (`k = 7`, `i = 13`: the
size `16 + 13 = 29`, one below the death size `30`). -/
example : (13 : ℕ) + 1 ≤ 2 * 7 := by decide

/-- The closed form of `winLo_symmetric` at the instance `seventeen_le_F` (`k = 7`, `i = 14`, size `30`). -/
example : 2 * winLo 16 57 14 + 7 = (30 : ℕ).choose 2 + 14 / 2 + 1 := by decide

/-- The closed form of `winHi_symmetric` at the instance `twentythree_le_F` (`k = 10`, `i = 19`, size `41`). -/
example : 2 * winHi 22 120 19 + 19 / 2 + 1 = (41 : ℕ).choose 2 + 10 := by decide

/-- The death of the uniform window at `k = 7` and at `k = 10`, by exactly one. -/
example : winHi 16 63 14 + 1 = winLo 16 57 14 ∧ winHi 22 120 20 + 1 = winLo 22 111 20 := by decide

/-- `α₀ = 7/15` at `k = 7` and `α₀ = 10/21` at `k = 10`: three of the five propagation instances of v0.1.1
(`Erdos563/Propagation.lean`) lie on the uniform family, at `D = 5, 15, 21`; the other two v0.1.1 instances on
it are `three_le_F` and `five_le_F` (`Erdos563/Structural.lean`) at `D = 1, 3`. -/
example : (7 : ℝ) / 15 = (7 : ℝ) / (2 * 7 + 1) ∧ (10 / 21 : ℝ) = (10 : ℝ) / (2 * 10 + 1) := by norm_num

/-- The window `[7, 8]` of size `6` of the last table cell propagates to `[14, 14]` at size `8`. -/
example : winLo 6 7 2 = 14 ∧ winHi 6 8 2 = 14 := by decide

/-! ### The v0.3.0 additions: the three regimes of a window and the constant-`2` bound -/

/-- The instance `seven_le_F_of_two_fifths` of v0.1.1 is a dying window: the window `[7, 8]` at the
size `6` has the width `σ = 1 < ⌊6/2⌋` (`k = 2`), and `dying_window_even` places its death at the
size `6 + 2·1 + 2 = 10`, the value of the `decide` witness above. -/
example : winHi 6 8 4 + 1 = winLo 6 7 4 := by
  have h : (6 : ℕ).choose 2 = 15 := by decide
  exact dying_window_even_thm 6 7 8 (by norm_num) (by norm_num [h]) 2 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [h])

/-- The `2/5`-window `[15, 21]` of the size `9` (`(2/5) · 36 = 14.4`) has the width `6`, inside the
subcritical range `[⌊9/2⌋, 9 − 2] = [4, 7]`: it is still non-empty at the size `100`. -/
example : winLo 9 15 91 ≤ winHi 9 21 91 := by
  have h : (9 : ℕ).choose 2 = 36 := by decide
  exact (subcritical_window_odd_thm 9 15 21 (by norm_num) (by norm_num [h]) 4 6 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [h])).2 91

/-- The hypotheses of `F_ge_of_dichotomy` hold together at the boundary (`m = 6`, `α = 2/5`:
`(1 − 2α) · binom 6 2 = 3 = ⌊6/2⌋`). -/
example : 6 < F 12 (2 / 5) := by
  have h : (6 : ℕ).choose 2 = 15 := by decide
  exact F_ge_of_dichotomy_thm 6 (2 / 5) (by norm_num) (by norm_num) (by norm_num [h]) (by norm_num)

/-- The hypotheses of `F_gt_of_delta` hold together at the top of the subcritical range (`m = 10`,
`α = 2/5`: `(1 − 2α) · binom 10 2 = 9 = m − 1` and `m/2 + 2 = 7 ≤ 9`). -/
example : 10 < F 10100 (2 / 5) := by
  have h : (10 : ℕ).choose 2 = 45 := by decide
  exact F_gt_of_delta_thm 10 (2 / 5) (by norm_num) (by norm_num) (by norm_num [h]) (by norm_num [h])
    (by norm_num)

/-- The hypotheses of `F_gt_of_subcritical` hold together where `2/(1 − 2α)` is not an integer
(`m = 16`, `α = 11/25`: the width of the window of size `16` is `120 − 2·52 − 2 = 14`, with
`16/2 = 8 ≤ 14` and `14 + 2 = 16`). -/
example : 16 < F 16100 (11 / 25) := by
  have h : (16 : ℕ).choose 2 = 120 := by decide
  exact F_gt_of_subcritical_thm 16 (11 / 25) (by norm_num) (by norm_num) (by norm_num [h])
    (by norm_num [h]) (by norm_num)

/-- The constant-`2` corollary where `2/(1 − 2α)` is an integer (`α = 2/5`: `m = ⌊10⌋ = 10`) and
where it is not (`α = 11/25`: `m = ⌊50/3⌋ = 16`). -/
example : 10 < F 10100 (2 / 5) ∧ 16 < F 16100 (11 / 25) := by
  exact ⟨F_gt_of_floor_two_delta_thm (2 / 5) (by norm_num) (by norm_num) 10 (by norm_num)
      (by norm_num) (by norm_num),
    F_gt_of_floor_two_delta_thm (11 / 25) (by norm_num) (by norm_num) 16 (by norm_num)
      (by norm_num) (by norm_num)⟩

/-- The parameter of the constant-`2` corollary against that of the window method of v0.2.0
(`2⌊(1 − α)/(1 − 2α)⌋ + 1`): `10` against `2·3 + 1 = 7` at `α = 2/5`, and `16` against
`2·4 + 1 = 9` at `α = 11/25`. -/
example : Nat.floor ((1 - 2 / 5 : ℝ) / (1 - 2 * (2 / 5 : ℝ))) = 3 ∧
    Nat.floor (2 / (1 - 2 * (2 / 5 : ℝ))) = 10 ∧
    Nat.floor ((1 - 11 / 25 : ℝ) / (1 - 2 * (11 / 25 : ℝ))) = 4 ∧
    Nat.floor (2 / (1 - 2 * (11 / 25 : ℝ))) = 16 := by norm_num

end Erdos563Struct

end
