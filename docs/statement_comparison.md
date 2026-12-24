# Statement check: the theorems of `Erdos563/` (Erdős #563)

This is the statement record of the proofs, written by the author before the blind reviews of 2026-12-22
and kept as delivered apart from the file paths, the private commit and the status lines. Since the port to
Lean `v4.37.0` the 32 compared theorems are declared with their public names in `Solution.lean` over backing
theorems named `*_thm`; the names below are the public ones. No statement changed. Version 0.2.0 adds
the statements of `Erdos563/Symmetric.lean` and `Erdos563/Eight.lean` (listed at the end); the statements
of v0.1.1 are unchanged.

Statement: the theorems of `Erdos563/{Definitions,DoubleCount,Structural,Propagation,Ramsey,Table}.lean`
of the frozen second version of the proofs. Every one of them is a statement about `Erdos563Struct.F`, a verbatim copy
of the upstream `Erdos563.F`.

Upstream: `Erdos563.HasBalancedSubsets` and `Erdos563.F`,
`FormalConjectures/ErdosProblems/563.lean` of google-deepmind/formal-conjectures. The file is pinned at `6fbb54f24ccc2e64dcfaffc28c58950e377110d2`,
the last commit that touched it; it is byte-identical at `2b2948b71928c7ed08fd6f32622d83f8379fc77b` and
`ca8965d9cc5007600b2d1b0a3f98a18594ad3d96` and on `main` (re-checked on 2026-12-22); sha256 of the file
`55c7079ddffc9d5349aa5aa2d9d73ae2890422fd8ad79aee4e6b0ad9f3d028e3` (verbatim copy:
`upstream/FormalConjectures-ErdosProblems-563.lean.txt`).
The upstream statement of the problem is `Erdos563.erdos_563`: for every `0 ≤ α < 1/2` there is a
`c > 0` with `F n α / log n → c`.

Fidelity: **kernel-checked for the definitions.** The bridge `Erdos563/Upstream.lean`
proves `@Erdos563Struct.HasBalancedSubsets = @Erdos563.HasBalancedSubsets` and
`Erdos563Struct.F = Erdos563.F` by `rfl`, over the two definitions copied word for word from the pinned
upstream file; `scripts/check_statements.py` compares that copy with the vendored file byte for byte.
Before the port, a bridge that also restated the main results with `Erdos563.F` (`*_upstream`) was
checked against the FormalConjectures package itself.
The gate (`scripts/lean_gate.py`, run by `verify.sh`): `RESULT: PASS`, standard axioms only, every one of the
`173` theorems of the proof files, the 2 bridge identities and the 44 public theorems audited
(`erdos_563_exact_small_values` and `F_eight_bounds` included).

**The theorem `erdos_563` itself is not proved and nothing here is a claim about it.** The theorems
are partial results about the same function `F`.

## The statements in Lean, and what they say

Notation: `C(k,2) = k * (k - 1) / 2`; `e(X)` = `edgeCount G X`, the number of edges of the graph
`G` (the red edges of the colouring) with both ends in `X`.

| Lean name | Plain statement |
|---|---|
| `hasBalancedSubsets_iff_card_eq` | For every `m ≥ 2`, `n`, `α`, `G`: every `X` with `|X| ≥ m` satisfies `α C(|X|,2) < e(X) < (1 - α) C(|X|,2)` iff every `X` with `|X| = m` does. |
| `F_eq_succ_iff` | `F n α = n + 1` iff for every natural `e ≤ C(n,2)`: `e ≤ α C(n,2)` or `(1 - α) C(n,2) ≤ e`. |
| `F_eq_succ_iff_odd` / `_even` | For `n ≥ 2` (a hypothesis of both): if `C(n,2)` is odd, `F n α = n + 1` iff `1/2 - 1/(2 C(n,2)) ≤ α`. If `C(n,2)` is even, `F n α = n + 1` iff `1/2 ≤ α`. The bound `n ≥ 2` is necessary for the even form: at `n = 0` and `n = 1`, `C(n,2) = 0` is even and `F n α = n + 1` for every `α`. |
| `F_half` | `F n (1/2) = n + 1`. |
| `F_eq_zero_of_lt` | For `3 ≤ n`, `0 ≤ α`, `α < 1 / C(n,2)`: `F n α = F n 0`. |
| `F_mono_alpha` | `α ≤ α'` implies `F n α ≤ F n α'`. |
| `F_gt_of_no_integer` | For `2 ≤ m ≤ n`: if no integer `e` satisfies `α C(m,2) < e < (1 - α) C(m,2)` then `m < F n α`. |
| `F_gt_of_constant_of_not_dvd` | For `3 ≤ m ≤ k ≤ n`: if every integer in the window of size `m` is `t`, and `C(m,2)` does not divide `t * C(k,2)`, then `m < F n α`. |
| `edgeCount_in_propagated_window` | If every set of `m ≥ 3` vertices has between `a` and `b` edges (`m ≤ n`), then every set of `m + i` vertices has between `winLo m a i` and `winHi m b i` edges. |
| `F_gt_of_window_dead` | With `3 ≤ m ≤ j ≤ n`: if `winHi m b (j - m) < winLo m a (j - m)` and every integer of the window of size `m` lies in `[a, b]`, then `m < F n α`. |
| `erdos_563_propagation_bounds` | For every `α ≥ 2/5` and `n ≥ 10`: `7 ≤ F n α`. For every `α ≥ 7/15` and `n ≥ 14`: `11 ≤ F n α`; `n ≥ 22`: `13 ≤ F n α`; `n ≥ 30`: `17 ≤ F n α`. For every `α ≥ 10/21` and `n ≥ 42`: `23 ≤ F n α`. |
| `erdos_563_exact_small_values` | All thirty cells of the `n ≤ 8` table. For `0 ≤ α < 1/3`: `F 3 α = F 4 α = F 5 α = 3`, `F 6 α = F 7 α = F 8 α = 4`. For `1/3 ≤ α < 2/5`: `F 3 α = F 4 α = F 5 α = 4`, `F 6 α = F 7 α = F 8 α = 5`. For `2/5 ≤ α < 7/15`: `F 3 α = F 4 α = F 5 α = 4`, `F 6 α = F 7 α = 6`, `6 ≤ F 8 α ≤ 7`. For `7/15 ≤ α < 10/21`: `F 3 α = F 4 α = F 5 α = 4`, `F 6 α = F 7 α = F 8 α = 7`. For `10/21 ≤ α < 1/2`: `F 3 α = F 4 α = F 5 α = 4`, `F 6 α = 7`, `F 7 α = F 8 α = 8`. |
| `F_eight_bounds` | For `2/5 ≤ α < 7/15`: `6 ≤ F 8 α` and `F 8 α ≤ 7`. The one cell of the table that is not an exact value; it is a conjunct of `erdos_563_exact_small_values` and is audited on its own. |
| `four_le_F_ramsey` | For `6 ≤ n`, `0 ≤ α`: `4 ≤ F n α` (every 2-colouring of `K_6` has a monochromatic triangle). |
| `F_gt_log` | For `1 ≤ n`, `0 ≤ α`: `log n / log 4 < F n α`. |

## Witnesses (`Erdos563/Witnesses.lean`)

- Non-vacuity: the thresholds of the propagation bounds are real numbers (`norm_num`), the size
  bounds are naturals (`decide`); every hypothesis of every theorem holds for concrete values.
- Small values of the definitions by `decide`: `edgeCount (⊤ : SimpleGraph (Fin 5)) univ = 10`,
  `edgeCount (⊥) univ = 0`; hand computations for the colourings of `Table.lean` (for example the
  pentagon has `2` edges in `{0,1,2}`, `1` in `{0,2,4}`, `3` in `{0,1,2,3}`, `5` in all).
- The propagated windows of the five instances as numbers (`winLo 16 57 14 = 218`,
  `winHi 16 63 14 = 217`, and the values at the sizes before the death), so a reader can recompute
  the death by hand from the recursion.
- The upper bounds of `Table.lean` are explicit colourings whose windows are checked by `decide`
  over the `m`-subsets (`*_window` lemmas); the check script `tools/erdos563_finite_values.py`
  recomputes the same windows independently (`LEAN_WITNESSES`, `WITNESS_LEAN`).

The hypotheses are satisfiable, so the theorems are not vacuous.

## Back-translation (by the author; **not blind**)

The table above is the author's own back-translation. A blind review of the first version did an
independent back-translation of the same Lean files, found no soundness defect, and asked for three
corrections (the coverage of `erdos_563_exact_small_values`, the novelty wording, the `n ≥ 2` guard
in the prose); they were made before this version was frozen. On this version a proof-blind statement
check and a blind adversarial review were then made (`docs/reviews/`): the verdicts are match /
non-vacuous, and no objection found.

## What would make them trivially true

- `F n α = n + 1` is the vacuous value of `F` (no set has more than `n` vertices, so every
  colouring is balanced at threshold `n + 1`). The jump theorem describes exactly when this
  vacuous value occurs; it is not a trivial statement.
- The propagation bounds and the lower bounds `4 ≤ F`, `5 ≤ F`, … hold trivially for `α ≥ 1/2`,
  where `F n α = n + 1` whenever `n + 1` exceeds the bound. They are of interest for `α < 1/2`.
- The exact values are not trivial: each upper bound is an explicit colouring.
- If no finite `m` ever worked, `F` would be `0` (`sInf ∅ = 0`) and every lower bound would be
  vacuous. This cannot happen: `F n α ≤ n + 1` always (`F_le_succ`).

## Classical comparison for the lower bounds (not a Lean statement)

`erdos_563_propagation_bounds` and the obstructions above are finite lower bounds at concrete
`(n, α)`. No theorem here says how `F` depends on `α` in general. The classical graph discrepancy
results (Erdős–Spencer 1971, *Imbalances in k-colorations*; Erdős–Goldberg–Pach–Spencer 1988,
*Cutting a graph into two dissimilar halves*) give, with an unspecified constant,
`F(n, α) = Ω((1-2α)^{-2})` once `n` is large enough relative to `(1-2α)^{-2}`: asymptotically
stronger in `α` than the propagation instances. That result is not formalised here and was not
checked here; the references are in `prior_work_563.md`.

## Differences from the catalogue text

- The catalogue asks whether `F(n, α) ~ c_α log n`. Nothing here touches that question. The
  results are structural facts, explicit lower bounds, and exact values for `n ≤ 8`.
- The search verifies that the Paley graph on `17` vertices has `1` to `5` edges in every `4`-set,
  so `F(17, α) = 4` for `α < 1/6`; this is **not** formalised (the kernel evaluation of the `2380`
  four-sets exceeded the memory rail of the compute host).
- The catalogue states `0 ≤ α < 1/2`. The theorems about the jump and the lower bounds are stated
  for all real `α`; they say something new only on `[0, 1/2)`.
- The catalogue says "more than `α binom |X| 2` edges of each colour"; upstream reads it as two
  strict inequalities `α C < e` and `e < (1 - α) C` on the number `e` of red edges. The theorems
  use the upstream reading.
- The page's comments note that `α = 1/2` is impossible; `F_half` makes this precise
  (`F n (1/2) = n + 1`).

## Verdict

The definitions are the upstream definitions (kernel-checked). The statements say what they are
described to say above, by the author's own back-translation and independently by the blind reviews of
2026-12-22 (`docs/reviews/`).

## The statements added in version 0.2.0 (`Erdos563/Symmetric.lean`, `Erdos563/Eight.lean`)

Same notation. `D = 2k + 1`, `α₀ = k/(2k + 1) = (D - 1)/(2D)`, `a = k² + k + 1`, `b = k² + 2k` (the `α₀`-window of
size `D + 1` is `[a, b]`).

| Lean name | Plain statement |
|---|---|
| `winLo_symmetric` | for `i ≤ 2k`: `2 · winLo (2k+2) a i + k = C(2k + 2 + i, 2) + i/2 + 1` |
| `winHi_symmetric` | for `i ≤ 2k`: `2 · winHi (2k+2) b i + i/2 + 1 = C(2k + 2 + i, 2) + k` |
| `symmetric_window_alive` | for `i ≤ 2k - 1`: `winLo (2k+2) a i ≤ winHi (2k+2) b i` |
| `symmetric_window_death` | `winHi (2k+2) b (2k) + 1 = winLo (2k+2) a (2k)`: empty at the size `4k + 2 = 2D`, by one |
| `F_ge_of_symmetric_window` | for `n ≥ 4k + 2` and `α ≥ k/(2k+1)`: `2k + 3 ≤ F n α` |
| `F_ge_of_floor` | for `α < 1/2`, `k' ≤ (1 - α)/(1 - 2α)` and `n ≥ 4k' - 2`: `2k' + 1 ≤ F n α` |
| `F_ge_of_floor_exact` | for `α < 1/2` and `n ≥ 4⌊(1 - α)/(1 - 2α)⌋ - 2`: `2⌊(1 - α)/(1 - 2α)⌋ + 1 ≤ F n α` |
| `symmetric_window_beats_ramsey` | `log(4k + 2) / log 4 < 2k + 1` |
| `erdos_563_uniform_window_bound` | the five facts above in one conjunction |
| `seven_le_F_eight` | for `α ≥ 2/5`: `7 ≤ F 8 α` |
| `F_eight_seven_of_two_fifths` | for `2/5 ≤ α < 7/15`: `F 8 α = 7` |
| `erdos_563_exact_small_values_complete` | the thirty cells of the table, all exact |

Non-vacuity: `Witnesses.lean` holds the joint satisfiability of the hypotheses (`k = 7`, `α = 7/15`, `n = 30`;
`k' = 8`) and `decide`-checked values of the closed forms at the instances `D = 15, 21` of v0.1.1.
