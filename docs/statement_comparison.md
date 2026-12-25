# Statement check: the theorems of `Erdos563/` (Erdős #563)

This is the statement record of the proofs, written by the author before the blind reviews of 2026-12-22
and kept as delivered apart from the file paths, the private commit and the status lines. Since the port to
Lean `v4.37.0` the 32 compared theorems are declared with their public names in `Solution.lean` over backing
theorems named `*_thm`; the names below are the public ones. No statement changed. Version 0.2.0 adds
the statements of `Erdos563/Symmetric.lean` and `Erdos563/Eight.lean` (listed at the end); the statements
of v0.1.1 are unchanged. Version 0.3.0 adds the statements of `Erdos563/Regimes.lean`, `Erdos563/Variance.lean`
and `Erdos563/Subcritical.lean`; version 0.4.0 adds the statements of `Erdos563/Shift.lean` and its four
 definitions (listed last); the statements of v0.1.1, v0.2.0 and v0.3.0 are unchanged.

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
`269` theorems of the proof files, the 2 bridge identities and the 71 public theorems audited
(`erdos_563_exact_small_values` and `F_eight_bounds` included); 342 declarations in all.

**The theorem `erdos_563` itself is not proved and nothing here is a claim about it.** The theorems
are partial results about the same function `F`.

Review status by version: the statements of v0.1.1, of the v0.2.0 additions, of the v0.3.0 additions and of the
v0.4.0 additions were checked by independent blind statement checks (2026-12-22, 2026-12-24 and two on 2026-12-25);
the back-translation below is the author's own, and the v0.3.0 statements were checked blind afterwards: the
statement check of 2026-12-25 found all sixty statements and nine definitions of that version identical in the
three places and non-vacuous, and asked for the corrections of the docstrings and of this record that were made
in v0.3.0 (`docs/v030_changes.md`). The statement check of the v0.4.0 additions (2026-12-25) found all 71
statements and 13 definitions identical in the three places, faithful to the upstream definitions and non-vacuous
(`docs/v040_changes.md`).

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

## The statements added in version 0.3.0 (`Erdos563/Regimes.lean`, `Erdos563/Variance.lean`, `Erdos563/Subcritical.lean`)

Same notation. A *symmetric window* at the size `m` is an interval `[a, b]` of integers with `a + b = C(m,2)`; its
width is `σ = b − a`; `winLo m a i` and `winHi m b i` are its propagated ends at the size `m + i` (the window is
empty there when `winHi < winLo`). In the second block `G` is a graph on `Fin n` (its edges are red), `E` is its
number of edges, `deg(v)` the degree of `v`, `e(X) = edgeCount G X`, `subsets n j` is the finset of `j`-subsets of
`Fin n`, `adjacentPairs G` is the finset of ordered pairs of distinct edges of `G` that share a vertex, and
`Q G j = ∑ X ∈ subsets n j, (n(n − 1) e(X) − j(j − 1) E)²`. Subtraction in `ℕ` is truncated.

| Lean name | Plain statement |
|---|---|
| `dying_window_odd` | For `3 ≤ m`, `a + b = C(m,2)`, `1 ≤ k`, `m = 2k + 1`, `σ + 1 ≤ k` (that is, `σ < ⌊m/2⌋`), `2a + σ = C(m,2)`: `winHi m b (2σ + 1) + 1 = winLo m a (2σ + 1)`: the window is empty at the size `m + 2σ + 1`, by exactly one. |
| `dying_window_even` | The same for `m = 2k + 2` with `σ ≤ k`, at the size `m + 2σ + 2`. |
| `subcritical_window_odd` | For `3 ≤ m`, `a + b = C(m,2)`, `1 ≤ k`, `m = 2k + 1`, `k ≤ σ`, `σ + 1 ≤ 2k` (that is, `⌊m/2⌋ ≤ σ ≤ m − 2`), `2a + σ = C(m,2)`: for every `t`, `2 · winLo m a (2t) + (σ + t) = C(m + 2t, 2)` and `2 · winLo m a (2t + 1) + (σ + t + 1) = C(m + 2t + 1, 2)` (the width gains one at every odd step); and `winLo m a i ≤ winHi m b i` for every `i`: non-empty at every size. |
| `subcritical_window_even` | For `3 ≤ m`, `a + b = C(m,2)`, `1 ≤ k`, `m = 2k + 2`, `k + 1 ≤ σ`, `σ + 2 ≤ 2k + 2` (that is, `⌊m/2⌋ ≤ σ ≤ m − 2`), `2a + σ = C(m,2)`: `2 · winLo m a 1 + σ = C(m + 1, 2)`; for every `t`, `2 · winLo m a (1 + 2t) + (σ + t) = C(m + 1 + 2t, 2)` and `2 · winLo m a (1 + 2t + 1) + (σ + t + 1) = C(m + 1 + 2t + 1, 2)`; and `winLo m a i ≤ winHi m b i` for every `i`. |
| `supercritical_window` | For `3 ≤ m`, `a + b = C(m,2)` and `(m − 1) + 2a + s = C(m,2)` (the width is `σ = m − 1 + s ≥ m − 1`), for every `i`: `(m + i − 1) + 2 · winLo m a i ≤ C(m + i, 2)` and `winLo m a i ≤ winHi m b i`: non-empty at every size, with width at least `m + i − 1`. |
| `F_gt_of_dichotomy` | For `3 ≤ m`: if every natural `e` with `α C(m,2) < e < (1 − α) C(m,2)` satisfies `f + 1 ≤ e` and `e + f + 2 ≤ C(m,2) + 1`, where `f = ⌊α C(m,2)⌋`, and `2(C(m,2) − 2f − 2) < 2⌊m/2⌋`, then `m + 2(C(m,2) − 2f − 2) + 2 ≤ n` implies `m < F n α`. For `0 ≤ α` the hypothesis on the integers is `window_of_alpha`. |
| `F_ge_of_dichotomy` | For `0 ≤ α`, `3 ≤ m`: if `(1 − 2α) C(m,2) ≤ ⌊m/2⌋` and `n ≥ m + 2⌊m/2⌋`, then `m < F n α`. |
| `sum_edgeCount_sq_subsets` | For `j ≥ 4`: `∑_{X ∈ subsets n j} e(X)² = E · C(n − 2, j − 2) + |adjacentPairs G| · C(n − 3, j − 3) + (|offDiag| − |adjacentPairs G|) · C(n − 4, j − 4)`, where `offDiag` is the finset of ordered pairs of distinct edges of `G`. |
| `cauchy_degrees` | `4E² ≤ n · ∑_v deg(v)(deg(v) − 1) + 2nE`. |
| `Q_identity` | For `4 ≤ j` and `j + 1 ≤ n`: `(n − 2)(n − 3) · Q G j = n(n − 1) C(n − 2, j − 2) (n − j)(n − j − 1) E (n(n − 1) − 2E) + C(n, j) j(j − 1)(j − 2)(n − j)(n − 1) (n ∑_v deg(v)(deg(v) − 1) + 2nE − 4E²)`. |
| `Q_upper` | For `4 ≤ j`: if every `X ∈ subsets n j` satisfies `2 e(X) ≤ C(j,2) + σj` and `C(j,2) ≤ 2 e(X) + σj`, and `2E ≤ C(n,2) + σn`, `C(n,2) ≤ 2E + σn`, then `4 j(j − 1) Q G j ≤ n(n − 1) C(n − 2, j − 2) (n(n − 1) σj + j(j − 1) σn)²`. |
| `Q_lower` | For `4 ≤ j`: `n(n − 1) C(n − 2, j − 2) (n − j)(n − j − 1) E (n(n − 1) − 2E) ≤ (n − 2)(n − 3) Q G j`. |
| `C6_inequality` | For `10 ≤ m`, `j = 10m + 1`, `100j ≤ n`, `2σj ≤ j + m − 3`, `2σn ≤ n + m − 3`: `2(n − 2)(n − 3)(n(n − 1) σj + j(j − 1) σn)² < j(j − 1)(n − j)(n − j − 1)(n²(n − 1)² − 4σn²)`. An inequality between integers; no graph occurs in it. |
| `F_gt_of_subcritical` | For `0 ≤ α`, `10 ≤ m`: if `⌊m/2⌋ ≤ σ ≤ m − 2`, where `σ = C(m,2) − 2⌊α C(m,2)⌋ − 2` is the width of the `α`-window of size `m`, and `n ≥ 100(10m + 1)`, then `m < F n α`. |
| `F_gt_of_delta` | For `0 ≤ α`, `10 ≤ m`: if `⌊m/2⌋ + 2 ≤ (1 − 2α) C(m,2) ≤ m − 1` and `n ≥ 100(10m + 1)`, then `m < F n α`. |
| `F_gt_of_floor_two_delta` | For `0 ≤ α < 1/2`, `10 ≤ m`, `m = ⌊2/(1 − 2α)⌋` and `n ≥ 100(10m + 1)`: `m < F n α`. |

Boundary cases and what would make them trivially true:

- **The three ranges are exhaustive and exclusive.** `dying_window_odd` needs `σ ≤ k − 1`, `subcritical_window_odd`
  `k ≤ σ ≤ 2k − 1` (`hσ : σ + 1 ≤ 2 * k`) and `supercritical_window` `σ ≥ m − 1 = 2k`; at `m = 2k + 1` these are
  `σ < k`, `k ≤ σ ≤ 2k − 1` and `σ ≥ 2k`: every width. The even statements agree: `σ ≤ k`, `k + 1 ≤ σ ≤ 2k`, `σ ≥ 2k + 1`.
- **"At no earlier size"** is not in the two compared death theorems: they state the emptiness at the size
  `m + 2σ + 1` or `m + 2σ + 2` only. That the window is non-empty at every earlier size is the auxiliary theorem
  `dying_from_odd` (the width `σ − t` at the sizes `m + 2t`), which is audited by the gate but not compared.
- **`F_gt_of_dichotomy` is stated for every real `α`** with its window hypothesis made explicit. For `α < 0` the
  `α`-window contains `0`, `Nat.floor (α C(m,2)) = 0`, and the hypothesis `1 ≤ e` fails for `e = 0`: the theorem is
  vacuous there. For `α ≥ 1/2` the window is empty, the truncated width is `0`, and the conclusion is the true
  `m < n + 1`. It says something new for `0 ≤ α < 1/2`. **`F_ge_of_dichotomy`** has `0 ≤ α` as a hypothesis; for
  `α ≥ 1/2` its conclusion is again the trivial `m < n + 1`. Its condition is `(1 − 2α)(m − 1) ≤ 1` for even `m`
  and `(1 − 2α) m ≤ 1` for odd `m`: it gives `m < F n α` at least throughout `m ≤ 1/(1 − 2α)`, and for even `m`
  throughout `m ≤ 1 + 1/(1 − 2α)`; it does not cover an odd `m` with `1/(1 − 2α) < m ≤ 1 + 1/(1 − 2α)` (for
  `α = 7/18` and `m = 5`, `(1 − 2α) C(5,2) = 20/9 > 2 = ⌊5/2⌋`).
- **The second-moment statements** are stated with truncated subtraction and with binomial coefficients that vanish
  when the lower argument exceeds the upper one; for `j > n` both sides of `sum_edgeCount_sq_subsets` and `Q_lower`
  are `0` and `Q_upper` has an empty hypothesis on the `j`-subsets but is still true (its proof does not use `j ≤ n`).
  Their content is for `4 ≤ j ≤ n`. `Q_identity` is stated for `j + 1 ≤ n`; at `j = n` both of its terms vanish
  as well (each carries the factor `n − j`), but the statement is not made there.
- **`F_gt_of_subcritical` and `F_gt_of_delta` for `α ≥ 1/2`:** the hypotheses `⌊m/2⌋ ≤ σ` (with `m ≥ 10`) and
  `⌊m/2⌋ + 2 ≤ (1 − 2α) C(m,2)` fail there, since the window is empty (`σ = 0`) and `(1 − 2α) C(m,2) ≤ 0`. Their
  content is for `0 ≤ α < 1/2`. The lower bounds are not trivial: `F n α` is a number below `n + 1` on that range
  at these sizes (for example `F(8, 2/5) = 7` by `erdos_563_exact_small_values_complete`).
- **`F_gt_of_delta` covers slightly less than the subcritical range:** with `σ = C(m,2) − 2⌊α C(m,2)⌋ − 2` one has
  `(1 − 2α) C(m,2) − 2 ≤ σ < (1 − 2α) C(m,2)`, so `⌊m/2⌋ + 2 ≤ (1 − 2α) C(m,2) ≤ m − 1` implies `m/2 ≤ σ ≤ m − 2`
  (`subcritical_of_delta`, auxiliary). No theorem states `m < F n α` for every `m` with `(1 − 2α) C(m,2) ≤ m − 1`
  at once: between the dying range and the range of `F_gt_of_delta` there is a strip of widths that neither
  covers. The corollary `F_gt_of_floor_two_delta` is stated for the single largest `m` of the family,
  `m = ⌊2/(1 − 2α)⌋`, where `delta_window_of_floor` (auxiliary) proves that `m` lies in the range of
  `F_gt_of_delta`; the smaller `m` follow from it because `F n α` is one number.
- **No colouring is constructed.** The five new lower bounds on `F` are obstructions: they say that no colouring
  of `K_n` is balanced at the threshold `m`.

Non-vacuity (`Erdos563/Witnesses.lean`): `dying_window_even` at the v0.1.1 instance (`m = 6`, `[7, 8]`, `σ = 1`,
death at the size `10`, the value of an older `decide` witness); `subcritical_window_odd` at the `2/5`-window
`[15, 21]` of the size `9` (`k = 4`, `σ = 6`), non-empty at the size `100`; `F_ge_of_dichotomy` at its boundary
(`6 < F 12 (2/5)`, where `(1 − 4/5) · 15 = 3 = ⌊6/2⌋`); `F_gt_of_delta` at the top of its range
(`10 < F 10100 (2/5)`, where `(1 − 4/5) · 45 = 9 = m − 1`); `F_gt_of_subcritical` and `F_gt_of_floor_two_delta`
where `2/(1 − 2α)` is and is not an integer (`10 < F 10100 (2/5)`, `16 < F 16100 (11/25)`); and the parameters of
the constant-`2` corollary against those of v0.2.0 (`10` against `7` at `α = 2/5`, `16` against `9` at
`α = 11/25`). The statements without hypotheses on `α` and `m` (`sum_edgeCount_sq_subsets` for `j ≥ 4`,
`cauchy_degrees`, `Q_identity` for `4 ≤ j ≤ n − 1`, `Q_lower`, `Q_upper` under its window hypothesis) hold for every
graph; the exact check program `tools/erdos563_regimes_variance.py` evaluates them on every graph on `n ≤ 5`
vertices and on seeded random graphs on `n ≤ 11`.

**Back-translation by the author; blind-checked afterwards.** The table above is the author's own reading of the
Lean statements of v0.3.0. An independent proof-blind back-translation of the same statements was made on
2026-12-25 by a statement check of another model family (verdict: match, non-vacuous, all sixty statements); its
findings on the docstrings and on this record were corrected in v0.3.0 (`docs/v030_changes.md`).

## The statements added in version 0.4.0 (`Erdos563/Shift.lean`)

Same notation. A *window* `[a, b]` *at size k on the vertex set `S`* is the property that every `k`-subset `Y ⊆ S` has
`a ≤ e(Y) ≤ b`; `N(v)` is the neighbourhood of `v` in `G`. The four definitions of the file are
`leafSize b = (⌊√(8b + 1)⌋ + 3)/2`, `minShift k r = r·k + r(r − 1)/2`, `leafBound k b = C(k + leafSize b − 2, k − 1)` and
`sumBound k t b = ∑_{r=0}^{t} C(t, r)·leafBound k (b − minShift k r)`. Subtraction is truncated in `ℕ`; in the
statements about `F` the binomial coefficients are read as real numbers.

| Lean name | Plain statement |
|---|---|
| `window_shift` | For `2 ≤ k`, `S`, `v ∈ S`: if every `k`-subset `Y ⊆ S` has `a ≤ e(Y) ≤ b`, then every `(k − 1)`-subset `Y` of `S ∖ {v}` inside `N(v)` has `a − (k − 1) ≤ e(Y) ≤ b − (k − 1)`, and every `(k − 1)`-subset `Y` of `S ∖ {v}` outside `N(v)` has `a ≤ e(Y) ≤ b`. |
| `card_lt_choose_of_window` | For `1 ≤ k`, `1 ≤ a`, `b + 1 ≤ C(k,2)`, `l ≤ k`, `b < C(l,2)`: if every `k`-subset of `S` has `a ≤ e(Y) ≤ b`, then `|S| < C(k + l − 2, k − 1)`. |
| `leafSize_choose_two_gt` | For every `b`: `b < C(leafSize b, 2)`. |
| `leafSize_pred_choose_two_le` | For every `b`: `C(leafSize b − 1, 2) ≤ b`. |
| `card_lt_sum_of_window` | For `1 ≤ a`, `t + 2 ≤ k`, `C(k,2) − C(k − t,2) + 1 ≤ a`, `b + 1 ≤ C(k − t,2)`: if every `k`-subset of `S` has `a ≤ e(Y) ≤ b`, then `|S| < sumBound (k − t) t b`. |
| `card_lt_two_pow_of_window` | Under the same hypotheses: `|S| < 2^(2k − t − 2)`. |
| `F_gt_of_shift` | For `0 ≤ α`, `t + 2 ≤ m`, `(1 − α)·C(m,2) + 1 ≤ C(m − t,2)` and `2^(2m − t − 2) ≤ n`: `m < F n α`. |
| `F_gt_of_sqrt` | For `0 ≤ α`, `α < 1/2`, `2 ≤ m`, `⌈√(1 − α)·m⌉ + 1 ≤ m` and `2^(m + ⌈√(1 − α)·m⌉ − 1) ≤ n`: `m < F n α`. |
| `F_ge_log_sqrt` | For `0 < α`, `α < 1/2` and `2^((⌈4/α⌉ + 1)·(1 + √(1 − α))) ≤ n`: `⌊(log n / log 2) / (1 + √(1 − α))⌋ ≤ F n α`. |
| `F_gt_log_of_alpha` | For `0 < α`, `α < 1/2` and `2^(4(1 + √(1 − α))/(1 − √(1 − α))) ≤ n`: `log n / log 4 + 1 < F n α`. |
| `erdos_563_shift_bound` | The power bound on vertex sets and the four bounds on `F` in one conjunction, quantifier for quantifier. |

Boundary cases and what would make them trivially true:

- **The definitions.** `leafSize b` is the least `l` with `C(l,2) > b` (the two `leafSize` statements), so
  `leafSize b ≥ 2`: `leafSize b − 1` and `k + leafSize b − 2` do not truncate, and `leafBound k b ≥ k ≥ 1` for `k ≥ 1`.
  `r(r − 1)` is even, so the division in `minShift` is exact; `minShift k (r + 1) = minShift k r + (k + r)`.
- **`card_lt_choose_of_window`** forces `l ≥ 2` and `k ≥ 2`, and `C(k + l − 2, k − 1) ≥ k`. It is an asymmetric
  Erdős–Szekeres bound: an `l`-clique gives a `k`-set with too many edges, an independent `k`-set one with too few.
- **`card_lt_sum_of_window`.** `1 ≤ a` follows from the shift hypothesis. For a nonempty window `b − minShift (k − t) r`
  does not truncate, because `minShift (k − t) r ≤ minShift (k − t) t = C(k,2) − C(k − t,2) < a ≤ b`; if the window is
  empty (`b < a`), the truncated term only makes the bound larger, and then `|S| < k` anyway. The bound is below the
  Erdős–Szekeres bound `4^(k − 1)` as soon as `t ≥ 1`.
- **`F_gt_of_shift` and `F_gt_of_sqrt` are stated for `0 ≤ α` and are vacuous at `α = 0`**: `C(m,2) + 1 ≤ C(m − t,2)`
  and `⌈m⌉ + 1 ≤ m` are impossible there. This is as it must be: `α = 0` is the Ramsey case, where the method gives
  nothing beyond Erdős–Szekeres. For `α ≥ 1/2` the conclusion is the trivial `m < n + 1`. No subtraction truncates
  (`2m − t − 2 ≥ m ≥ 2` in the first, `m + q − 1 ≥ 3` in the second).
- **`F_ge_log_sqrt` and `F_gt_log_of_alpha` require `0 < α < 1/2`.** In the first, `/` associates to the left,
  `(log n / log 2) / (1 + √(1 − α))`; `⌈4/α⌉ + 1 ≥ 10`, so the argument of `Nat.floor` is at least `10`. In the
  second the denominator `1 − √(1 − α)` is positive.
- **No colouring is constructed.** All of them are obstructions.

Non-vacuity: `Erdos563/Witnesses.lean` is unchanged from v0.3.0, so there are no new `decide` witnesses; the
instances are checked by the exact check program `tools/erdos563_shift_recursion.py` and were confirmed by the blind
reviews. On the pentagon (`C_5`, every 3-set has `1` or `2` edges): `window_shift` and `card_lt_choose_of_window` at
`k = 3`, `[a, b] = [1, 2]`, `l = 3` (`5 < 6`); on the same graph at `k = 5`, `t = 1`, `[a, b] = [5, 5]`:
`5 < sumBound 4 1 5 = 30 < 2^7 = 128`. At `α = 2/5`: `F_gt_of_shift` at `m = 6`, `t = 1`, `n = 512`
(`(3/5)·15 + 1 = 10 = C(5,2)`, `2^9 = 512`); `F_gt_of_sqrt` at `m = 6`, `n = 1024` (`q = 5`, `2^10 = 1024`);
`F_ge_log_sqrt` at `n = 2^20` (`11 ≤ F`); `F_gt_log_of_alpha` at `n = 2^32`.

**Back-translation by the author; blind-checked afterwards.** The table above is the author's own reading of the
Lean statements of v0.4.0. An independent proof-blind back-translation of the same statements was made on
2026-12-25 by a statement check of another model family (verdict: match, non-vacuous, all 71 statements and
13 definitions, the thirteen earlier modules byte-identical to v0.3.0); its findings on the metadata and on this
record are corrected in this version (`docs/v040_changes.md`).
