# What changed in version 0.2.0, and how it was checked

Version 0.2.0 (2026-12-24) adds two results to v0.1.1. No statement and no definition of v0.1.1 changed: the
thirty-two compared theorems of v0.1.1 are the same text in `Challenge.lean`, `Solution.lean` and the backing
files (`scripts/check_statements.py`), and `comparator.json` keeps their names and adds twelve.

## The two results

1. **The uniform window-death theorem** (`Erdos563/Symmetric.lean`). For every odd `D = 2k + 1` the symmetric
   window `[k² + k + 1, k² + 2k]` of size `D + 1` (the `α₀ = (D - 1)/(2D)`-window) has the closed forms
   `winLo_symmetric`, `winHi_symmetric`, is non-empty below the size `2D` (`symmetric_window_alive`) and empty
   there (`symmetric_window_death`, by exactly one). Hence `D + 2 ≤ F(n, α)` for `n ≥ 2D`, `α ≥ (D - 1)/(2D)`
   (`F_ge_of_symmetric_window`; it is `five_le_F` at `D = 3`, `seven_le_F_of_two_fifths`, `seventeen_le_F`,
   `twentythree_le_F` at `D = 5, 15, 21`, `13 ≤ F(n, α)` for `n ≥ 22`, `α ≥ 5/11` at `D = 11`, and
   `19 ≤ F(n, α)` for `n ≥ 34`, `α ≥ 8/17` at `D = 17`), in closed form
   `2⌊(1 - α)/(1 - 2α)⌋ + 1 ≤ F(n, α)` for `n ≥ 4⌊(1 - α)/(1 - 2α)⌋ - 2`
   (`F_ge_of_floor`, `F_ge_of_floor_exact`), and the bound exceeds `log n / log 4` at the death size
   (`symmetric_window_beats_ramsey`); `erdos_563_uniform_window_bound` holds these in one statement. The `(D, 2D)`
   observation that v0.1.1 recorded as a finite check of odd `D ≤ 399` is thereby a theorem for every odd `D`.
2. **The last bracketed cell of the table** (`Erdos563/Eight.lean`). No graph on eight vertices has 7 or 8 edges in
   every 6-set (`no_six_set_window_eight_thm`, a degree argument), so `7 ≤ F(8, α)` for `α ≥ 2/5`
   (`seven_le_F_eight`), `F(8, α) = 7` on `[2/5, 7/15)` (`F_eight_seven_of_two_fifths`), and all thirty cells of the
   table for `3 ≤ n ≤ 8` are exact (`erdos_563_exact_small_values_complete`). The bracket `F_eight_bounds` of v0.1.1
   is kept unchanged.

## Files

| File | Change |
|---|---|
| `Erdos563/Symmetric.lean` | new: 20 theorems (9 compared) |
| `Erdos563/Eight.lean` | new: 11 theorems (3 compared) |
| `Erdos563/Witnesses.lean` | ten `decide`/`norm_num` witnesses for the new statements |
| `Erdos563.lean`, `Solution.lean`, `Challenge.lean`, `comparator.json` | the twelve new compared theorems |
| `scripts/check_statements.py`, `verify.sh` | 44 statements, 12 modules, 219 audited declarations, the new check program |
| `tools/erdos563_window_death.py`, `data/e563_window_death*.txt` | new exact check program and its stored outputs |
| `tools/e563_scaling_observation.py`, `data/e563_scaling_observation.txt` | the finite observation is now a check of a theorem (wording only) |
| `README.md`, `formalization.yaml`, `CITATION.cff`, `docs/` | metadata; the prior-work search of 2026-12-23 |

## Check before proof (`tools/erdos563_window_death.py`)

Every claim was tested with an exact deterministic program before it was written in Lean: the closed forms against
the recursion on 39800 steps (`k ≤ 199`), the death size by the closed forms for `k` up to `10^6`, the ten polynomial
identities and the eight linear facts of the induction step exactly (sparse polynomials; vertex and extreme rays),
the bound in closed form on 2192 reduced fractions of `[0, 1/2)`, the two counting identities of the cell proof,
and an exhaustive hereditary search over labelled graphs with 7 or 8 edges in every 6-set (12870 on 6 vertices,
11340 on 7, none on 8; the fast extension tests are replayed by a slow direct one on fixed samples), and the closed
form at the six thresholds of the v0.1.1 instances (`3, 5, 7, 13, 17, 23` at
`α = 0, 1/3, 2/5, 5/11, 7/15, 10/21`). It plants thirteen violations and rejects each (`--self-test`, exit 10). It is
not used by the Lean proofs.

## Verification record on the compute host

All runs on a Linux compute host (x86_64) with Lean `v4.37.0` (commit `8ace68f`), Lake `5.0.0-src+8ace68f`,
Mathlib `v4.37.0` = `b19a33db3379` (pinned in `lake-manifest.json`), on two cores under a 16 GB memory cap and a
shared build lock. The tree was archived from the commit into a fresh directory and its `SHA256SUMS` verified before
the build. The timings in the table are those of a first run on the tree of 24 December 2026 before the wording
corrections made on the same day after the two reviews (see the last section): the corrections touch docstrings,
witness examples, prose and metadata only, no statement, no definition and no proof of a named theorem. The same
steps were repeated on the tree before the corrections and, after them, once more on the corrected tree, with the
same results. The logs are kept outside the repository, in the review packets of this version.

| step | result |
|---|---|
| `bash verify.sh` (479 s) | `RESULT: PASS`: statement identity (44 statements identical, 12 negative controls rejected); `Challenge.lean` with exactly 44 `sorry` warnings; 12 modules built with zero warnings; Lean 4 gate: source scan PASS, pinned packages PASS, `leanchecker` kernel replay of every module PASS, out-of-band axiom audit of the 219 declarations (173 theorems of the proof files, 2 bridge identities, 44 public theorems; `propext`, `Quot.sound`, `Classical.choice` only) PASS, `RESULT: PASS`; three self-tests (8 + 1 + 13 planted violations caught); the exhaustive search reproduces `data/e563_range_n8.txt`; `SHA256SUMS` lists every file |
| `lake comparator --config comparator.json` (100 s) | `Lean default kernel accepts the solution`, `Your solution is okay!` |
| `leanchecker` replay of every local module (71 s) | OK for all 12 modules |
| `con-ron` on the export of `Solution` (13 s) | accepted 28517 declarations (`--verified`); peak memory 0.93 GB |
| `nanoda` on the export of `Solution` (19 s) | exit 0; peak memory 1.03 GB |
| `con-ron` on the export of `Challenge` (1 s) | declined for the `sorryAx` axiom in the compared theorems: the deliberate statement holes of `Challenge.lean` (expected for a Challenge file) |
| the standalone gate of the author's toolkit (unmodified `tools/lean_gate.py`, sha256 `b8b0ae18…`; its own `GateAudit.lean`), 146 s | `RESULT: PASS`: source scan, `lake build Erdos563 Solution`, pinned packages, `leanchecker` kernel replay of every module, out-of-band axiom audit of the 219 declarations (standard axioms only) |

## Reviews of the v0.2.0 additions (2026-12-24) and the corrections made afterwards

Two independent blind reviews, by AI sessions of another model family than the writing agent, were made on the
review packet of the v0.2.0 additions: a proof-blind statement check and a blind adversarial review. Neither found a
mathematical or kernel defect. The statement check found all 44 compared theorems and the 6 definitions identical in
`Challenge.lean`, `Solution.lean` and the project files, faithful to the problem and non-vacuous, with the boundary
cases (`k = 0`, `k' = 0`, `α < 0`, truncated subtraction, `Nat.floor`) checked. The adversarial review checked the
proofs of `Symmetric.lean` and `Eight.lean` line by line, the 219 audited declarations, the gate records and the
metadata against the registry schema, re-executed the check program and its self-test, and reproduced the two
independent kernel replays. Both asked for corrections of wording and packaging only. They are made in this
version:

1. `Challenge.lean`, module docstring: the uniform bound was understated by one (`D + 1` for the proved `D + 2`;
   `2⌊(1 - α)/(1 - 2α)⌋` for `2⌊(1 - α)/(1 - 2α)⌋ + 1`), and the docstring said that all eight statements it
   names are bundled in `erdos_563_uniform_window_bound`, which holds five of them. Corrected; the same clarification in the
   module docstring of `Erdos563/Symmetric.lean` and in the docstring of the bundled theorem.
2. `README.md` and `docs/prior_work_2026-12-23.md`: the range of `α` of the near-half theorem of Ivaj was described
   as disjoint from that of the uniform window theorem; its interval lies inside the upper tail of that range.
   Corrected; the dated search record keeps a note of the correction.
3. `README.md`: the comparison with the Erdős–Szekeres bound read `2k + 1 < 2k + 2` and an excess "of more than
   `k`"; the Lean theorems give `2k + 1 < 2k + 3` and an excess of more than `2` (the sharper margin is a remark
   of the check program). Corrected. Two disclaimers left over from v0.1.1 (no theorem here says
   `F(n,α) ≥ c/(1-2α)`; this repository only brackets the last cell) are scoped or updated.
4. `formalization.yaml`: the count of compared theorems (32 for 44), the description of the closed-form bound at
   `α < 0`, the alignment text of `F_eight_bounds` and `erdos_563_exact_small_values` (v0.1.1 wording), the
   description of the range of the near-half theorem, and the review status.
5. `Erdos563/Witnesses.lean`: the witness of the hypotheses of `F_ge_of_floor` now includes `α < 1/2`; a witness
   of the hypotheses of `F_ge_of_floor_exact` and one of the guard of `symmetric_window_alive` were added.
6. Docstrings of `scripts/check_statements.py` (it runs twelve negative controls, not ten) and of
   `tools/erdos563_window_death.py` (claim A7 covers `[0, 1/2)` and gives `2x + 1`).

No Lean statement, no definition and no proof of a named theorem changed. The corrected tree was verified again by
the mechanical gate, the comparator and the two independent kernels. The reviews were made before the corrections;
the corrected wording was not reviewed again at the time of this version, and the review texts are not reproduced
in the repository. The blind reviews in `docs/reviews/` cover the frozen v0.1.1 source.
