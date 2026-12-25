# What changed in version 0.3.0, and how it was checked

Version 0.3.0 (2026-12-25) adds two results to v0.2.0. No statement and no definition of v0.2.0 changed: the
forty-four compared theorems of v0.2.0 are the same text in `Challenge.lean`, `Solution.lean` and the backing
files (`scripts/check_statements.py`), and `comparator.json` keeps their names and adds sixteen.

## The two results

1. **The three-regime dichotomy of a symmetric window** (`Erdos563/Regimes.lean`). A window `[a, b]` with
   `a + b = binom m 2` (width `σ = b − a`) stays symmetric under the propagation (`winLo_add_winHi`), and one
   step of the recursion is one division whose two roundings add up (`step_divisions`). With the size written
   `m = 2k + 1` or `m = 2k + 2`: if `σ < ⌊m/2⌋` the window is **dying**: it loses one integer of width at every
   odd step and is empty, by exactly one, at the size `m + 2σ + 1` (`m` odd) or `m + 2σ + 2` (`m` even)
   (`dying_window_odd`, `dying_window_even`; the widths at every earlier size are `dying_from_odd`, so it is
   non-empty there); if `⌊m/2⌋ ≤ σ ≤ m − 2` it is **subcritical**: it gains one at every odd step and is
   non-empty at every size (`subcritical_window_odd`, `subcritical_window_even`); if `σ ≥ m − 1` it is
   **supercritical**: non-empty at every size, with growing width (`supercritical_window`). The three ranges
   cover every width. So the window method proves `m < F(n, α)` exactly for the dying `α`-windows
   (`F_gt_of_dichotomy`), in particular `m < F(n, α)` whenever `(1 − 2α) · binom m 2 ≤ ⌊m/2⌋` and
   `n ≥ m + 2⌊m/2⌋` (`F_ge_of_dichotomy`): the constant `1` in `(1 − 2α)⁻¹`, for every `α` in one statement,
   is the ceiling of that method. The uniform family of v0.2.0 is the case `m = D + 1` with `D` odd.
2. **The second-moment obstruction in the subcritical range** (`Erdos563/Variance.lean`,
   `Erdos563/Subcritical.lean`). For a colouring with `E` edges and `T = ∑ deg(v)(deg(v) − 1)`, the ordered
   pairs of edges are counted by the size of their union, which gives the exact second moment of the edge counts
   of the `j`-subsets (`sum_edgeCount_sq_subsets`); Cauchy–Schwarz on the degrees gives `4E² ≤ nT + 2nE`
   (`cauchy_degrees`); together they give an exact two-term identity for the variance
   `Q = ∑ (n(n − 1) e(X) − j(j − 1) E)²` (`Q_identity`), hence a lower bound on `Q` (`Q_lower`), while the
   windows give an upper bound (`Q_upper`). In the subcritical range the propagated windows give both, and for
   `j = 10m + 1`, `n ≥ 100j`, `m ≥ 10` the two bounds are incompatible (`C6_inequality`,
   `false_of_subcritical_windows`). Hence `m < F(n, α)` for `0 ≤ α`, `m ≥ 10`, `n ≥ 100(10m + 1)` whenever the
   `α`-window of size `m` has its width in the subcritical range (`F_gt_of_subcritical`), in particular whenever
   `⌊m/2⌋ + 2 ≤ (1 − 2α) · binom m 2 ≤ m − 1` (`F_gt_of_delta`), and `⌊2/(1 − 2α)⌋ < F(n, α)` for
   `⌊2/(1 − 2α)⌋ ≥ 10`, `n ≥ 100(10⌊2/(1 − 2α)⌋ + 1)` (`F_gt_of_floor_two_delta`): the constant `2` in
   `(1 − 2α)⁻¹`, against the constant `1` of the window method (`2⌊(1 − α)/(1 − 2α)⌋ + 1 ≤ F(n, α)` of v0.2.0).
   At `α = 2/5`: `7 ≤ F(n, α)` for `n ≥ 10` (v0.2.0) and `11 ≤ F(n, α)` for `n ≥ 10100` (v0.3.0).

Both are obstructions: no colouring is constructed. The threshold `n ≥ 100(10m + 1)` is what the proof reaches
with crude estimates; it is not meant to be sharp. No theorem states `m < F(n, α)` for every `m` with
`(1 − 2α) · binom m 2 ≤ m − 1` at once: between the dying range and the range of `F_gt_of_delta` there is a
narrow strip of widths that neither covers, and the corollary is stated for the largest `m` of the family.

## Files

| File | Change |
|---|---|
| `Erdos563/Regimes.lean` | new: 28 theorems (7 compared) |
| `Erdos563/Variance.lean` | new: 27 theorems (5 compared); the definitions `subsets`, `adjacentPairs`, `Q` |
| `Erdos563/Subcritical.lean` | new: 17 theorems (4 compared) |
| `Erdos563/Witnesses.lean` | two import lines and seven witness examples for the new statements; nothing else changed |
| `Erdos563.lean`, `Solution.lean`, `Challenge.lean`, `comparator.json` | the sixteen new compared theorems; the three new definitions restated in `Challenge.lean` |
| `scripts/check_statements.py`, `verify.sh` | 60 statements, 9 definitions, 14 negative controls, 15 modules, 307 audited declarations, the new check program |
| `scripts/second_kernel.sh` | new: the con-ron / nanoda dry run with a negative control (`bash scripts/second_kernel.sh` after `verify.sh`) |
| `tools/erdos563_regimes_variance.py`, `data/e563_regimes_variance.txt`, `data/e563_regimes_variance_selftest.txt` | new exact check program and its stored outputs |
| `.github/workflows/palomar-preflight.yml` | `request_id: pal563pref04`; the pipeline pin `063828e4d5a1…`, the registry's current one (its call interface is unchanged from the previously pinned `c18d9ea8…`) |
| `README.md`, `formalization.yaml`, `CITATION.cff`, `NOTICE`, `docs/` | metadata; the prior-work searches of 2026-12-24 and 2026-12-25 (`docs/prior_work_2026-12-25.md`); this record |

The nine proof files of v0.1.1 and v0.2.0 other than `Erdos563/Witnesses.lean` are byte-identical to v0.2.0.

## Check before proof (`tools/erdos563_regimes_variance.py`)

Every claim was tested with an exact deterministic program (integers only; no floating point decides anything)
before it was written in Lean: the symmetry of the propagated window on 3157 steps (every window with
`a ≤ C(m,2)/4` of size `3 ≤ m ≤ 12`, 40 sizes ahead); the three regimes with the closed forms of their widths and
their exact death sizes on every symmetric window of size `3 ≤ m ≤ 40` (2679 windows: 190 dying, 200 subcritical,
2289 supercritical; 200 sizes ahead for `m ≤ 24`, 60 beyond; no exception); the first- and second-moment
identities, Cauchy–Schwarz, the exact two-term identity and its lower bound on 1158 graphs (every graph on
`n ≤ 5` vertices and ten seeded random graphs on each size `6 ≤ n ≤ 11`); the two bounds on the variance on 5764
windows of real graphs (both attained); the final inequality with the true widths (`m = 10..60`, `n` from `100j`
to `500j`: 2200 cases, right side over left at least `1.608`) and under its crude hypotheses (`n` from `100j` to
`1000·100j` on a sample of widths, with the monotonicity in the widths: 52146 cases, at least `1.603`). It plants
eight violations and rejects each (`--self-test`, exit 10). It is not used by the
Lean proofs. Three remarks of the README that are not Lean theorems were checked exactly as well: the condition
of `F_ge_of_dichotomy` equals `(1 − 2α)(m − 1) ≤ 1` for even `m` and `(1 − 2α) m ≤ 1` for odd `m`, so that it
holds at least throughout `m ≤ 1/(1 − 2α)` and, for even `m`, throughout `m ≤ 1 + 1/(1 − 2α)` (and fails for an
odd `m` between the two, as at `α = 7/18`, `m = 5`); the v0.2.0 family has width `(D − 3)/2` and death size
`2D` inside the dichotomy; and `100(10m + 1) < 4^{m − 3}` for `m ≥ 10`.

## Verification record on the compute host

All runs on a Linux compute host (x86_64) with Lean `v4.37.0` (commit `8ace68f`), Lake `5.0.0-src+8ace68f`,
Mathlib `v4.37.0` = `b19a33db3379` (pinned in `lake-manifest.json`), single-threaded (`LEAN_NUM_THREADS=1`) on
CPUs 8–13 under a 16 GB memory cap without swap and the shared build lock. Each tree was archived from its commit
into a fresh directory, its `SHA256SUMS` verified before the build and again after the runs, and every package of
`.lake/packages` checked against `lake-manifest.json`. The logs are kept outside the repository, in the review
packet of this version.

The tree before the corrections asked for by the two reviews (the same Lean statements and proofs; its four Lean
files that this version touches differ in docstrings only):

| step | result |
|---|---|
| `bash verify.sh` (505 s) | `RESULT: PASS`: statement identity (60 statements and 9 definitions identical, 14 negative controls rejected); `Challenge.lean` with exactly 60 `sorry` warnings; 15 modules built with zero warnings; Lean 4 gate: source scan PASS, pinned packages PASS, `leanchecker` kernel replay of every module PASS, out-of-band axiom audit of the 307 declarations (245 theorems of the proof files, 2 bridge identities, 60 public theorems; `propext`, `Quot.sound`, `Classical.choice` only) PASS; four self-tests (8 + 1 + 13 + 8 planted violations caught); the exhaustive search reproduces `data/e563_range_n8.txt`; the v0.2.0 and v0.3.0 checks reproduce their data files; `SHA256SUMS` lists every file |
| `lake comparator --config comparator.json` (98 s) | `Lean default kernel accepts the solution`, `Your solution is okay!` |
| `bash scripts/second_kernel.sh` (13 + 7 + 23 + 30 + 40 s) | `SECOND KERNEL DRY RUN: PASS`: the exports of `Challenge` and `Solution`; `con-ron --verified` accepted 30,020 declarations; `con-ron --verified --compare` accepted and justified each of the 60 compared theorems by the solution; `nanoda`, with the three standard axioms as the only permitted ones, checked 31,599 declarations with no typechecker errors (one note of its pretty printer, `Unable to print axioms`); the negative control, the `Challenge` export under the same configuration, is rejected (`export file declares unpermitted axiom "sorryAx"`) |

An earlier invocation of `scripts/second_kernel.sh` on a tree with the same Lean files stopped before `nanoda`: given
an absolute output directory, the script wrote an invalid export path into the `nanoda` configuration. The script
was corrected and the whole dry run was repeated from the exports on; both runs are recorded outside the
repository. The `con-ron` part had passed in the first run as well.

The tree of this version (the corrections listed below, this record and the checksums included) was verified by
the same three steps on its exact archived tree, in the same way.

## Provenance and metadata

- `formalization.yaml` keeps the source-based provenance of v0.1.1 (no `original-proof` entry): the results
  first presented in v0.3.0 have a provenance entry of their own, as those of v0.2.0 do. It validates with 0
  errors against the live official `v0.4` schema (`formalization.schema.json` sha256 `22bd0b61…`, `v0.4.schema.json`
  sha256 `25ff6b25…`, fetched on 2026-12-25).
- The `alignment` of `formalization.yaml` now lists all 307 audited declarations. It gains the 88 of v0.3.0 and
  the twelve `*_thm` backing theorems of the v0.2.0 compared theorems of `Erdos563/Symmetric.lean` and
  `Erdos563/Eight.lean`, which v0.2.0 had left out (207 of its 219 declarations were listed).
- The title of the package, of `CITATION.cff` and of `formalization.yaml` names the two new results.
- The prior-work search was repeated on 2026-12-24 and on 2026-12-25 (`docs/prior_work_2026-12-25.md`): no earlier
  claim of the dichotomy, of a lower bound throughout the subcritical range or of a uniform bound with the
  constant `2` was found in the sources listed; the row for `n = 14` of David Balsa (24 December 2026) is recorded.
- `Challenge.lean` has 594 lines and 30.5 KB: within the registry's limits of 1,000 lines and 100 KiB, above its
  preferred review surface of 300 lines (an advisory warning, as for v0.2.0).
- After the corrections listed below, `formalization.yaml` was validated again against the live official `v0.4`
  schema (0 errors; the digests of the two schema files are unchanged), with pure source-based provenance (no
  `original-proof` entry), and `SHA256SUMS` was regenerated.
- The preflight workflow pins the registry's pipeline at `063828e4d5a13cb3a5f7a5f853b3c320e2d980dc`, its current
  commit; the workflow-call interface is byte-identical to that of the previously pinned commit.

## Reviews of the v0.3.0 additions (2026-12-25) and the corrections made afterwards

Two independent blind reviews, by AI sessions of another model family than the writing agent, were made on the
v0.3.0 additions before the corrections: a proof-blind statement check and a blind adversarial review. Neither
found a mathematical or kernel defect. The statement check found all 60 compared theorems and the 9 definitions
identical in `Challenge.lean`, `Solution.lean` and the project files, faithful to the problem and non-vacuous,
with the boundary cases (truncated subtraction, `Nat.floor`, empty windows, the regime boundaries) checked by
exact arithmetic, and the 44 compared theorems of v0.2.0 unchanged. The adversarial review found the mathematics,
the Lean proofs, the gate records, the Gate-0 packet, the metadata against the registry schema, the anonymity, the
prior-work record and the kernel replays sound, reproduced the Gate-0 re-execution outside the packet and ran an
independent spot-check. Both asked for corrections of docstrings, wording and packaging only. They are made in
this version. **No Lean statement, no definition and no proof body changed**: the four Lean files that differ
from the reviewed tree (`Challenge.lean`, `Erdos563/Regimes.lean`, `Erdos563/Variance.lean`,
`Erdos563/Subcritical.lean`) differ in docstrings only, which was checked by comparing each file with the reviewed
one after removing every comment. The reviews were made before the corrections; the corrected wording was not
reviewed again, and the review texts are not reproduced in the repository.

| # | Finding | Where it is corrected |
|---|---|---|
| 1 | A spliced paragraph: the tail of the v0.2.0 opening paragraph had been left appended to the new opening paragraph of `README.md` | `README.md`, opening paragraph |
| 2 | The odd-size subcritical range was stated as `k ≤ σ ≤ 2k − 2`; the theorems `subcritical_window_odd`, `subcritical_from_odd` and `width_two_step_up` take `σ + 1 ≤ 2k`, that is `k ≤ σ ≤ 2k − 1 = m − 2` | docstrings of `Erdos563/Regimes.lean`; the alignment of `formalization.yaml`; `docs/statement_comparison.md` |
| 3 | "In both cases it gives `m < F(n, α)` throughout `m ≤ 1 + 1/(1 − 2α)`" was wrong for odd `m`: the condition is `(1 − 2α)(m − 1) ≤ 1` for even `m` and `(1 − 2α) m ≤ 1` for odd `m`, which gives `m ≤ 1/(1 − 2α)` in both cases and `m ≤ 1 + 1/(1 − 2α)` for even `m` only (at `α = 7/18`, `m = 5` the hypothesis fails) | `README.md`, `docs/statement_comparison.md`, this record |
| 4 | The summaries of the constant-`2` corollary omitted its hypothesis `⌊2/(1 − 2α)⌋ ≥ 10`, that is `2/5 ≤ α < 1/2` | `README.md` (twice), `CITATION.cff`, `formalization.yaml` (description, scope, fidelity), `docs/prior_work_2026-12-25.md` |
| 5 | `m/2 + 2` was written where the hypothesis of `F_gt_of_delta` is `⌊m/2⌋ + 2` | the module docstring of `Challenge.lean`; four docstrings of `Erdos563/Subcritical.lean`; `README.md`, `formalization.yaml`, `docs/statement_comparison.md`, this record |
| 6 | The docstring of `subcritical_from_odd` claimed non-emptiness at every size, which that theorem does not state | `Erdos563/Regimes.lean` |
| 7 | The docstring of `F_gt_of_dichotomy` read as if `0 ≤ α` were a hypothesis of the theorem | `Erdos563/Regimes.lean` |
| 8 | The docstring of `Q_lower` said that the smaller side vanishes for `j ≥ n`; it vanishes from `j = n − 1` on | `Erdos563/Variance.lean` |
| 9 | "The twelve files of `Erdos563/`" (twelve proof files and the bridge file) | `README.md` |
| 10 | The note on the Erdős–Spencer source compared with the five propagation bounds only | `formalization.yaml` |
| 11 | The status lines saying that the additions had not been blind-reviewed | `README.md`, `CITATION.cff`, `formalization.yaml`, `docs/statement_comparison.md`, this record |
| 12 | A dead statement in the check program (its output is unchanged: the stored data are reproduced byte for byte) | `tools/erdos563_regimes_variance.py` |
| 13 | The preflight workflow pinned a pipeline commit nine commits behind the registry's current one, with the same call interface | `.github/workflows/palomar-preflight.yml` |

One comment inside the proof of `delta_window_of_floor` (`Erdos563/Subcritical.lean`) also writes `m/2 + 2`. It was
left as it is, so that the proof bodies stay byte-identical: in Lean `m / 2` is `Nat.div`, the floor.
