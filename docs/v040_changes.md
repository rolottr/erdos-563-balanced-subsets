# What changed in version 0.4.0, and how it was checked

Version 0.4.0 (2026-12-25) adds one result to v0.3.0. No statement and no definition of v0.3.0 changed: the sixty
compared theorems of v0.3.0 are the same text in `Challenge.lean`, `Solution.lean` and the backing files
(`scripts/check_statements.py`), and `comparator.json` keeps their names and adds eleven.

## The result

**The shifted-window recursion: a lower bound of order `log n` with a constant depending on `α`**
(`Erdos563/Shift.lean`). The lower bounds of the earlier versions that grow with `n` all come from
Erdős–Szekeres (`log n / log 4 < F(n, α)`, whatever `α`); the bounds that depend on `α` are constants in `n`.
A window `[a, b]` at size `k` on a vertex set `S` is the property that every `k` vertices of `S` have between `a`
and `b` edges.

1. **The neighbourhood split** (`window_shift`). If every `k`-set of `S` (`2 ≤ k`) has between `a` and `b` edges
   and `v ∈ S`, then the `(k − 1)`-sets of `S ∖ {v}` whose vertices are all neighbours of `v` have between
   `a − (k − 1)` and `b − (k − 1)` edges (adding `v` adds `k − 1` edges, by
   `edgeCount_eq_erase_add_nbrCount` of `Erdos563/Eight.lean`), and the `(k − 1)`-sets of `S ∖ {v}` with no
   neighbour of `v` have between `a` and `b` edges (adding `v` adds none). Each step costs a factor `2`.
2. **The leaf bound** (`card_lt_choose_of_window`). If every `k`-set of `S` has between `a` and `b` edges with
   `1 ≤ a`, `b + 1 ≤ binom k 2` and `b < binom l 2` for some `l ≤ k`, then `S.card < binom (k + l − 2) (k − 1)`:
   Erdős–Szekeres (`es_aux` of `Erdos563/Ramsey.lean`, with `k` and `l` exchanged) gives an `l`-clique, which
   extends to a `k`-set of `S` with at least `binom l 2 > b` edges, or an independent `k`-set, with `0 < a`.
   With `l = k` this is `S.card < 4^(k − 1)`. The least `l` with `binom l 2 > b` is
   `leafSize b = (⌊√(8b + 1)⌋ + 3)/2` in closed form (`leafSize_choose_two_gt`,
   `leafSize_pred_choose_two_le`); `leafBound k b = binom (k + leafSize b − 2) (k − 1)`.
3. **The recursion** (`card_lt_sum_of_window`, `card_lt_two_pow_of_window`). If every `k`-set of `S` has between
   `a` and `b` edges, `t + 2 ≤ k`, the largest shift `binom k 2 − binom (k − t) 2` of `t` steps stays below `a`
   and `b + 1 ≤ binom (k − t) 2`, then

   `S.card < sumBound (k − t) t b = ∑_{r ≤ t} binom t r · leafBound (k − t) (b − minShift (k − t) r)`,

   where `minShift k r = r k + r(r − 1)/2` is the least total shift of a path with `r` "red" steps (into the
   neighbourhood): a sum over the number `r` of red steps, each term the leaf bound for the upper end `b` shifted
   by the least possible amount (`sumBound_step` is the Pascal step of the induction). In particular
   `S.card < 2^(2k − t − 2)`, below the Erdős–Szekeres bound `4^(k − 1)` as soon as `t ≥ 1`.
4. **The bounds for `F`.** The integers of the `α`-window of size `m` lie in `[f + 1, C − f − 1]`
   (`f = ⌊α · binom m 2⌋`, `C = binom m 2`; `window_of_alpha` of `Erdos563/Regimes.lean`), and the two
   window conditions of the recursion follow from one inequality, `(1 − α) C + 1 ≤ binom (m − t) 2`
   (`F_gt_of_shift`): `m < F(n, α)` once `2^(2m − t − 2) ≤ n`. The largest admissible depth is the one to use.
   With `q = ⌈√(1 − α) m⌉`, the depth `t = m − q − 1` is admissible, because `binom (q + 1) 2 ≥ (1 − α) binom m 2 + 1`
   for `m ≥ 2` (`F_gt_of_sqrt`): `m < F(n, α)` once `q + 1 ≤ m` and `2^(m + q − 1) ≤ n`. Hence, for
   `0 < α < 1/2` and `2^((⌈4/α⌉ + 1)(1 + √(1 − α))) ≤ n`,
   `⌊log n / log 2 / (1 + √(1 − α))⌋ ≤ F(n, α)` (`F_ge_log_sqrt`): the constant `1/(1 + √(1 − α))` in base `2`
   against `1/2` for the Erdős–Szekeres bound, strictly larger for every `α ∈ (0, 1/2)`, tending to `1/2` as
   `α → 0` and to `1/(1 + √(1/2)) = 0.5858` as `α → 1/2`; and `log n / log 4 + 1 < F(n, α)` once
   `2^(4(1 + √(1 − α))/(1 − √(1 − α))) ≤ n` (`F_gt_log_of_alpha`). `erdos_563_shift_bound` bundles five of them.

Some values from the check program (`data/e563_shift_recursion.txt`; `m < F(n, α)` once `n` reaches the bound):
at `α = 7/15`, `m = 80` the largest admissible depth is `t = 21`, the power bound is `2^137` against the
Erdős–Szekeres bound `4^79 = 2^158`, and the sum bound is `2^123.4`; at `α = 0.49`, `m = 120` the depth is
`t = 34`, the power bound `2^204` against `2^238`, the sum bound `2^184`.

This is an obstruction: no colouring is constructed. **What it is not.** The thresholds are explicit and not meant
to be sharp. The constant is not of order `(1 − 2α)^-2`: as `α → 1/2` it stays below `0.59` while the random
upper bound of the prior work has a constant of order `(1 − 2α)^-2`. **Where the method stops.** At a depth `t`
with `f + 1 ≤ binom (m − t) 2 ≤ C − f − 1` the complete graph satisfies the window of the "all-blue"
leaf on every number of vertices, so no finite leaf bound exists there (the leaf class is the original problem at an asymmetric
window); the exact ceiling of the integer conditions is computed by the check program, which finds the extreme
leaf unbounded at `63923` of `65018` ceiling instances of its grid. No closed form in `α` is derived from the sum
bound; on the grid of the check program its logarithm is between `71%` and `100%` of the logarithm of the power
bound.

## Files

| File | Change |
|---|---|
| `Erdos563/Shift.lean` | new: 24 theorems (11 compared); the definitions `leafSize`, `minShift`, `leafBound`, `sumBound` |
| `Erdos563.lean`, `Solution.lean`, `Challenge.lean`, `comparator.json` | the eleven new compared theorems; the four new definitions restated in `Challenge.lean` |
| `scripts/check_statements.py`, `verify.sh` | 71 statements, 13 definitions, 17 negative controls, 16 modules, 342 audited declarations, the new check program |
| `tools/erdos563_shift_recursion.py`, `data/e563_shift_recursion.txt`, `data/e563_shift_recursion_selftest.txt` | new exact check program and its stored outputs |
| `.github/workflows/palomar-preflight.yml` | `request_id: pal563pref05`; the pipeline pin is `e6254aed…`, the current `main` of `PalomarRegistry/PalomarSubmission` (its workflow file is byte-identical at the two pins) |
| `README.md`, `formalization.yaml`, `CITATION.cff`, `NOTICE`, `lakefile.toml`, `docs/` | metadata; the prior-work search of 2026-12-25 for v0.4.0 (`docs/prior_work_2026-12-25b.md`); this record |

The twelve proof files of v0.3.0 are byte-identical to v0.3.0 (commit `8229bf8`, tag `v0.3.0`); only
`Erdos563.lean` gained an import line.

## Check before proof (`tools/erdos563_shift_recursion.py`)

The program is the research toolkit's Gate-0 verifier of the seat, kept byte for byte; it is exact (Python
integers and `Fraction`; floats only for the printed logarithms) and deterministic. The Lean proofs do not use it.
A pass is finite evidence on the stated domains ("exhausted stated domain"), not a proof.

* **S1** the neighbourhood shift: the identity `e(X ∪ {v}) = e(X) + |N(v) ∩ X|` on every graph on `n ≤ 5`
  vertices (1098 graphs), every vertex and every subset, and on `64 + 48` seeded random graphs on `5` and `6`
  vertices (98408 cases); the two window implications over all windows on every graph on `n ≤ 4` and on the
  samples (16488 cases).
* **S2** Erdős–Szekeres on every `(k, l)` with `binom (k + l − 2) (k − 1) ≤ 6`, all graphs of that order
  (100511 graphs).
* **S3** the closed form of `leafSize` for `x ≤ 10^4`; the leaf bound against `f(k, a, b)`, the largest order of a
  graph with the window, computed by brute force over all graphs on at most 6 vertices: 19 pairs decided exactly
  (the closest `f = 5` against the bound `6` at `k = 3`, `[1, 2]`), the others compared to bounds above 6.
* **S4** the recursion inequality `f(k, a, b) ≤ f(k − 1, a − (k − 1), b − (k − 1)) + f(k − 1, a, b) + 1` on its
  exact instance `f(5, 5, 5) = 5 ≤ f(4, 1, 1) + f(4, 5, 5) + 1 = 4 + 4 + 1` (the red child is the window
  `[1, 1]` at size `4`).
* **S5** admissibility and the ceiling, in exact rationals, on the grid of the 551 reduced fractions `p/q` in
  `[0, 1/2)` with `q ≤ 60` and `m ≤ 120`: the real condition implies the two integer window conditions (64047
  pairs, 162679 depths checked); the largest real depth and the largest integer depth differ by at most one; the
  bound is below Ramsey; both integer conditions fail together at the ceiling depth, and there the extreme leaf
  is unbounded in 63923 of 65018 cases.
* **S6** the closed form `q = ⌈√(1 − α) m⌉` (computed exactly): `binom (q + 1) 2 ≥ (1 − α) binom m 2 + 1` and
  `(q − 1)² < (1 − α) m²` (65450 cases); `q + 1 ≤ m` for `m ≥ ⌈2/α⌉ + 1`; `q + 2 ≤ m` and the bound strictly
  below Ramsey for `m ≥ ⌈4/α⌉ + 1` (49740 cases). `⌈4/α⌉ + 1` is the threshold of the Lean log form.
* **S7** the sum bound is at most the power bound on the grid with `q ≤ 20` and strictly smaller in every one of
  the 6787 instances, and above `f` on the exact instance of S4.
* **Self-test.** `--self-test` plants seven direction-aware violations into the real verification functions (the
  red window shifted by `k` instead of `k − 1`; the leaf clique size smaller by one; the depth beyond the ceiling
  asserted admissible; the closed form without its `+ 1`; the comparison of the sum bound planted the other way
  round; a wrong constant in the closed form of `leafSize`; a threshold `M(α)` that is too small) and exits `10`
  with one `VIOLATION:` and one `CONTROL_OK` record per plant (`data/e563_shift_recursion_selftest.txt`).

## How the Lean proofs were checked

On the compute host, under the rails (one shared build lock, `LEAN_NUM_THREADS=1`, `MemoryMax=16G`,
`MemorySwapMax=0`, six pinned CPUs, launched only with at least 24 GiB of memory available and load below 14):

* `bash verify.sh`: statement identity (13 definitions, 71 statements, 17 negative controls), `Challenge.lean` with
  exactly 71 `sorry` holes, 16 modules with zero warnings, the Lean 4 gate (`RESULT: PASS`: source scan, build,
  pinned packages, `leanchecker` kernel replay of every module, out-of-band axiom audit of the 342 declarations
  with the standard axioms only), the five check programs with their self-tests, the checksums.
* `lake comparator --config comparator.json` on the exact committed tree, and `bash scripts/second_kernel.sh`
  (`con-ron` and `nanoda` on the exports of `Challenge` and `Solution`).

The logs are kept in the research record of the author (`research/e563_v040/` of the research repository).

## Reviews (2026-12-25) and the corrections after them

Two blind reviews of the v0.4.0 additions were made on 2026-12-25 by independent AI sessions of another model family
than the writing agent, on the commit before the corrections of this version
(`d59bee0d4ab537870f9e7699f70d94e010e8d08c`):

* **Proof-blind statement check:** verdict `MATCH / NON-VACUOUS` for the Lean statements, the definitions, the
  upstream fidelity, the zero regression on v0.3.0 (the thirteen earlier modules and the sixty earlier compared
  signatures byte-identical) and the non-vacuity (boundary cases checked by exact arithmetic, witnesses on the
  pentagon); `FIX REQUIRED` for the packaging (two blocking and four minor findings, metadata and documentation only).
* **Blind adversarial review:** verdict: no mathematical or kernel objection (the mathematics, the Lean proofs, the
  zero regression, the live schema and the exact-tree receipts sound; the Gate-0 re-execution reproduced the
  receipt's digests); `LOCAL CORRECTIONS NEEDED`.

Both asked for corrections of wording, metadata and packaging only. All of them are made in this version. The only
Lean edit is a docstring of `Challenge.lean` (the Lean files with their comments removed are identical to the
reviewed commit): no statement, no definition and no proof body changed, and the corrected tree was verified again by
the mechanical gate, the comparator and the two independent kernels. Point by point:

| Finding | Closed by |
|---|---|
| Statement check 1 (blocking); adversarial 1: `project.description` kept the retracted "no earlier claim found" sentence, and "What is not claimed" omitted the log bound | `formalization.yaml`: the sentence is replaced by the statement of the searched sources (no earlier *kernel-checked* bound of this form found in the sources recorded in the README, `erdosledger.com` included) and by the credit of the third-party manuscript whose claimed constant is stronger; "What is not claimed" lists the log bound; `status.scope` and `fidelity.divergences` say the same |
| Statement check 2 (blocking): "Statement fidelity" of `README.md` said 60 statements and omitted the four definitions of `Shift.lean`; `docs/statement_comparison.md` stopped at v0.3.0 | `README.md`: 71 statements, thirteen definitions named; `docs/statement_comparison.md`: a v0.4.0 section (the eleven statements with their boundary cases and their non-vacuity instances), the counts 269 / 71 / 342 and the review status |
| Statement check 3; adversarial 4.3: "are made in this version" said of the corrections that followed the reviews of v0.3.0 (`README.md` twice, `formalization.yaml`, `CITATION.cff`) | "were made in v0.3.0" in all four places |
| Statement check 4: `status.scope` omitted the third-party manuscript | added, with the statement that the constant of the log bound is the weaker one |
| Statement check 5; adversarial 6: the non-vacuity paragraph stopped at v0.3.0; the `α = 0` vacuity of `F_gt_of_shift` and `F_gt_of_sqrt` | `README.md` and `fidelity.divergences`: the instances checked by the check program and confirmed by the reviews; the `α = 0` vacuity stated; `F_ge_log_sqrt` and `F_gt_log_of_alpha` require `0 < α < 1/2` |
| Statement check 6; adversarial 4.4: the review-status statements | `formalization.yaml` (`review.status`, `review.reviewers`, `review.notes` and a new `automation` entry), `README.md`, `CITATION.cff` and this file |
| Adversarial 2: `log2_Ramsey_over_m` printed `(m − 1)/m` instead of `2(m − 1)/m` | `tools/erdos563_shift_recursion.py`: the illustrative table only (no check, no count and no Lean proof is affected); `data/e563_shift_recursion.txt` regenerated, its 23 table lines being the only change |
| Adversarial 3: `F(17, 0) = 5` and `F(18, 0) = 4` transposed in the prior-work record | `docs/prior_work_2026-12-25b.md`: `F(17, 0) = 4` (the Paley graph on 17 vertices has no monochromatic `K_4`) and `F(18, 0) = 5` (`R(4,4) = 18`); the check program of the research record is corrected as well |
| Adversarial 4.1, 4.2: stale counts; `v0.4.0` listed as a registry revision | `README.md`: 71 statements; the registry entry lists v0.1.1 with its v0.2.0 and v0.3.0 revisions and says that v0.4.0 is not registered |
| Adversarial 5.1 (a nonblocking note of the registry's editorial review of v0.3.0): "none of it is formalised" said of the working report of July 2026 | `README.md`: its averaging lemma, its constant-count obstruction on 4-sets and its values for `3 ≤ n ≤ 7` are proved independently in Lean here; its density-Ramsey reformulation and its exact numbers are outside the formalisation |
| Adversarial 5.2: "exactly for the dying `α`-windows" | `README.md` (the opening and the regimes section), `formalization.yaml` `project.description` and the docstring of `Challenge.lean`: the three-regime statements classify the initially nonempty symmetric windows, the windows of both surviving regimes never die, and an `α`-window that is empty at its own size (as at `m = 3`, `α = 1/3`) is an immediate obstruction (`F_gt_of_no_integer`) |
| Adversarial 5.3: the width `(D − 3)/2` and the death size `2D` assigned to the actual `α`-window for every `α ≥ (D − 1)/(2D)` | `README.md`: they are those of the threshold interval, which contains the actual `α`-window of every larger `α` (at `D = 7`: `[13, 15]` dies at the size `14`; at `α = 13/28` the window `[14, 14]` dies at the size `10`) |
| Adversarial 6.2: the default run of the check program took 12.4 s on a laptop-class machine, above the 10 s bound for local runs | the grids of the program are computed in integers (same checks, same counts, byte-identical output apart from the table column): 7.4 s on that machine, 1.5 s on the compute host |
| Adversarial 7.1: a truncated docstring | `scripts/check_statements.py` |
| Adversarial 7.2: the pin of the preflight workflow | `.github/workflows/palomar-preflight.yml`: `e6254aed…`, the current `main` of `PalomarRegistry/PalomarSubmission`, whose workflow file is byte-identical at the two pins; `request_id: pal563pref05` unchanged |

No human mathematician has reviewed the proofs, and the corrected wording was not reviewed again.

## Corrections after the first commit (2026-12-25)

The first commit of v0.4.0 was read again against the output of the check program by the author's agent before
any release step. Five wording errors and one error of the prior-work record were corrected; no Lean statement, no
proof body, no definition, no check and no stored output changed, and the output of the check program is byte for
byte what it was:

| Where | Was | Is |
|---|---|---|
| S1, the exhaustive graph count | `1097` | `1098` (every graph on `2 ≤ n ≤ 5` vertices: `2 + 8 + 64 + 1024`; the `1210` graphs of the output include the `64 + 48` seeded graphs) |
| S4, the exact instance | `f(4, 2, 2)` for the red child | `f(4, 1, 1)` (the window `[5, 5]` at size `5` shifted by `k − 1 = 4`) |
| S5 and S6, the size of the grid | `889` reduced fractions | `551` (with `α = 0`; `550` without it, which is the `65450 = 550 · 119` of S6) |
| where the method stops | `binom (m − t) 2 ≤ C − f − 1` | `f + 1 ≤ binom (m − t) 2 ≤ C − f − 1` (the complete graph needs the lower end too) |
| the threshold as `α → 0` | grows like `2^(4/α)` | grows like `2^(8/α)` (the factor `1 + √(1 − α)` tends to `2`) |

The same corrections were made in the module docstring of `Erdos563/Shift.lean` (the fourth row) and in the
docstring of the check program (the first and second rows). They are part of the reviewed commit `d59bee0d`.

**The prior-work record.** The search of 2026-12-25 listed `Mandrilsquad1441/erdos-resultados`, `erdos162/cuerpo_envio.md`,
but the row was not read before the record's verdict ("no earlier claim of a lower bound of order `log n` with an
explicit constant depending on `α`") was written and copied into `README.md`, `formalization.yaml` and this file.
The recheck of the same day listed the file again; it was then read in full (Prior work above). Every novelty
statement of v0.4.0 was rewritten: the result is the first bound of this form *checked by a proof assistant*, as
far as found, and it is weaker than the claimed third-party bound. The record is `docs/prior_work_2026-12-25b.md`
(the correction and the recheck are part of it).

## Prior work

`docs/prior_work_2026-12-25b.md`: the search was repeated on 2026-12-25 with the structured record of
`erdosledger.com` included (`/api/problems/563`, `/api/problems/563/bounds`: status `open`, no claim on the
problem; two upper-bound reports). **A third-party manuscript claims a stronger explicit bound.** The search listed `Mandrilsquad1441/erdos-resultados`,
`erdos162/cuerpo_envio.md` (a submission body for #162, the duplicate statement; 24–25 December 2026; not refereed,
not formalised), which claims `F(n, α) ≥ 1 + ⌊(⌊log n / log 2⌋ + 1)/(1 − √α + √(1 − α))⌋` for every `n ≥ 1` and
`0 ≤ α < 1/2`, by an immersion lemma and a chain lemma, with a written elementary proof, programs and a reported
independent review. Its constant `1/(1 − √α + √(1 − α))` in base 2 exceeds `1/(1 + √(1 − α))` for every `α > 0`
(`0.732` against `0.536` at `α = 1/4`; `1` against `0.586` as `α → 1/2`): the bound of v0.4.0 is mathematically
weaker. It was not read before the first commit (the previous section); a small exact check of its chain lemma, of its
optimality proposition and of its bound against the exact table for `n ≤ 8` found no contradiction, and its proof
was not verified. No kernel-checked lower bound of this form was found earlier, and no earlier statement of the
neighbourhood-split recursion as such; the manuscript's Observation 5 describes that recursion in chain form and
leaves its exponent open. The working report of 27 July 2026 splits the neighbourhood of one vertex to prove
`R_α(4) = 10`: one level of the recursion, not iterated and not stated as a bound on `F(n, α)`.
