<!--
A copy of the independent review, as delivered on 2026-12-22, with the local file-system paths, the
identifier of the private commit and of the review workspace, and the name of the review tool removed.
The verdict, every finding and every number are the reviewer's; nothing else was changed. The review
was made on the frozen version of the proofs (Lean and Mathlib v4.34.1), before the port to v4.37.0
that is described in README.md.
-->

# Blind Review (v2 Recheck): Erdős Problem #563 Partial Results (`e563_v2_2026-12-22`)

- **Reviewer:** Independent Cross-Family Blind Reviewer (Gemini Neon, High effort)
- **Date:** 2026-12-22
- **Time spent:** ~20 minutes
- **Packet inspected:** an anonymous frozen directory (`e563_v2_2026-12-22`), diffed against the frozen first version (`e563_2026-12-22`)
- **Packet `SHA256SUMS` digest:** `67893070cddd5b24deba9645f09efeb7c17848199f1707c0bb6127fab1237c8e` (verified: all 27/27 listed files pass `shasum -a 256 -c SHA256SUMS`; 28 total files on disk including `SHA256SUMS`; 0 extra/unhashed files)
- **Lean version (as recorded in packet):** the second version of the frozen files (the first version is the one the first review round inspected)
- **Upstream file verified:** `UPSTREAM_563.lean` unchanged from v1, sha256 `55c7079ddffc9d5349aa5aa2d9d73ae2890422fd8ad79aee4e6b0ad9f3d028e3`
- **Blindness compliance:** Inspected ONLY the frozen v2 packet and its diff against the frozen v1 packet (plus web verification of the 4 classical references cited in `prior_work_563.md`). Did NOT read git history, author logs, or other reviews. Did NOT run heavy Lean builds.

---

## First Verdict (v2, after inspecting hashes, diffs, and logs, before running local scripts or bibliographic web checks)

> **Timestamp:** 2026-12-22T11:05Z (12:05 local)
>
> Every Round 1 finding (bundle completeness + `F_eight_bounds` bridge/gate audit, novelty/scaling framing and discrepancy-theory baseline, `n ≥ 2` and `m ≥ 2/3` prose guards, and all hygiene/determinism items) appears cleanly and completely resolved in v2 with zero mathematical or soundness regressions. Lean diffs show only the expanded 30-cell table bundle, updated docstrings, unused-binder silencing, and Mathlib deprecation renames (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, `push_neg` → `push Not`, `Set.mem_setOf_eq`/`Set.mem_diff` → `Set.mem_ofPred_eq`/`Set.mem_sdiff`). Pending local rerun of both self-tests, `--procs` determinism check, automated verification that `gate.txt` covers all 142 declared theorems, and bibliographic verification of the 4 added references.

---

## Final Verdict

**`NO OBJECTION FOUND`**

All Round 1 objections (`LOCAL CORRECTIONS NEEDED`) are completely resolved in frozen packet `e563_v2_2026-12-22` (`SHA256SUMS` digest `67893070cddd5b24deba9645f09efeb7c17848199f1707c0bb6127fab1237c8e`), with zero mathematical errors, zero soundness or axiom regressions, zero build warnings, and complete alignment between the Lean theorems, upstream bridge, gate audit, check scripts, and prose claims.

---

## 1. Integrity, Anonymity, and Banned-Construct Verification

| Check | Result | Details |
|---|---|---|
| `SHA256SUMS` digest | **PASS** | `67893070cddd5b24deba9645f09efeb7c17848199f1707c0bb6127fab1237c8e` (exact match). |
| File hash integrity | **PASS** | `shasum -a 256 -c SHA256SUMS`: 27/27 `OK`; 28 total files on disk (27 hashed + `SHA256SUMS`); `comm -23` confirms 0 unhashed/extra files. |
| Banned constructs scan | **PASS** | Zero occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `partial`, or `CSimp` in `lean/*.lean` and `UpstreamCheck.lean`. Only the 7 `set_option maxRecDepth 5000 in` lines on `decide` lemmas in `Table.lean` (elaborator limit only; `leanchecker` replays with default limits). |
| Anonymity & host-path scan | **PASS** | Zero author, model, or seat names; zero `/home/` or `/Users/` paths anywhere in v2 (`lean/README.md` now uses `<elan-home>`, `<cache-home>`, `<swarm>`, `<cpus>`). |
| `build.txt` | **PASS** | `lake build formal.Erdos563.Witnesses`: `Build completed successfully (8930 jobs)`, **0 warnings**, `build exit=0`. |
| `gate.txt` | **PASS** | Independently parsed all 7 `lean/*.lean` files: **142/142** declared theorems/lemmas are audited in `gate.txt` (`Missing: []`, `Extra: []`), all with standard axioms only (`['Classical.choice', 'Quot.sound', 'propext']`), `RESULT: PASS`, `gate exit=0`. |
| `bridge.txt` | **PASS** | `upstream build exit=0`, `bridge exit=0`; all 8 bridge theorems (including `upstream_hasBalancedSubsets`, `upstream_F`, the 30-cell `erdos_563_exact_small_values_upstream`, and `F_eight_bounds_upstream`) depend only on `[propext, Classical.choice, Quot.sound]`. |
| `leanchecker.txt` | **PASS** | `lake env leanchecker` on all 7 modules, `leanchecker exit=0`. |

---

## 2. Complete v1 → v2 Diff Audit

Every file differing between v1 and v2 was inspected line-by-line:

- **`lean/Definitions.lean` & `lean/Witnesses.lean`:** Byte-identical to v1 (`HasBalancedSubsets` and `F` remain byte-for-byte identical to `UPSTREAM_563.lean`).
- **`lean/DoubleCount.lean`:** Only deprecation renames (`if_pos` → `ite_eq_left`, `if_neg` → `ite_eq_right`). Zero statement or logic changes.
- **`lean/Structural.lean`:** Docstrings updated (`2 ≤ m ≤ n`, `3 ≤ m ≤ k ≤ n`, `n ≥ 2` on `F_le_of_even`, `F_eq_succ_iff_odd`, `F_eq_succ_iff_even` with explicit explanation of `n = 0, 1`); deprecation/linter cleanups (`Set.mem_setOf_eq`/`Set.mem_diff` → `Set.mem_ofPred_eq`/`Set.mem_sdiff`, `if_neg` → `ite_eq_right`, redundant `<;> ring` / `<;> norm_num` removed). Zero theorem statement changes.
- **`lean/Propagation.lean`:** Module docstring adds the classical discrepancy comparison; theorem docstrings add `3 ≤ m ≤ n` / `3 ≤ m ≤ j ≤ n`; unused binders `_hmn` and `fun _ hn _ hα` silenced. Zero theorem statement changes.
- **`lean/Ramsey.lean`:** Unused binders `_hmn`, `_G` silenced; `push_neg` → `push Not`. Zero theorem statement changes.
- **`lean/Table.lean`:** Unused binders `_hα'`/`_hα` silenced; docstrings updated; `erdos_563_exact_small_values` expanded from 19 cells to **all 30 cells** of the `n = 3..8` × 5-interval table:
  - `[0, 1/3)`: `F 3 = 3, F 4 = 3, F 5 = 3, F 6 = 4, F 7 = 4, F 8 = 4` (6 cells)
  - `[1/3, 2/5)`: `F 3 = 4, F 4 = 4, F 5 = 4, F 6 = 5, F 7 = 5, F 8 = 5` (6 cells)
  - `[2/5, 7/15)`: `F 3 = 4, F 4 = 4, F 5 = 4, F 6 = 6, F 7 = 6, 6 ≤ F 8 ∧ F 8 ≤ 7` (6 cells)
  - `[7/15, 10/21)`: `F 3 = 4, F 4 = 4, F 5 = 4, F 6 = 7, F 7 = 7, F 8 = 7` (6 cells)
  - `[10/21, 1/2)`: `F 3 = 4, F 4 = 4, F 5 = 4, F 6 = 7, F 7 = 8, F 8 = 8` (6 cells)
  Proof terms invoke `F_three_top`, `F_four_top`, `F_five_top`, `F_six_seven`, and `F_eight_bounds` cleanly.
- **`UpstreamCheck.lean`:** `erdos_563_exact_small_values_upstream` mirrors all 30 cells verbatim with `Erdos563.F` (`:= erdos_563_exact_small_values`), and `F_eight_bounds_upstream` is added with `#print axioms F_eight_bounds_upstream`.
- **`check/e563_profiles.c`:** Single formatting fix splitting line 188 into two lines.
- **`check/erdos563_finite_values.py`:** `best_profile` iterates over `sorted(profiles)`; `enumerate_c` tracks `min` over raw Gray indices across chunks before applying `gray_to_mask` once (making output strictly independent of `--procs`); `WINNESS_VALUES` → `WITNESS_VALUES`; docstrings for `witness_for` and `enumerate_c` updated accurately.
- **`check/range.txt`:** `profiles_sha256` digests and all `F` tables are unchanged from v1; only the deterministic `plateau witness mask` lines for `n = 3, 4, 6, 7` updated to the sorted/first-Gray-index masks.
- **`check/e563_scaling_observation.py` (new):** Clean, exact-rational script explicitly labeled *"NOT a theorem and NOT a Lean claim"*, checking odd `3 ≤ D ≤ 399` and planting the `2D - 1` violation in `--self-test`.

---

## 3. Resolution Status of Every Round 1 Finding

1. **Round 1 Finding 1 (Bundle completeness + `F_eight_bounds` coverage):** **RESOLVED.** All 30 cells of the `n ≤ 8` table (29 exact + 1 bracket) are now stated in `erdos_563_exact_small_values` and mirrored in `erdos_563_exact_small_values_upstream`; `F_eight_bounds_upstream` is bridged and axiom-checked in `bridge.txt`; all 142/142 theorems in the 7 modules are audited in `gate.txt` with standard axioms only and 0 warnings in `build.txt`.
2. **Round 1 Finding 2 (Novelty/scaling wording on K8–K9 + discrepancy baseline):** **RESOLVED.** `CLAIM.md`, `STATEMENT_COMPARISON.md`, `lean/README.md`, `lean/Propagation.lean`, and `prior_work_563.md` now frame K8–K9 accurately as five explicit, constant-free, kernel-checked finite lower bounds with no general `α`-dependence theorem proved; the asymptotically stronger classical $\Omega((1-2\alpha)^{-2})$ graph discrepancy bound (Erdős–Spencer 1971; Erdős–Goldberg–Pach–Spencer 1988) and classical averaging background (Katona–Nemetz–Simonovits 1964; Erdős–Faudree–Sós 1995) are cited honestly; the empirical odd-$D$ scaling pattern is separated into `check/e563_scaling_observation.py` and explicitly labeled a finite observation, not a theorem.
3. **Round 1 Finding 3 (`n ≥ 2` guard on `F_eq_succ_iff_even` and lower guards on `m`):** **RESOLVED.** Every prose restatement in `CLAIM.md`, `STATEMENT_COMPARISON.md`, `lean/README.md`, `Structural.lean`, and `Propagation.lean` now includes `n ≥ 2` (explaining the `n = 0, 1` exception) as well as `2 ≤ m ≤ n` (`F_gt_of_no_integer`), `3 ≤ m ≤ k ≤ n` (`F_gt_of_constant_of_not_dvd`), and `3 ≤ m ≤ j ≤ n` (`edgeCount_in_propagated_window`, `F_gt_of_window_dead`).
4. **Round 1 Finding 4 (Hygiene & determinism):** **RESOLVED.** Local host paths sanitized; `erdos563_finite_values.py` output is now independent of `--procs`; `WINNESS_VALUES` fixed; `e563_profiles.c:188` split; `prior_work_563.md` JSP-000563 row annotated; `CLAIM.md` `maxRecDepth` description corrected; 38 Lean warnings cleared.

---

## 4. Independent Local Verification & Bibliographic Check

1. **Local script execution:**
   - `python3 check/erdos563_finite_values.py --self-test` → exit `10` (8/8 planted violations caught, 8/8 controls passed).
   - `python3 check/e563_scaling_observation.py --self-test` → exit `10` (1/1 planted violation caught, 1/1 control passed).
   - `python3 check/e563_scaling_observation.py --range` → exit `0` (199 odd values `3 ≤ D ≤ 399` verified).
   - `--procs` determinism check (`--range --max-n 6 --full-python 6` with `--procs 1` vs `--procs 4`): both produced sha256 `18d57088c5d8a7361f3d3bbec7e8ec1e58d9640b2abba0ccc53b1d1c262f2246`, matching `check/determinism.txt` identically.
2. **Bibliographic verification of the 4 references added in `prior_work_563.md` (requested in `CHANGES_v1_v2.md`):**
   - P. Erdős, J. Spencer, *Imbalances in k-colorations*, Networks 1 (1971) 379–385 — **verified accurate** (year 1971, Vol. 1, pp. 379–385).
   - P. Erdős, M. Goldberg, J. Pach, J. Spencer, *Cutting a graph into two dissimilar halves*, J. Graph Theory 12 (1988) 121–131 — **verified accurate** (1988, Vol. 12, Issue 1, pp. 121–131).
   - G. [Gy.] Katona, T. Nemetz, M. Simonovits, *On a problem of Turán in the theory of graphs* (1964) — **verified accurate** (*Matematikai Lapok* 15 (1964), 228–238).
   - P. Erdős, R. Faudree, V. T. Sós, *The k-spectrum of a graph* (1995) — **verified accurate** (*Graph Theory, Combinatorics, and Algorithms*, Kalamazoo 1992, Wiley 1995, pp. 377–389).

---

## Non-Blocking Cosmetic Observations (Not Objections)

1. **`prior_work_563.md:40`:** The "Subject" column for Katona–Nemetz–Simonovits (1964) says *"the k-spectrum of a graph: averaging the edge counts of the `k`-subsets"*; strictly speaking, KNS (1964) establishes Turán-density monotonicity via subset averaging, while *"the k-spectrum of a graph"* is the terminology of Erdős–Faudree–Sós (1995) on the following line.
2. **`check/e563_scaling_observation.py:79-81`:** `run_range` calls `check(..., quiet=False)` (which prints all 199 rows) and then loops over `rows` to print all 199 rows a second time with `(2D)` appended. Completely harmless to correctness or determinism.

---

## What I Did Not Check

1. **Lean kernel execution:** Per review rules (no heavy Lean builds on the review machine), I did not re-run `lake build`, `lean_gate.py`, `leanchecker`, or `UpstreamCheck.lean` locally; kernel acceptance relies on the frozen logs (`build.txt`, `gate.txt`, `bridge.txt`, `leanchecker.txt`) combined with a complete line-by-line diff audit of all 8 Lean files and automated confirmation that all 142/142 declared theorems appear in `gate.txt` with standard axioms only.
2. **Full `n = 8` exhaustive C run ($2^{28}$ colourings):** Verified `N = 6` determinism locally and audited the 4-line diff in `erdos563_finite_values.py` and 1-line formatting diff in `e563_profiles.c`; `n = 8` two-run determinism relies on `check/determinism.txt` and `check/range.txt` (whose `profiles_sha256` is unchanged from v1, and whose sole search-only claim `F(8, 2/5) = 7` was independently proved by hand in Round 1).
