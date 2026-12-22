# Erdős Problem #563 (Balanced 2-Colourings of Kₙ): Window-Propagation Bounds and the Values of F(n, α) for n ≤ 8 with One Interval Bracketed — Lean 4 Proofs

**Version 0.1.1. Preliminary:** the Lean proofs pass the mechanical gate (kernel, kernel replay, axiom audit) and a
comparator dry run; the frozen version of the proofs was checked by two independent blind AI reviews (a proof-blind
statement check and an adversarial review). No human mathematician has reviewed the proofs, and no separate statement
check was made of the port to Lean `v4.37.0`. Two snapshots are involved: the blind reviews were made on the frozen
`v4.34.1` source; this repository builds `v4.37.0`, which differs from it by the module-system port and one proof edit
in `es_aux` (recorded below), and which was checked by the mechanical gate, the comparator and two independent kernels
only.

[Erdős Problem #563](https://www.erdosproblems.com/563) asks whether, for every $0 \le \alpha < 1/2$, the least $m$
such that some red-blue colouring of $K_n$ has more than $\alpha\binom{|X|}{2}$ edges of each colour inside every
vertex set $X$ with $|X| \ge m$ is asymptotic to $c_\alpha \log n$. **The problem is open. This repository does not
settle it and does not touch the asymptotic question.** It contains three things:

1. **Lean 4 proofs, kernel-checked** (`Erdos563/`): structural facts about the function $F(n, \alpha)$ of the
   problem (heredity, the exact criterion for the vacuous value, the plateau at $\alpha = 0$, monotonicity), three
   obstructions, **five explicit finite lower bounds** ($F(n,\alpha) \ge 7, 11, 13, 17, 23$ for
   $n \ge 10, 14, 22, 30, 42$ at stated thresholds of $\alpha$), **the values of $F(n,\alpha)$ for $3 \le n \le 8$**
   (thirty cells: twenty-nine exact values and one bracket, $6 \le F(8,\alpha) \le 7$ on $[2/5, 7/15)$), and the classical lower bound
   $\log n / \log 4 < F(n,\alpha)$ proved from scratch. The mathematics is elementary double counting; no new
   mathematics is claimed.
2. **An exhaustive search** (`tools/`, `data/`): every colouring of $K_n$ for $n \le 8$ enumerated by a C program
   and cross-checked by pure Python up to $n = 7$; it finds the values that Lean proves, one value that Lean only
   brackets ($F(8,\alpha) = 7$ on $[2/5, 7/15)$), and a finite observation on the propagation threshold that is
   **not a theorem**.
3. **A one-command check** (`verify.sh`) that replays every module in the kernel, audits the axioms of every
   theorem out of band, and reruns the search.

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream target:** `Erdos563.HasBalancedSubsets` and `Erdos563.F`, the definitions of `erdos_563` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/ErdosProblems/563.lean)
at commit `6fbb54f24ccc2e64dcfaffc28c58950e377110d2` (source file SHA-256
`55c7079ddffc9d5349aa5aa2d9d73ae2890422fd8ad79aee4e6b0ad9f3d028e3`).  
**Prior work note:** exact tables of $F(n,\alpha)$ computed outside Lean exist for $n \le 7$ (a working report of
27 July 2026) and for $8 \le n \le 13$ (two submissions of 21 December 2026); the values proved here agree with them.
The table of this repository is therefore **not a numerical record**; it is the kernel-checked form of those values,
and the words "first" or "new" are not used for the values. No Lean theorem about `Erdos563.F` other than the statement
was found on 2026-12-22 in the sources listed under **Prior work**. This is a dated search statement, not a theorem.

## The problem

In [`FormalConjectures/ErdosProblems/563.lean`](https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/ErdosProblems/563.lean)
the open conjecture is stated as:

```lean
theorem erdos_563 :
    ∀ (α : ℝ), 0 ≤ α → α < 1 / 2 →
      ∃ (c : ℝ), 0 < c ∧
        Tendsto (fun n : ℕ => (F n α : ℝ) / Real.log n) atTop (nhds c) := by
  sorry
```

over the two definitions `Erdos563.HasBalancedSubsets` and `Erdos563.F`. `Erdos563/Definitions.lean` defines the same
function, word for word, in the namespace `Erdos563Struct`: a colouring is a graph $G$ on $\mathrm{Fin}\; n$ (its
edges are red), and

```lean
def HasBalancedSubsets (n : ℕ) (m : ℕ) (α : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (X : Finset (Fin n)), m ≤ X.card →
    α * (X.card.choose 2 : ℝ) < ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) ∧
    ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) < (1 - α) * (X.card.choose 2 : ℝ)

noncomputable def F (n : ℕ) (α : ℝ) : ℕ :=
  sInf {m | ∃ (G : SimpleGraph (Fin n)), HasBalancedSubsets n m α G}
```

The threshold $m = n + 1$ is vacuous (no set has more than $n$ vertices), so $F(n,\alpha) \le n + 1$ always; the
value $n + 1$ means "no colouring of $K_n$ works".

## What is Lean 4 kernel-verified

Everything in this section is proved in Lean 4 (Lean and Mathlib `v4.37.0`, Lean's module system), replayed by the
toolchain's `leanchecker`, and audited out of band for axioms: only `propext`, `Quot.sound` and `Classical.choice`
occur. There is no `sorry`, `admit` or `native_decide` in the proof files. The seven files of `Erdos563/` hold
`142` theorems; the `32` named below are declared with their public names in `Solution.lean` over
backing theorems (`*_thm`) of those files, and `Challenge.lean` states them over Mathlib only. Write $C(k,2)$ for
$\binom{k}{2}$ and $e(X)$ for the number of red edges inside $X$.

**Structure of the definition**

| Declaration | Statement |
|---|---|
| `Erdos563Struct.hasBalancedSubsets_iff_card_eq` | **Heredity.** For $m \ge 2$: a colouring satisfies $\alpha C(\lvert X\rvert,2) < e(X) < (1-\alpha) C(\lvert X\rvert,2)$ for every $X$ with $\lvert X\rvert \ge m$ if and only if it does for every $X$ with $\lvert X\rvert = m$. Only the $m$-sets matter. |
| `Erdos563Struct.F_le_succ` | $F(n,\alpha) \le n + 1$ always. |
| `Erdos563Struct.two_le_F`, `three_le_F` | $2 \le F(n,\alpha)$ for $n \ge 1$; $3 \le F(n,\alpha)$ for $n \ge 2$, $\alpha \ge 0$. |
| `Erdos563Struct.F_eq_succ_iff` | **The jump at the top.** $F(n,\alpha) = n + 1$ if and only if no integer $e \le C(n,2)$ lies strictly between $\alpha C(n,2)$ and $(1-\alpha) C(n,2)$. |
| `Erdos563Struct.F_eq_succ_iff_odd`, `F_eq_succ_iff_even` | For $n \ge 2$ and odd $C(n,2)$: $F(n,\alpha) = n+1$ iff $\alpha \ge \tfrac12 - \tfrac{1}{2 C(n,2)}$; for $n \ge 2$ and even $C(n,2)$: iff $\alpha \ge \tfrac12$. The bound $n \ge 2$ is necessary: at $n = 0, 1$ the value is $n + 1$ for every $\alpha$. |
| `Erdos563Struct.F_half` | $F(n, \tfrac12) = n + 1$ (the edge case of the problem page). |
| `Erdos563Struct.F_eq_zero_of_lt` | **The plateau at zero.** $F(n,\alpha) = F(n,0)$ for $3 \le n$ and $0 \le \alpha < 1 / C(n,2)$. |
| `Erdos563Struct.F_mono_alpha` | $\alpha \le \alpha'$ implies $F(n,\alpha) \le F(n,\alpha')$. |

**Obstructions**

| Declaration | Statement |
|---|---|
| `Erdos563Struct.F_gt_of_no_integer` | **Integrality** ($2 \le m \le n$): if no integer $e$ satisfies $\alpha C(m,2) < e < (1-\alpha) C(m,2)$, then $m < F(n,\alpha)$. |
| `Erdos563Struct.F_gt_of_constant_of_not_dvd` | **Constant count** ($3 \le m \le k \le n$): if the only such integer is $t$ and $C(m,2) \nmid t\,C(k,2)$, then $m < F(n,\alpha)$. |
| `Erdos563Struct.edgeCount_in_propagated_window` | **Window propagation** ($3 \le m \le n$): if every $m$-set has between $a$ and $b$ red edges, then every set of $m + i$ vertices has between `winLo m a i` and `winHi m b i` red edges, the deletion identity applied one size at a time with ceiling and floor. |
| `Erdos563Struct.F_gt_of_window_dead` | If the propagated window is empty at size $j$ ($3 \le m \le j \le n$) and every integer of the $\alpha$-window of size $m$ lies in $[a, b]$, then $m < F(n,\alpha)$. |
| `Erdos563Struct.four_le_F`, `five_le_F`, `six_le_F`, `seven_le_F`, `eight_le_F` | The first instances: $4 \le F(n,\alpha)$ for $\alpha \ge 1/3$, $n \ge 3$; $5 \le F$ for $\alpha \ge 1/3$, $n \ge 6$; $6 \le F$ for $\alpha \ge 2/5$, $n \ge 6$; $7 \le F$ for $\alpha \ge 7/15$, $n \ge 6$; $8 \le F$ for $\alpha \ge 10/21$, $n \ge 7$. |

**Five explicit finite lower bounds** (`Erdos563Struct.erdos_563_propagation_bounds`, and the five theorems it is
made of):

| `α` at least | `n` at least | `F(n, α)` at least | window of size `m` | dies at size | Lean name |
|---|---|---|---|---|---|
| $2/5$ | $10$ | $7$ | $[7, 8]$, $m = 6$ | $10$ | `Erdos563Struct.seven_le_F_of_two_fifths` |
| $7/15$ | $14$ | $11$ | $[22, 23]$, $m = 10$ | $14$ | `Erdos563Struct.eleven_le_F` |
| $7/15$ | $22$ | $13$ | $[31, 35]$, $m = 12$ | $22$ | `Erdos563Struct.thirteen_le_F` |
| $7/15$ | $30$ | $17$ | $[57, 63]$, $m = 16$ | $30$ | `Erdos563Struct.seventeen_le_F` |
| $10/21$ | $42$ | $23$ | $[111, 120]$, $m = 22$ | $42$ | `Erdos563Struct.twentythree_le_F` |

The Ramsey bound at $n = 30$ and at $n = 42$ is $F \ge 5$. Each death size is a `decide`-checked value of the
recursion `winLo`/`winHi` (`Erdos563/Witnesses.lean` lists the numbers); the rounding at each step is what makes
the window die. **What these are:** explicit, constant-free, kernel-checked finite lower bounds at concrete
$(n, \alpha)$. **What they are not:** a bound with a general dependence of $F$ on $\alpha$. No theorem here says
$F(n,\alpha) \ge c/(1-2\alpha)$ or the like, and none is claimed.

**The table for $3 \le n \le 8$** (`Erdos563Struct.erdos_563_exact_small_values`: all thirty cells in one statement;
`Erdos563Struct.F_eight_bounds`: the bracket):

| `n` | `[0, 1/3)` | `[1/3, 2/5)` | `[2/5, 7/15)` | `[7/15, 10/21)` | `[10/21, 1/2)` |
|---|---|---|---|---|---|
| 3 | 3 | 4 | 4 | 4 | 4 |
| 4 | 3 | 4 | 4 | 4 | 4 |
| 5 | 3 | 4 | 4 | 4 | 4 |
| 6 | 4 | 5 | 6 | 7 | 7 |
| 7 | 4 | 5 | 6 | 7 | 8 |
| 8 | 4 | 5 | `6 ≤ F ≤ 7` | 7 | 8 |

Every upper bound is an explicit colouring (`Erdos563/Table.lean`) whose $m$-sets have the stated window, checked by
`decide`; every lower bound is one of the general obstructions above. By the heredity theorem nothing else needs to
be checked for a colouring.

**The Ramsey side** (`Erdos563/Ramsey.lean`): `Erdos563Struct.es_aux` is the Erdős–Szekeres bound proved from
scratch (every graph on $C(k+l-2,\,k-1)$ vertices has a $k$-clique or an independent $l$-set);
`Erdos563Struct.four_le_F_ramsey` ($4 \le F(n,\alpha)$ for $n \ge 6$, $\alpha \ge 0$: every 2-colouring of $K_6$
has a monochromatic triangle); `Erdos563Struct.card_lt_pow_of_hasBalancedSubsets` (a colouring balanced on the
sets of size at least $m$ needs $n < 4^{m-1}$); `Erdos563Struct.F_gt_log`: $\log n / \log 4 < F(n,\alpha)$ for
$n \ge 1$, $\alpha \ge 0$, the classical lower bound with the explicit constant $1/\log 4$;
`Erdos563Struct.hasBalancedSubsets_zero_iff`: for $\alpha = 0$ the condition says that no $m$-set is a clique or an
independent set, so $F(n, 0)$ is the inverse diagonal Ramsey function.

**Non-vacuity.** `Erdos563/Witnesses.lean` holds `decide`-checked witnesses: the thresholds are real numbers, the
size bounds hold together at $n = 42$, the `edgeCount` of the concrete colourings is what the table says, and the
propagated windows take the values listed above (for example `winLo 16 57 14 = 218` and `winHi 16 63 14 = 217`).

**Statement fidelity.** `HasBalancedSubsets` and `F` are the upstream definitions word for word, three ways:
`Erdos563/Upstream.lean` repeats the two definitions from the pinned file (a verbatim copy is kept under
`upstream/`, its SHA-256 in `NOTICE`, and `scripts/check_statements.py` compares the two texts byte for byte) and
proves by `rfl` that `Erdos563Struct.HasBalancedSubsets` and `Erdos563Struct.F` are those definitions. So every
theorem of this repository about `Erdos563Struct.F` is a theorem about the upstream `Erdos563.F`. Before the port to
`v4.37.0` the same identities were checked against the FormalConjectures package itself. The repository imports
Mathlib only and does not depend on that package; nothing is claimed about the statement `erdos_563` itself. The
match between the `32` statements of `Challenge.lean`, `Solution.lean` and the backing theorems is a text
comparison made by `scripts/check_statements.py`; a registry's comparator (`lake comparator --config comparator.json`)
checks it in Lean. Its dry run prints `Your solution is okay!`.

## What is computer-verified, not kernel-checked

`tools/erdos563_finite_values.py` with the C enumerator `tools/e563_profiles.c` (Gray-code walk of all $2^{n(n-1)/2}$
colourings of $K_n$) computes, in exact integer and rational arithmetic, the profile of every colouring of $K_n$ for
$3 \le n \le 8$ and from them the exact $F(n,\alpha)$; the pure-Python reference enumeration cross-checks the C
enumerator on every colouring up to $n = 7$ (`data/e563_range_n8.txt`). It also recomputes the windows of the Lean
colourings and of the five propagation instances, and checks the heredity, the plateau, the jump and the monotonicity
steps on every colouring of $K_n$ for $n \le 8$, the constant-count identity up to $n = 6$, and the propagation on
every profile (`--self-test` plants eight violations and expects each to be caught: `data/e563_selftest.txt`). The output does not depend on the number of chunks (`--procs`).

- **Search-only values.** $F(8,\alpha) = 7$ on $[2/5, 7/15)$: no colouring of $K_8$ has all 6-sets balanced at
  $\alpha = 2/5$. Lean proves only $6 \le F(8,\alpha) \le 7$. The Paley graph on 17 vertices has 1 to 5 edges in
  every 4-set, so $F(17,\alpha) = 4$ for $\alpha < 1/6$; that is the classical Greenwood–Gleason graph, and it is
  **not** formalised here (a Lean `decide` over the 2380 four-sets exceeded the memory limit of the computation).
- **A finite observation, not a theorem** (`tools/e563_scaling_observation.py`, `data/e563_scaling_observation.txt`):
  for every odd $D$ with $3 \le D \le 399$, at $\alpha = (D-1)/(2D)$ the window of size $D+1$ first dies at size
  $2D$. If it held for every odd $D$ it would give $F(n,\alpha) \ge 1/(1-2\alpha) + 2$ for $n \ge 2/(1-2\alpha)$,
  weaker in $\alpha$ than the classical discrepancy bound. It is not proved and not claimed.

**Trusted base.** This part rests on the C compiler, the C enumerator, CPython, and their agreement up to $n = 7$;
the values for $n = 8$ rest on the C enumerator alone (two runs byte-identical), on their agreement with the
independently computed tables cited under **Prior work**, and on the Lean proofs of the cells that are exact.

## Evidence

| Part | Checked by | Settles | Novelty (as far as found on 2026-12-22) |
|---|---|---|---|
| heredity, the jump, the plateau, monotonicity, the three obstructions, the table for $n \le 8$, the Ramsey lower bound (`Erdos563/`) | lean | own-formulation | first-formalization of known or computed facts; the mathematics is not new |
| the window propagation and its five instances (`Erdos563/Propagation.lean`) | lean | own-formulation | the last three instances (13, 17, 23 for $n \ge 22, 30, 42$) are original-unclaimed; the first two are implied by external tables for $n \le 13$ |
| the exact values for $3 \le n \le 8$, $F(8,\alpha) = 7$ on $[2/5, 7/15)$, the Paley graph on 17 vertices (`tools/`, `data/`) | computer-assisted-independent | own-formulation | independent-confirmation of tables computed elsewhere; not a numerical record |
| the finite propagation observation (`tools/e563_scaling_observation.py`) | computer-assisted-shared-tcb | — | not a theorem |

The labels are those of the method of the author's research toolkit. *lean*: every step is checked by the Lean
kernel. *computer-assisted-independent*: two programs that share no code agree (the C enumerator and the pure-Python
reference, up to $n = 7$). *computer-assisted-shared-tcb*: one program, one trusted base. *own-formulation*: the
entry states its own finite theorems about the function of the problem, not the statement of the problem.
*first-formalization*: the mathematics was known or computed before, and no earlier formalization was found.
*original-unclaimed*: no earlier claim was found on the date in the sources listed under **Prior work**.
*independent-confirmation*: the same values were computed independently elsewhere. For the computer-assisted parts
the trusted base is the paragraph above.

## What is not claimed

- **The asymptotic statement.** `erdos_563` remains open. There is no upper bound of order $\log n$ here and no
  lower bound with a general dependence of $F$ on $\alpha$.
- **A stronger bound than the classical theory.** The five propagation instances are finite lower bounds at
  concrete $(n, \alpha)$. Graph discrepancy theory gives more: every 2-colouring of $K_n$ has a vertex set whose
  red edge count differs from half of its edges by $\Omega(m^{3/2})$ (P. Erdős, J. Spencer, *Imbalances in
  k-colorations*, Networks 1 (1971) 379–385; P. Erdős, M. Goldberg, J. Pach, J. Spencer, *Cutting a graph into two
  dissimilar halves*, J. Graph Theory 12 (1988) 121–131). With the heredity theorem this gives
  $F(n,\alpha) = \Omega((1-2\alpha)^{-2})$ once $n$ is large enough relative to $(1-2\alpha)^{-2}$, with an
  unspecified constant: asymptotically stronger in $\alpha$ than anything here. It is not formalised in this
  repository and yields no explicit value at the $(n,\alpha)$ of the five instances. The deletion-averaging behind
  the propagation is itself a classical technique (G. Katona, T. Nemetz, M. Simonovits 1964; P. Erdős, R. Faudree,
  V. T. Sós 1995), and the averaging lemma appears in the working report cited below.
- **The numerical record.** Tables computed outside Lean cover $n \le 13$ (see **Prior work**); they give
  $F(8,\alpha) = 7$ on $[2/5, 7/15)$, which this repository only brackets, and imply the first two propagation
  bounds through monotonicity in $n$. They are not kernel-checked, and this repository does not check them.
- **The bracket.** $F(8,\alpha) = 7$ on $[2/5, 7/15)$ is a value of the search; `6 ≤ F 8 α ∧ F 8 α ≤ 7` is what is
  proved.
- **$F(17,\alpha) = 4$ for $\alpha < 1/6$** (Paley graph): search only.
- **The propagation threshold.** The finite observation above is not a theorem.
- **Attainability.** The propagated windows that survive are not known to be attainable: the propagation is an
  obstruction, not a construction.
- **Human review.** None of the proofs has been reviewed by a human mathematician.

## Prior work

Checked on **2026-12-22** (the day of the release) across [`erdosproblems.com/563`](https://www.erdosproblems.com/563),
the [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems) database, `erdosproblemaday.com`,
`google-deepmind/formal-conjectures` (file, commits, pull requests and issues), GitHub repository and code search,
the Palomar Registry (full-text search and feed), arXiv, Zenodo and the OEIS. The full table of the search and what
was read is in [`docs/prior_work_2026-12-22.md`](docs/prior_work_2026-12-22.md). This was not a complete
literature search; the optional web-search hook could not be read that day.

- **P. Erdős** (problem; [erdosproblems.com/563](https://www.erdosproblems.com/563), last edited 18 January 2026,
  0 proof claims; cited by the upstream file as [Er90b], *Problems and results on graphs and hypergraphs:
  similarities and differences*, Mathematics of Ramsey Theory (1990), 12–28). The teorth database and
  erdosproblemaday.com show the problem as open.
- **erdosproblemaday.com working report, 27 July 2026** ([report/563](https://erdosproblemaday.com/report/563); the
  site's own attempt, labelled PARTIAL). Proves in prose the averaging lemma (= the heredity theorem here), states
  the density-Ramsey reformulation $F(n,\alpha) = \min\{k : R_\alpha(k) > n\}$, proves $R_\alpha(3)$ and
  $R_\alpha(4)$ exactly ($R_\alpha(4) = 18, 10, 6$ on $[0,1/6)$, $[1/6,1/3)$, $[1/3,1/2)$, using
  $R(4,4) = 18$ of Greenwood and Gleason 1955 and the Paley graph on 17 vertices), gives the constant-count
  obstruction on 4-sets, and computes $q(n,m)$ exhaustively for $3 \le m \le n \le 7$, which yields the complete
  table of $F(n,\alpha)$ for $n \le 7$: the same values as the table of this repository for $n = 3, \ldots, 7$. It
  records that $n = 8$ was not computed. It also records the equivalence of the problem with the existence of
  $\lim_k \log R_\alpha(k)/k$ (at $\alpha = 0$ the open diagonal Ramsey limit) and a quantitative form of the random
  upper bound. Read on 2026-12-22; none of it is formalised.
- **jartox11, 21 December 2026** ([submission](https://erdosproblemaday.com/submission/uedkya),
  [repository](https://github.com/jartox11/erdos-mining/tree/main/problems/563); verdict PARTIAL of the site's
  review of 22 December 2026). The exact $F(n,\alpha)$ for $n = 8, 9, 10, 11$ by exhaustive computation (nauty
  `geng`, all $2^{28}$ labelled graphs for $n = 8$, a SAT encoding), with an "averaging law"
  $q(n,m) \le \lfloor q(n,m+1) C(m,2)/C(m+1,2) \rfloor$ and a hand proof of $q(8,6) \le 6$. Its $n = 8$ row is
  $4, 5, 7, 8$, which agrees with this repository where it is exact and gives the value 7 that this repository only
  brackets. Read from the submission page and the write-up; the programs were not run; not checked here.
- **Danzper, 21 December 2026** ([submission](https://erdosproblemaday.com/submission/kxvz8u),
  [repository](https://github.com/Danzper/erdos-partial-results/tree/main/erdos-563); verdict PARTIAL of the
  site's review of 22 December 2026). $F(n,\alpha)$ for $8 \le n \le 13$ through diagonal set Ramsey numbers
  $R(k,m)$ of Bolze and Harborth (1981) for $k = 6, \ldots, 10$, by a C program; the tables for $n = 8, \ldots, 11$
  agree with the previous entry. It cites Harborth (1993) and Guo–Wan (arXiv:2610.29584) for $k = 5$, and names two
  older papers it could not access (Harborth–Mengersen 1991; Brandes, Gronau, Harborth, Schwahn 1994). Read from
  the submission page and the README; not checked here.
- **Classical graph discrepancy theory.** P. Erdős, J. Spencer, *Imbalances in k-colorations*, Networks 1 (1971)
  379–385; P. Erdős, M. Goldberg, J. Pach, J. Spencer, *Cutting a graph into two dissimilar halves*, J. Graph
  Theory 12 (1988) 121–131: the $\Omega((1-2\alpha)^{-2})$ bound quoted under **What is not claimed**. Not
  formalised here. **Averaging over $k$-subsets:** G. Katona, T. Nemetz, M. Simonovits, *On a problem of Turán in
  the theory of graphs*, Matematikai Lapok 15 (1964) 228–238; P. Erdős, R. Faudree, V. T. Sós, *The k-spectrum of
  a graph*, in Graph Theory, Combinatorics, and Algorithms (Kalamazoo 1992), Wiley 1995, 377–389: the technique
  behind the deletion identity and the propagation.
- **Formal statements.** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/ErdosProblems/563.lean)
  (`erdos_563`, `research open`; the file is unchanged on `main`, re-checked 2026-12-22). GitHub code search for
  `erdos_563`, `HasBalancedSubsets` and `Erdos563` in Lean finds only that statement and two copies of it; the
  other code hits are copies of the statement, benchmark task files, dossiers or result lists.
- **`vibemathing/problem-um-ep-563-erd-s-problem-563-79eb471b`** (6 September 2026): a research-harness
  repository whose research records are empty; nothing on the problem.
- **Palomar Registry:** no entry on the problem (full-text search, 2026-12-22).
- **Scope gap remaining open:** nothing in this repository or in the prior work listed proves `erdos_563` or any
  bound with a general dependence of $F$ on $\alpha$ in Lean.

## AI involvement

| Role | Who |
|---|---|
| Lean 4 proofs, search and checker programs | GLM 5.4 (an AI agent), set up and supervised by the author |
| Port to Lean and Mathlib `v4.37.0`, module system, `Erdos563/Upstream.lean`, `Challenge.lean`/`Solution.lean`, metadata, this README | GLM 5.4 |
| Proof-blind statement check (2026-12-22) | an independent AI review session (Gemini), verdict: match, non-vacuous |
| Blind adversarial review (2026-12-22) | an independent AI review session (Gemini), verdict: no objection found |
| Human review | none by a mathematician; the author reviewed the result, the prior-work record and the packaging and authorized publication |

The two reviews were made on the frozen second version of the proofs (Lean `v4.34.1`) and are reproduced in
[`docs/reviews/`](docs/reviews/statement_check_2026-12-22.md); the statement record of the author is
[`docs/statement_comparison.md`](docs/statement_comparison.md). The first version of the proofs had been reviewed
before: that review found no mathematical error and asked for three corrections (the coverage of the table bundle,
the novelty wording, missing `n \ge 2` and `m \ge 2, 3` guards in prose restatements), all made before the second
version was frozen. The blind review of the second version verified the packet's digests, confirmed that all
`142` theorems are audited in the gate log, re-ran both self-tests and the chunk-independence check, and
verified the four classical references. **The kernel checks, not the agents, are what the results rest on.**

## How to verify

Requires [elan](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0`,
Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`), Python 3.8+ and a C compiler.

```sh
./verify.sh
```

`verify.sh` performs, and prints `RESULT: PASS` only if all pass:

1. **Statement identity** (`scripts/check_statements.py`): the six definitions reached by the compared statements
   are identical in `Challenge.lean` and the project files, in the same `variable` and `open` context; the
   `32` statements are identical in `Challenge.lean`, `Solution.lean` and the backing `*_thm` theorems;
   the two upstream definitions are the same text in `Erdos563/Upstream.lean`, `Erdos563/Definitions.lean` and the
   pinned upstream file, whose digest is the one in `NOTICE`. Twelve negative controls must be rejected.
2. **`Challenge.lean`** elaborates with exactly `32` `sorry` warnings (the deliberate statement holes) and
   nothing else.
3. **Build:** the seven proof modules, the bridge, the root module and `Solution` build with zero warnings.
4. **Lean 4 gate** (`scripts/lean_gate.py`, `scripts/lean/GateAudit.lean`): source scan, build, pinned packages,
   `leanchecker` kernel replay of every module, and the out-of-band axiom audit of the `142` theorems of the
   proof files, the 2 bridge identities and the `32` public theorems.
5. **Search programs:** both self-tests (every planted violation caught), the exact small values for $3 \le n \le 8$
   recomputed exhaustively and compared with `data/e563_range_n8.txt`, the independence of the output of the number
   of chunks, and the finite propagation observation.
6. **Checksums:** every file of the repository is listed in `SHA256SUMS` with a matching digest.

GitHub Actions CI ([`verify`](.github/workflows/verify.yml)) runs `bash verify.sh` on every push, tag and pull
request. A push to `main` also runs Palomar's mechanical preflight
([`palomar-preflight`](.github/workflows/palomar-preflight.yml)), which is advisory and is not a registry
submission. `verify.sh` and the gate scripts are part of this repository; a reader who does not want to trust its
author runs the checks with their own copy of the gate. To check only the Lean part: `lake build Erdos563 Solution`,
then `lake comparator --config comparator.json` (Linux; prints `Your solution is okay!`).

## Repository layout

- `Erdos563/Definitions.lean` — the upstream definitions copied verbatim, `edgeCount`, `BalancedCard`.
- `Erdos563/DoubleCount.lean` — the deletion identity, heredity, the constant-count heredity.
- `Erdos563/Structural.lean` — basic structure of `F`, the jump at the top, the plateau at zero, monotonicity,
  the integrality and constant-count obstructions and their instances.
- `Erdos563/Propagation.lean` — `winLo`, `winHi`, the window propagation and its five instances.
- `Erdos563/Ramsey.lean` — Erdős–Szekeres, the `log n / log 4` lower bound, the case `α = 0`.
- `Erdos563/Table.lean` — the explicit colourings (edge counts checked by `decide` over the `m`-subsets) and the
  table of exact small values.
- `Erdos563/Witnesses.lean` — non-vacuity, small values and the propagated windows, by `decide`.
- `Erdos563/Upstream.lean` — the two upstream definitions word for word and the two `rfl` identities.
- `Erdos563.lean` — the root module. `Challenge.lean` — the `32` compared statements with `sorry`, over
  Mathlib only, with the six definitions they reach copied word for word. `Solution.lean` — the `32`
  public theorems, declared from their backing `*_thm` theorems.
- `comparator.json` — names the `32` compared theorems and the permitted axioms.
  `formalization.yaml` — registry metadata (`formalization.yaml` format v0.4).
- `verify.sh`, `scripts/check_statements.py`, `scripts/lean_gate.py`, `scripts/leanlex.py`, `scripts/lean/GateAudit.lean`
  — the one-command check and the gate.
- `tools/e563_profiles.c`, `tools/erdos563_finite_values.py`, `tools/e563_scaling_observation.py` — the enumerator
  and the two check programs; `data/` — their stored outputs.
- `upstream/` — the pinned upstream file, verbatim, with its commit and digest.
- `docs/prior_work_2026-12-22.md`, `docs/statement_comparison.md`, `docs/reviews/` — the dated prior-work search,
  the statement record and the two independent reviews.
- `.github/workflows/verify.yml`, `.github/workflows/palomar-preflight.yml` — CI and the advisory preflight.
- `CITATION.cff`, `LICENSE`, `NOTICE`, `SHA256SUMS` — citation, Apache-2.0 licence, attribution, checksums.

## Verification and review record

- **Version 0.1.0** (2026-12-22): first public version. The proofs, frozen under Lean `v4.34.1`, passed a
  proof-blind statement check and a blind adversarial review by independent AI sessions, with the kernel checks and
  the standalone checkers (`gate: RESULT: PASS` on all `142` theorems, standard axioms only; kernel replay by
  `leanchecker`; a `rfl` bridge against the FormalConjectures package). A first version of the proofs (never published) had three defects of
  coverage, audit coverage and wording (not of mathematics) found by the first review round and fixed before the
  second version was frozen.
- **Port to `v4.37.0` and packaging:** GLM 5.4; checked by the same mechanical gate, the textual identity check and
  the comparator, with no separate statement check and no blind review of these additions: the two reviews cover the
  `v4.34.1` snapshot. No statement and no definition changed.
  **One proof edit:** the unused-tactic linter of Mathlib `v4.37.0` reports a dead branch of `es_aux` (a `first`
  alternative that never applies, with the `have` it was the only user of); the dead branch was removed and the
  kernel checks the edited proof. Undoing the module headers, the `@[expose] public section` lines, the `*_thm`
  names, the five doc-comment edits (three private paths rewritten to the public layout, one added commit note, one
  wording change) and this edit gives the frozen files byte for byte.
- **Version 0.1.1** (2026-12-22): metadata only, after the editorial review of the first registry submission, which
  passed the mechanical verification and the research-interest check and asked for three changes, none of them in
  Lean. (1) The provenance record of `formalization.yaml` is now source-based: the heredity lemma, the exact table
  values and the Erdős–Szekeres bound are cited to their earlier sources (the working report of 27 July 2026, the two
  submissions of 21 December 2026, Erdős–Szekeres 1935) with the relationship `independently-proves`, and the
  window-propagation bounds together with the `n = 8` bracket are described in a provenance entry of their own; the
  package-wide `original-proof` entry is gone. (2) The automation metadata lists every edit that turns the reviewed
  source into the shipped source (the `es_aux` proof edit included, and the doc-comment edits exactly), and
  distinguishes the blind-reviewed `v4.34.1` snapshot from the shipped, mechanically checked `v4.37.0` build. (3) The title no longer reads as a complete exact determination for `n ≤ 8`.
  No Lean file, no comparator configuration and no statement changed; the tag `v0.1.0` is untouched.

## Licence

Apache License, Version 2.0 (see [`LICENSE`](LICENSE)). The pinned upstream definitions are reproduced under the
same licence with attribution in [`NOTICE`](NOTICE).
Contact: open an issue in this repository, or `nmartini.dev@gmail.com`.
