# Erdős Problem #563 (Balanced 2-Colourings of Kₙ): Window-Propagation Bounds, the Values of F(n, α) for n ≤ 8, and a Uniform Window-Death Theorem — Lean 4 Proofs

**Version 0.2.0. Preliminary.** It adds two results to v0.1.1 and changes none of its thirty-two compared
statements: **a uniform window-death theorem** for every odd `D` (the `(D, 2D)` observation of v0.1.1 is now a
theorem, with the lower bound `D + 2 ≤ F(n, α)` for `n ≥ 2D`, `α ≥ (D − 1)/(2D)`, above the Ramsey bound), and
**the last bracketed cell of the `n ≤ 8` table** (`F(8, α) = 7` on `[2/5, 7/15)`), so that all thirty cells are exact.
The v0.1.1 proofs pass the mechanical gate (kernel, kernel replay, axiom audit) and a comparator dry run; the frozen
v0.1.1 proofs were checked by two independent blind AI reviews (a proof-blind statement check and an adversarial
review). The v0.2.0 additions (two new files, twelve new compared theorems) pass the same mechanical gate, the
comparator and the two independent kernels, and were reviewed blind in the same two forms on 2026-12-24: both
reviews found the statements, the definitions, the proofs and the gate records sound and asked for corrections of
wording and packaging only. Those corrections are made in this version: no statement, no definition and no proof
changed, and the reviews were made before them. No human mathematician has reviewed the proofs. Two snapshots are
involved for v0.1.1: the blind reviews were made on the frozen `v4.34.1` source; this repository builds `v4.37.0`,
which differs from it by the module-system port and one proof edit in `es_aux` (recorded below). The asymptotic
statement `erdos_563` stays open and is not claimed.

[Erdős Problem #563](https://www.erdosproblems.com/563) asks whether, for every $0 \le \alpha < 1/2$, the least $m$
such that some red-blue colouring of $K_n$ has more than $\alpha\binom{|X|}{2}$ edges of each colour inside every
vertex set $X$ with $|X| \ge m$ is asymptotic to $c_\alpha \log n$. **The problem is open. This repository does not
settle it and does not touch the asymptotic question.** It contains three things:

1. **Lean 4 proofs, kernel-checked** (`Erdos563/`): structural facts about the function $F(n, \alpha)$ of the
   problem (heredity, the exact criterion for the vacuous value, the plateau at $\alpha = 0$, monotonicity), three
   obstructions, **five explicit finite lower bounds** ($F(n,\alpha) \ge 7, 11, 13, 17, 23$ for
   $n \ge 10, 14, 22, 30, 42$ at stated thresholds of $\alpha$), **the values of $F(n,\alpha)$ for $3 \le n \le 8$**
   (thirty cells; exact, the last one since v0.2.0), the classical lower bound
   $\log n / \log 4 < F(n,\alpha)$ proved from scratch, and **a uniform window-death theorem** (v0.2.0): for
   every odd $D$ the symmetric window of size $D + 1$ at $\alpha = (D-1)/(2D)$ first dies at size $2D$, so
   $D + 2 \le F(n,\alpha)$ for $n \ge 2D$, $\alpha \ge (D-1)/(2D)$; in closed form
   $2\lfloor(1-\alpha)/(1-2\alpha)\rfloor + 1 \le F(n,\alpha)$ for $n \ge 4\lfloor(1-\alpha)/(1-2\alpha)\rfloor - 2$,
   above the Ramsey bound at those sizes. The mathematics is elementary double counting; no new
   mathematics is claimed.
2. **An exhaustive search** (`tools/`, `data/`): every colouring of $K_n$ for $n \le 8$ enumerated by a C program
   and cross-checked by pure Python up to $n = 7$; it finds the values that Lean proves and a finite check of the
   propagation recursion on odd $D \le 399$ that v0.2.0 turns into a theorem for every odd $D$; v0.2.0 adds a
   check program for its own two results.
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
Re-checked on 2026-12-23 ([`docs/prior_work_2026-12-23.md`](docs/prior_work_2026-12-23.md)): a Lean proof of the
exact value of $F(n,\alpha)$ for $\alpha$ within $O(1/n^2)$ of $1/2$ (Ivaj, 22 December 2026) was published in
between; it contains the last cell of the table as one of its instances, and its interval of $\alpha$, within
$O(1/n^2)$ of $1/2$, lies inside the upper tail of the range of $\alpha$ of the uniform window theorem (where that
theorem gives a lower bound constant in $\alpha$ and this one the exact values).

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
occur. There is no `sorry`, `admit` or `native_decide` in the proof files. The nine files of `Erdos563/` hold
`173` theorems; the `44` named below are declared with their public names in `Solution.lean` over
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
$(n, \alpha)$. **What they are not:** a bound with a general dependence of $F$ on $\alpha$: none of these five
theorems says anything of the form $F(n,\alpha) \ge c/(1-2\alpha)$, and none is claimed for them. (The uniform
window theorem below gives such a bound, with $c = 1$; see under **What is not claimed**.)

**The uniform window-death theorem** (v0.2.0, `Erdos563/Symmetric.lean`). For an odd `D = 2k + 1` put
`α₀ = (D − 1)/(2D) = k/(2k + 1)`; the `α₀`-window of size `D + 1 = 2k + 2` is `[k² + k + 1, k² + 2k]`, a symmetric
interval (`a + b = C(D + 1, 2)`). `Erdos563Struct.winLo_symmetric` and `Erdos563Struct.winHi_symmetric` give the two
propagated ends in closed form for every step `i ≤ 2k`: with `t = i / 2` and `u = k + t + 1` the lower end is
`u² − u + t + 1` at the sizes `D + 1 + 2t` and `u² + t + 1` at the sizes `D + 2 + 2t`, the upper end is
`C(D + 1 + i, 2)` minus it; the window loses one integer every two sizes.
`Erdos563Struct.symmetric_window_alive`: it is non-empty up to the size `2D − 1`.
`Erdos563Struct.symmetric_window_death`: at the size `2D` it is empty, by exactly one (`winHi + 1 = winLo`). This is
the `(D, 2D)` observation that v0.1.1 recorded as a finite check, now for every odd `D`.
`Erdos563Struct.F_ge_of_symmetric_window`: `D + 2 ≤ F(n, α)` for every `n ≥ 2D` and `α ≥ (D − 1)/(2D)`. It is the
instance `seven_le_F_of_two_fifths`, `seventeen_le_F`, `twentythree_le_F` of v0.1.1 at `D = 5, 15, 21` and
`five_le_F` at `D = 3`; at `D = 11` it gives `13 ≤ F(n, α)` for `n ≥ 22`, `α ≥ 5/11` (the bound of
`thirteen_le_F` at a lower threshold), and `D = 17` gives `19 ≤ F(n, α)` for `n ≥ 34`, `α ≥ 8/17`.
`Erdos563Struct.F_ge_of_floor`, `Erdos563Struct.F_ge_of_floor_exact`: the same bound with the parameter read off
from `α`: for `α < 1/2` and `k' ≤ (1 − α)/(1 − 2α)`, `2k' + 1 ≤ F(n, α)` once `n ≥ 4k' − 2`; with
`k' = ⌊(1 − α)/(1 − 2α)⌋` this is `2⌊(1 − α)/(1 − 2α)⌋ + 1 ≤ F(n, α)`, tight at `α = 0, 1/3, 2/5, 5/11, 7/15,
10/21` against the instances.
`Erdos563Struct.symmetric_window_beats_ramsey`: `log(4k + 2) / log 4 < 2k + 1 < 2k + 3`, so at the death size
`n = 4k + 2` the window bound `2k + 3` exceeds the Erdős–Szekeres bound `log n / log 4` (`F_gt_log`) by more than
`2`. That is what the Lean theorems give. In fact the excess is more than `k + 2`, since `4k + 2 < 4^(k+1)`; that is
a remark checked by the check program (claim A6), not a Lean theorem here.
`Erdos563Struct.erdos_563_uniform_window_bound` holds five of them in one statement: the death, the non-emptiness
below the size `2D`, the bound in `D`, the bound `F_ge_of_floor` with the parameter `k'` free, and the Ramsey
comparison. The family consists of explicit bounds growing linearly in `n` along `n = 4k + 2`; the only dependence
on `α` it gives is the bound `2⌊(1 − α)/(1 − 2α)⌋ + 1` of order $(1-2\alpha)^{-1}$, weaker than the classical one
(see **What is not claimed**).

**The table for $3 \le n \le 8$** (`Erdos563Struct.erdos_563_exact_small_values`: all thirty cells in one statement;
`Erdos563Struct.F_eight_bounds`: the bracket, kept as in v0.1.1; v0.2.0:
`Erdos563Struct.F_eight_seven_of_two_fifths` closes the bracket and `Erdos563Struct.erdos_563_exact_small_values_complete`
is the table with all thirty cells exact):

| `n` | `[0, 1/3)` | `[1/3, 2/5)` | `[2/5, 7/15)` | `[7/15, 10/21)` | `[10/21, 1/2)` |
|---|---|---|---|---|---|
| 3 | 3 | 4 | 4 | 4 | 4 |
| 4 | 3 | 4 | 4 | 4 | 4 |
| 5 | 3 | 4 | 4 | 4 | 4 |
| 6 | 4 | 5 | 6 | 7 | 7 |
| 7 | 4 | 5 | 6 | 7 | 8 |
| 8 | 4 | 5 | 7 (bracket `6 ≤ F ≤ 7` in `erdos_563_exact_small_values`; exact since v0.2.0) | 7 | 8 |

Every upper bound is an explicit colouring (`Erdos563/Table.lean`) whose $m$-sets have the stated window, checked by
`decide`; every lower bound is one of the general obstructions above. By the heredity theorem nothing else needs to
be checked for a colouring. The cell `F(8, α) = 7` on `[2/5, 7/15)` (v0.2.0, `Erdos563/Eight.lean`): a colouring
witnessing `F(8, α) ≤ 6` would have 7 or 8 red edges in every 6-set; no graph on 8 vertices does
(`Erdos563Struct.no_six_set_window_eight_thm`), by a short argument on degrees: the window `[7, 8]` propagates to
`[14, 14]` edges in the whole graph and `10` or `11` in every 7-set, so every degree is 3 or 4 and exactly four
vertices have degree 4 (`A`) and four degree 3 (`B`); a 6-set without two vertices `u, v` has `14 − d(u) − d(v) + [uv]`
edges, which forces two vertices of `A` to be adjacent and two of `B` not; so every neighbour of a vertex of `B`
lies in `A`, `A` is a clique with 6 edges, and a 6-set made of `A` and two vertices of `B` has at least 12 edges.
`Erdos563Struct.seven_le_F_eight` gives `7 ≤ F(8, α)` for every `α ≥ 2/5`.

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
match between the `44` statements of `Challenge.lean`, `Solution.lean` and the backing theorems is a text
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

- **Search-only values.** The Paley graph on 17 vertices has 1 to 5 edges in every 4-set, so $F(17,\alpha) = 4$
  for $\alpha < 1/6$; that is the classical Greenwood–Gleason graph, and it is **not** formalised here (a Lean
  `decide` over the 2380 four-sets exceeded the memory limit of the computation). (Until v0.1.1 the cell
  $F(8,\alpha) = 7$ on $[2/5, 7/15)$ was also search-only; v0.2.0 proves it.)
- **The finite check of the propagation recursion** (`tools/e563_scaling_observation.py`,
  `data/e563_scaling_observation.txt`): for every odd $D$ with $3 \le D \le 399$, at $\alpha = (D-1)/(2D)$ the
  window of size $D+1$ first dies at size $2D$. In v0.1.1 this was an observation; v0.2.0 proves it for every odd
  $D$ (`Erdos563Struct.symmetric_window_alive`, `Erdos563Struct.symmetric_window_death`). The script stays as the
  finite check of the recursion.
- **The v0.2.0 check program** (`tools/erdos563_window_death.py`, `data/e563_window_death.txt`): the closed forms
  of the two ends against the recursion for every $k \le 199$ and $i \le 2k$ (39800 steps) and by the closed forms
  for $k$ up to $10^6$; the ten polynomial identities and the eight linear facts of the induction step, exactly;
  the bound in closed form on 2192 reduced fractions in $[0, 1/2)$; the exhaustive hereditary search for graphs on
  8 vertices with 7 or 8 edges in every 6-set (12870 on 6 vertices, 11340 on 7, none on 8), its fast tests replayed
  by a slow one; the two counting identities of the Lean proof of the last cell; and the closed form at the six
  thresholds of the v0.1.1 instances (`3, 5, 7, 13, 17, 23` at `α = 0, 1/3, 2/5, 5/11, 7/15, 10/21`).
  `--self-test` plants thirteen
  violations (`data/e563_window_death_selftest.txt`). The Lean proofs do not use this program.

**Trusted base.** This part rests on the C compiler, the C enumerator, CPython, and their agreement up to $n = 7$;
the values for $n = 8$ rest on the C enumerator alone (two runs byte-identical), on their agreement with the
independently computed tables cited under **Prior work**, and on the Lean proofs of the cells that are exact.

## Evidence

| Part | Checked by | Settles | Novelty (as far as found on 2026-12-22) |
|---|---|---|---|
| heredity, the jump, the plateau, monotonicity, the three obstructions, the table for $n \le 8$, the Ramsey lower bound (`Erdos563/`) | lean | own-formulation | first-formalization of known or computed facts; the mathematics is not new |
| the window propagation and its five instances (`Erdos563/Propagation.lean`) | lean | own-formulation | the last three instances (13, 17, 23 for $n \ge 22, 30, 42$) are original-unclaimed; the first two are implied by external tables for $n \le 13$ |
| the exact values for $3 \le n \le 8$, the Paley graph on 17 vertices (`tools/`, `data/`) | computer-assisted-independent | own-formulation | independent-confirmation of tables computed elsewhere; not a numerical record |
| the uniform window-death theorem and the last table cell (`Erdos563/Symmetric.lean`, `Erdos563/Eight.lean`, v0.2.0) | lean | own-formulation | the theorem for every odd $D$ and the closed-form bound in $\alpha$: original-unclaimed (no earlier claim found on 2026-12-23); the cell $F(8,\alpha) = 7$ on $[2/5, 7/15)$: first-formalization at this toolchain of a value that is in computed tables, in a hand proof, and inside the near-half theorem of Ivaj (2026-12-22) |
| the finite check of the propagation recursion (`tools/e563_scaling_observation.py`) and the v0.2.0 checks (`tools/erdos563_window_death.py`) | computer-assisted-shared-tcb | — | finite checks of statements that are Lean theorems |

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
  lower bound with a general dependence of $F$ on $\alpha$ beyond the uniform window family (see *A general
  dependence on $\alpha$ beyond one family* below).
- **A stronger bound than the classical theory.** The five propagation instances are finite lower bounds at
  concrete $(n, \alpha)$; the uniform window theorem is a family of such bounds (see below). Graph discrepancy theory gives more: every 2-colouring of $K_n$ has a vertex set whose
  red edge count differs from half of its edges by $\Omega(m^{3/2})$ (P. Erdős, J. Spencer, *Imbalances in
  k-colorations*, Networks 1 (1971) 379–385; P. Erdős, M. Goldberg, J. Pach, J. Spencer, *Cutting a graph into two
  dissimilar halves*, J. Graph Theory 12 (1988) 121–131). With the heredity theorem this gives
  $F(n,\alpha) = \Omega((1-2\alpha)^{-2})$ once $n$ is large enough relative to $(1-2\alpha)^{-2}$, with an
  unspecified constant: asymptotically stronger in $\alpha$ than anything here. It is not formalised in this
  repository and yields no explicit value at the $(n,\alpha)$ of the five instances. The deletion-averaging behind
  the propagation is itself a classical technique (G. Katona, T. Nemetz, M. Simonovits 1964; P. Erdős, R. Faudree,
  V. T. Sós 1995), and the averaging lemma appears in the working report cited below.
- **The numerical record.** Tables computed outside Lean cover $n \le 13$ (see **Prior work**); they give
  $F(8,\alpha) = 7$ on $[2/5, 7/15)$, which this repository proves since v0.2.0 (and bracketed in v0.1.1), and
  imply the first two propagation bounds through monotonicity in $n$. They are not kernel-checked, and this
  repository does not check them.
- **A general dependence on $\alpha$ beyond one family.** The uniform window theorem is the family
  $D + 2 \le F(n,\alpha)$ for odd $D$, $n \ge 2D$, $\alpha \ge (D-1)/(2D)$, with its closed form
  $2\lfloor(1-\alpha)/(1-2\alpha)\rfloor + 1 \le F(n,\alpha)$ for $n \ge 4\lfloor(1-\alpha)/(1-2\alpha)\rfloor - 2$
  and $\alpha < 1/2$; this is more than $1/(1-2\alpha)$, a dependence of order $(1-2\alpha)^{-1}$ (a remark, not a
  Lean theorem here). The classical discrepancy bound $\Omega((1-2\alpha)^{-2})$ is stronger in $\alpha$ and is not
  formalised here.
- **$F(17,\alpha) = 4$ for $\alpha < 1/6$** (Paley graph): search only.
- **Attainability.** The propagated windows that survive are not known to be attainable: the propagation is an
  obstruction, not a construction.
- **Human review.** None of the proofs has been reviewed by a human mathematician.

## Prior work

Checked on **2026-12-23** (the day before the v0.2.0 release) and on **2026-12-22** (the day of the v0.1 release) across [`erdosproblems.com/563`](https://www.erdosproblems.com/563),
the [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems) database, `erdosproblemaday.com`,
`google-deepmind/formal-conjectures` (file, commits, pull requests and issues), GitHub repository and code search,
the Palomar Registry (full-text search and feed), arXiv, Zenodo and the OEIS. The full table of the search and what
was read is in [`docs/prior_work_2026-12-22.md`](docs/prior_work_2026-12-22.md) and
[`docs/prior_work_2026-12-23.md`](docs/prior_work_2026-12-23.md). These were not complete literature searches; the
optional web-search hook could not be read on either day.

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
  $4, 5, 7, 8$, which agrees with the $n = 8$ row of the table of this repository; its value 7 on $[2/5, 10/21)$,
  obtained by computation and by a hand proof, covers the cell $[2/5, 7/15)$ that this repository bracketed in
  v0.1.1 and proves in Lean since v0.2.0. Read from the submission page and the write-up; the programs were not run;
  not checked here.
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
- **Ivaj, 22 December 2026** ([submission](https://erdosproblemaday.com/submission/wp6psw),
  [repository](https://github.com/Ivaj1/erdos-563-near-half); verified by the site's review of 22/23 December
  2026). The exact $F(n,\alpha)$ for every $n \ge 6$ on an interval $[1/2 - c/n^2, 1/2)$, in Lean 4 v4.37.1
  (`Erdos563.F_near_half`), found and formalised by an AI agent at the author's request. At $n = 8$ it gives
  $F = n - 1 = 7$ on $[2/5, 10/21)$, which contains the last cell of the table of this repository; the Lean proof of
  that cell here (v0.2.0) is independent and was written after this entry was read. Its range of $\alpha$ is not
  disjoint from that of the uniform window theorem: the near-half interval $[1/2 - c/n^2, 1/2)$ lies inside the
  upper tail of the range of that theorem, since for every odd $D$ with $2D \le n$ it is contained in
  $[(D-1)/(2D), 1/2)$ (as $1/(2D) \ge 1/n > c/n^2$); there the window theorem gives only the lower bound $D + 2$,
  constant in $\alpha$, and this entry the exact values. At the death size $n = 2D$ the threshold
  $(D-1)/(2D) = 1/2 - 1/n$ lies below the interval of this entry, as does every fixed $\alpha < 1/2$ once $n$ is
  large enough: there the window theorem applies and this entry says nothing. Neither statement implies the other.
  Read from the submission page and the README on 2026-12-23; the programs were not run; not checked here.
- **Palomar Registry:** `PALOMAR-2026-12-22-000178` (this repository, v0.1.1); no other entry on the problem
  (full-text search, 2026-12-23).
- **Scope gap remaining open:** nothing in this repository or in the prior work listed proves `erdos_563`. The
  only Lean bounds on $F$ with a dependence on $\alpha$ are the near-half theorem of Ivaj (within $O(1/n^2)$ of
  $1/2$) and the uniform window family of v0.2.0; no earlier claim of the window-death statement for every odd
  $D$ was found on 2026-12-23 (v0.1.1 had recorded it as a finite observation).

## AI involvement

| Role | Who |
|---|---|
| Lean 4 proofs, search and checker programs | GLM 5.4 (an AI agent), set up and supervised by the author |
| Port to Lean and Mathlib `v4.37.0`, module system, `Erdos563/Upstream.lean`, `Challenge.lean`/`Solution.lean`, metadata, this README | GLM 5.4 |
| Proof-blind statement check (2026-12-22) | an independent AI review session (Gemini), verdict: match, non-vacuous |
| Blind adversarial review (2026-12-22) | an independent AI review session (Gemini), verdict: no objection found |
| v0.2.0: `Erdos563/Symmetric.lean`, `Erdos563/Eight.lean`, their check program, the twelve new compared theorems, this README and the metadata (2026-12-23/24) | GLM 5.4 (an AI agent); mechanical gate, comparator and two independent kernels |
| Proof-blind statement check of the v0.2.0 additions (2026-12-24) | an independent AI review session (Gemini), verdict: all 44 statements and 6 definitions match and are non-vacuous, no Lean statement or proof needs a change; local fixes needed (docstring and prose wording) |
| Blind adversarial review of the v0.2.0 additions (2026-12-24) | an independent AI review session (Gemini), verdict: mathematics, Lean proofs, gate records, metadata schema and kernel replays sound; local corrections needed (wording and packaging) |
| Wording and packaging corrections after these two reviews (2026-12-24) | GLM 5.4 (an AI agent); no statement, no definition and no proof of a named theorem changed; the corrected tree passes the same mechanical gate, comparator and two kernels; the corrected wording was not reviewed again |
| Human review | none by a mathematician; the author reviewed the result, the prior-work record and the packaging and authorized publication |

The two reviews of 2026-12-22 were made on the frozen second version of the proofs (Lean `v4.34.1`) and are
reproduced in [`docs/reviews/`](docs/reviews/statement_check_2026-12-22.md); the two reviews of the v0.2.0
additions (2026-12-24) are described in [`docs/v020_changes.md`](docs/v020_changes.md) and not reproduced; the statement record of the author is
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
   `44` statements are identical in `Challenge.lean`, `Solution.lean` and the backing `*_thm` theorems;
   the two upstream definitions are the same text in `Erdos563/Upstream.lean`, `Erdos563/Definitions.lean` and the
   pinned upstream file, whose digest is the one in `NOTICE`. Twelve negative controls must be rejected.
2. **`Challenge.lean`** elaborates with exactly `44` `sorry` warnings (the deliberate statement holes) and
   nothing else.
3. **Build:** the nine proof modules, the bridge, the root module and `Solution` build with zero warnings.
4. **Lean 4 gate** (`scripts/lean_gate.py`, `scripts/lean/GateAudit.lean`): source scan, build, pinned packages,
   `leanchecker` kernel replay of every module, and the out-of-band axiom audit of the `173` theorems of the
   proof files, the 2 bridge identities and the `44` public theorems.
5. **Search programs:** the three self-tests (every planted violation caught), the exact small values for $3 \le n \le 8$
   recomputed exhaustively and compared with `data/e563_range_n8.txt`, the independence of the output of the number
   of chunks, the finite check of the propagation recursion, and the v0.2.0 checks against `data/e563_window_death.txt`.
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
- `Erdos563/Symmetric.lean` — (v0.2.0) the closed forms of the symmetric window, the exact death size `2D`, the
  uniform lower bound on `F`, its closed form in `\alpha`, the comparison with Ramsey.
- `Erdos563/Eight.lean` — (v0.2.0) the last table cell: neighbours and edge counts, no graph on 8 vertices with
  7 or 8 edges in every 6-set, `F(8, \alpha) = 7` on `[2/5, 7/15)`, the complete table.
- `Erdos563/Upstream.lean` — the two upstream definitions word for word and the two `rfl` identities.
- `Erdos563.lean` — the root module. `Challenge.lean` — the `44` compared statements with `sorry`, over
  Mathlib only, with the six definitions they reach copied word for word. `Solution.lean` — the `44`
  public theorems, declared from their backing `*_thm` theorems.
- `comparator.json` — names the `44` compared theorems and the permitted axioms.
  `formalization.yaml` — registry metadata (`formalization.yaml` format v0.4).
- `verify.sh`, `scripts/check_statements.py`, `scripts/lean_gate.py`, `scripts/leanlex.py`, `scripts/lean/GateAudit.lean`
  — the one-command check and the gate.
- `tools/e563_profiles.c`, `tools/erdos563_finite_values.py`, `tools/e563_scaling_observation.py`,
  `tools/erdos563_window_death.py` — the enumerator and the three check programs; `data/` — their stored outputs.
- `upstream/` — the pinned upstream file, verbatim, with its commit and digest.
- `docs/prior_work_2026-12-22.md`, `docs/prior_work_2026-12-23.md`, `docs/statement_comparison.md`,
  `docs/v020_changes.md`, `docs/reviews/` — the dated prior-work searches, the statement record, the v0.2.0
  change record and the two independent reviews.
- `.github/workflows/verify.yml`, `.github/workflows/palomar-preflight.yml` — CI and the advisory preflight.
- `CITATION.cff`, `LICENSE`, `NOTICE`, `SHA256SUMS` — citation, Apache-2.0 licence, attribution, checksums.

## Verification and review record

- **Version 0.2.0** (2026-12-24): two new proof files, `Erdos563/Symmetric.lean` and `Erdos563/Eight.lean`, twelve new
  compared theorems (44 in all), one new check program, and the metadata; no statement and no definition of v0.1.1
  changed. The uniform window-death theorem for every odd `D` (`erdos_563_uniform_window_bound` and its parts) and
  the last bracketed cell of the table (`F(8, α) = 7` on `[2/5, 7/15)`, `erdos_563_exact_small_values_complete`).
  Checked by the mechanical gate (`gate: RESULT: PASS` on the `173` theorems of the proof files, the 2 bridge
  identities and the `44` public theorems; kernel replay by `leanchecker`), the comparator and the two independent
  kernels `con-ron` and `nanoda`; the record is in [`docs/v020_changes.md`](docs/v020_changes.md). On 2026-12-24
  the additions were reviewed blind by a proof-blind statement check and an adversarial review (independent AI
  sessions): statements, definitions, proofs and gate records sound; corrections of wording and packaging only,
  made on the same day and listed in `docs/v020_changes.md`, with the corrected tree passing the same checks; the
  reviews were made before the corrections. The prior-work search was repeated on 2026-12-23.
- **Version 0.1.0** (2026-12-22): first public version. The proofs, frozen under Lean `v4.34.1`, passed a
  proof-blind statement check and a blind adversarial review by independent AI sessions, with the kernel checks and
  the standalone checkers (`gate: RESULT: PASS` on all `142` theorems, standard axioms only; kernel replay by
  `leanchecker`; a `rfl` bridge against the FormalConjectures package). A first version of the proofs (never published) had three defects of
  coverage, audit coverage and wording (not of mathematics) found by the first review round and fixed before the
  second version was frozen.
- **Port to `v4.37.0` and packaging:** GLM 5.4; checked by the same mechanical gate, the textual identity check and
  the comparator, with no separate statement check and no blind review of the port itself: the two reviews of
  2026-12-22 cover the `v4.34.1` snapshot, and the statement check of 2026-12-24 compares all 44 statements in
  `Challenge.lean`, `Solution.lean` and the project files at `v4.37.0`. No statement and no definition changed.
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
