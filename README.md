# Erdős Problem #563 (Balanced 2-Colourings of Kₙ): Window-Propagation Lower Bounds, the Values of F(n, α) for n ≤ 8, a Uniform Window-Death Theorem, the Three Window Regimes, a Second-Moment Lower Bound, and a Lower Bound of Order log n with a Constant Depending on α — Lean 4 Proofs

**Version 0.4.0. Preliminary.** It adds one result to v0.3.0 and changes none of its sixty compared statements:
**a lower bound of order `log n` whose constant depends on `α`.** The lower bounds of the earlier versions that
grow with `n` all come from Erdős–Szekeres (`log n / log 4 < F(n, α)`, whatever `α`); the bounds of the earlier
versions that depend on `α` are constants in `n`. The new file `Erdos563/Shift.lean` splits the vertex set at a
vertex: if every `k`-set of a vertex set `S` has between `a` and `b` edges, then for every vertex `v` of `S` the
`(k − 1)`-sets of `S ∖ {v}` inside the neighbourhood of `v` have between `a − (k − 1)` and `b − (k − 1)` edges and
those outside it between `a` and `b` edges (`window_shift`); `t` steps of this give
`S.card < 2^(2k − t − 2)` whenever the largest shift `binom k 2 − binom (k − t) 2` stays below `a` and
`b + 1 ≤ binom (k − t) 2` (`card_lt_two_pow_of_window`), with a sharper explicit sum bound
(`card_lt_sum_of_window`) whose leaf term is an asymmetric Erdős–Szekeres bound (`card_lt_choose_of_window`).
Hence `m < F(n, α)` once `2^(2m − t − 2) ≤ n` for a depth `t` with `t + 2 ≤ m` and
`(1 − α) binom m 2 + 1 ≤ binom (m − t) 2` (`F_gt_of_shift`); in closed form `m < F(n, α)` once
`2^(m + ⌈√(1 − α) m⌉ − 1) ≤ n` and `⌈√(1 − α) m⌉ + 1 ≤ m` (`F_gt_of_sqrt`); and in logarithmic form, for
`0 < α < 1/2` and `2^((⌈4/α⌉ + 1)(1 + √(1 − α))) ≤ n`, `⌊log n / log 2 / (1 + √(1 − α))⌋ ≤ F(n, α)`
(`F_ge_log_sqrt`): the constant `1/(1 + √(1 − α))` in base `2`, strictly larger than `1/2` for every
`α ∈ (0, 1/2)`, and `log n / log 4 + 1 < F(n, α)` once `2^(4(1 + √(1 − α))/(1 − √(1 − α))) ≤ n`
(`F_gt_log_of_alpha`). The thresholds are explicit and are not meant to be sharp. Eleven new compared theorems
(71 in all) and four new definitions. **The v0.4.0 additions pass the mechanical gate (kernel, kernel replay, axiom
audit), the comparator dry run and the two independent kernels, and were reviewed blind on 2026-12-25 in the same two
forms as v0.2.0 and v0.3.0: the statement check found all 71 statements and 13 definitions identical in the three
places, faithful to the problem and non-vacuous; the adversarial review found no mathematical or kernel objection;
both asked for corrections of wording, metadata and packaging only, which are made in this version (no Lean
statement, definition or proof body changed; the only Lean edit is a docstring of `Challenge.lean`).** Every claim was tested with that check program (`tools/erdos563_shift_recursion.py`; seven planted
violations rejected) before it was written in Lean, and the prior-work search was repeated on 2026-12-25 with the
structured record of `erdosledger.com` included, which lists no claim on the problem. That search also lists a third-party manuscript (a public repository, 24–25 December 2026; not refereed, not formalised) that claims a stronger explicit bound of the same kind, `F(n, α) ≥ 1 + ⌊(⌊log n / log 2⌋ + 1)/(1 − √α + √(1 − α))⌋`:
**the bound of v0.4.0 is therefore not the first explicit constant depending on `α`, but, as far as found, the first
one checked by a proof assistant**, and it is weaker than that claim for every `α > 0` (see **Prior work**). The
mathematics is elementary (Erdős–Szekeres and a recursion over a vertex split); no new mathematics is claimed beyond
the statements. The earlier
versions: **v0.3.0** added two results to v0.2.0 and changed none of its forty-four compared
statements: **the exact three-regime dichotomy of a symmetric window** under the deletion-identity propagation
(dying, subcritical, supercritical, with the exact death size; the three regimes are those of the initially nonempty
symmetric windows, and the windows of both surviving regimes stay non-empty at every size), which shows that the
window-propagation method of v0.1.1–v0.2.0 proves `m < F(n, α)` exactly through a dying `α`-window — an `α`-window
that is empty at its own size, as at `m = 3`, `α = 1/3`, is an obstruction without any propagation step — so that its
constant `1` in `(1 − 2α)⁻¹` is the ceiling of that method; and **a second-moment obstruction in the subcritical range**, which gives
`m < F(n, α)` there for `m ≥ 10` and `n ≥ 100(10m + 1)` and hence `⌊2/(1 − 2α)⌋ < F(n, α)` for `⌊2/(1 − 2α)⌋ ≥ 10`
(that is, for `2/5 ≤ α < 1/2`) and `n ≥ 100(10⌊2/(1 − 2α)⌋ + 1)`: the constant `2` in `(1 − 2α)⁻¹`. The v0.3.0 additions
(three new files, sixteen new compared theorems) pass the mechanical gate (kernel, kernel replay, axiom audit), the
comparator dry run and the two independent kernels, and were reviewed blind on 2026-12-25 in the same two forms as
v0.2.0 (a proof-blind statement check and an adversarial review): between them they cover the sixty statements and
the nine definitions (match, non-vacuous), the proofs, the Gate-0 record, the metadata, the prior-work record and the
kernel replays, and both asked for corrections of docstrings, wording and packaging only. Those corrections were made
in v0.3.0: no Lean statement, no definition and no proof body changed, and the reviews were made before them.
The mathematics is elementary: a step of the recursion is one division, and the second-order argument is a count of
pairs of edges with Cauchy–Schwarz; no new mathematics is claimed. The earlier versions: the v0.1.1 proofs pass the
mechanical gate and a comparator dry run, and the frozen v0.1.1 proofs were checked by two independent blind AI
reviews (a proof-blind statement check and an adversarial review). The v0.2.0 additions (two new files, twelve new compared theorems) pass
the same mechanical gate, the comparator and the two independent kernels, and were reviewed blind in the same two
forms on 2026-12-24: both reviews found the statements, the definitions, the proofs and the gate records sound and
asked for corrections of wording and packaging only; those corrections are made in v0.2.0 and kept here: no
statement, no definition and no proof changed, and the reviews were made before them. No human mathematician has
reviewed the proofs. Two snapshots are involved for v0.1.1: the blind reviews were made on the frozen `v4.34.1`
source; this repository builds `v4.37.0`, which differs from it by the module-system port and one proof edit in
`es_aux` (recorded below). The asymptotic statement `erdos_563` stays open and is not claimed.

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
   above the Ramsey bound at those sizes; and **(v0.3.0)** the exact three-regime dichotomy of every symmetric
   window (dying / subcritical / supercritical), and the second-moment obstruction in the subcritical range:
   $\lfloor 2/(1-2\alpha)\rfloor < F(n,\alpha)$ for $\lfloor 2/(1-2\alpha)\rfloor \ge 10$ and
   $n \ge 100(10\lfloor 2/(1-2\alpha)\rfloor + 1)$, against
   $2\lfloor(1-\alpha)/(1-2\alpha)\rfloor + 1 \le F(n,\alpha)$ of v0.2.0; and **(v0.4.0)** a lower bound of
   order $\log n$ with a constant depending on $\alpha$: $\lfloor \log n / \log 2 / (1 + \sqrt{1-\alpha}) \rfloor \le F(n,\alpha)$
   for $0 < \alpha < 1/2$ and $2^{(\lceil 4/\alpha \rceil + 1)(1 + \sqrt{1-\alpha})} \le n$
   (`F_ge_log_sqrt`), against the Erdős–Szekeres bound $\log n / \log 4 < F(n,\alpha)$, with the explicit
   power-of-two bounds `F_gt_of_shift` and `F_gt_of_sqrt` behind it. The mathematics is elementary combinatorics
   (double counting; in v0.3.0, a count of pairs of edges with Cauchy–Schwarz; in v0.4.0, Erdős–Szekeres and a
   recursion over a vertex split); no new mathematics is claimed beyond the statements.
2. **An exhaustive search** (`tools/`, `data/`): every colouring of $K_n$ for $n \le 8$ enumerated by a C program
   and cross-checked by pure Python up to $n = 7$; it finds the values that Lean proves and a finite check of the
   propagation recursion on odd $D \le 399$ that v0.2.0 turns into a theorem for every odd $D$; v0.2.0 adds a
   check program for its own two results; v0.3.0 adds one for the three window regimes and the second-moment
   identities; v0.4.0 adds one for the shifted-window recursion, its closed form and its bounds.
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
occur. There is no `sorry`, `admit` or `native_decide` in the proof files. The thirteen proof files of `Erdos563/` hold
`269` theorems; the `71` named below are declared with their public names in `Solution.lean` over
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
window theorem below and the dichotomy of v0.3.0 give such a bound, with $c = 1$; the second-moment bound of
v0.3.0 gives it with $c = 2$ for much larger $n$; see under **What is not claimed**.)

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

**The three regimes of a symmetric window** (v0.3.0, `Erdos563/Regimes.lean`). An `α`-window is symmetric: for
`0 ≤ α` and `m ≥ 3` every integer `e` with `α·C(m,2) < e < (1 − α)·C(m,2)` lies in `[f + 1, C(m,2) − f − 1]`, where
`f = ⌊α·C(m,2)⌋` (`Erdos563Struct.window_of_alpha`), and a window `[a, b]` with `a + b = C(m,2)` of width
`σ = b − a` stays symmetric under the propagation: `winLo m a i + winHi m b i = C(m + i, 2)` at every step `i`
(`Erdos563Struct.winLo_add_winHi`), so its propagated window is described by its width alone. The behaviour depends
only on `m` and `σ`, and there are exactly three regimes:

| regime | condition | what the Lean theorems say |
|---|---|---|
| dying | `σ < ⌊m/2⌋` | the window is empty at the size `m + 2σ + 1` (`m = 2k + 1`, `σ ≤ k − 1`: `Erdos563Struct.dying_window_odd`) or `m + 2σ + 2` (`m = 2k + 2`, `σ ≤ k`: `Erdos563Struct.dying_window_even`), by exactly one (`winHi + 1 = winLo`); the auxiliary `dying_from_odd` gives the width `σ − t` at the sizes `m + 2t` and `σ − t − 1` one size later, so the window is non-empty at every earlier size |
| subcritical | `⌊m/2⌋ ≤ σ ≤ m − 2` | the width is `σ + t` at the sizes `m + 2t` (even `m`: `m + 1 + 2t`) and `σ + t + 1` one size later, and the window is non-empty at every size (`Erdos563Struct.subcritical_window_odd`, `Erdos563Struct.subcritical_window_even`) |
| supercritical | `σ ≥ m − 1` | non-empty at every size, and the width at the size `m + i` is at least `m + i − 1` (`Erdos563Struct.supercritical_window`) |

So the death criterion `F_gt_of_window_dead` of v0.1.1 applies to an initially nonempty symmetric window exactly in
the dying regime, and the windows of the other two regimes never die: the window-propagation method proves
`m < F(n, α)` through a dying `α`-window and through no other. An `α`-window that is empty at its own size (as at
`m = 3`, `α = 1/3`, where no integer lies strictly between `1` and `2`) is an obstruction without any propagation
step (`F_gt_of_no_integer`); the three-regime statements classify the initially nonempty windows.
`Erdos563Struct.F_gt_of_dichotomy`: for `m ≥ 3`, if every integer strictly inside the `α`-window of size `m` lies
in `[f + 1, C(m,2) − f − 1]` and the width `σ = C(m,2) − 2f − 2` satisfies `2σ < 2⌊m/2⌋`, then `m < F(n, α)` once
`n ≥ m + 2σ + 2` (for `0 ≤ α` the hypothesis on the integers is `window_of_alpha`; for `α < 0` the `α`-window is all
of `[0, C(m,2)]` and the hypothesis fails). In terms of `α`, `Erdos563Struct.F_ge_of_dichotomy`: `0 ≤ α`, `m ≥ 3`,
`(1 − 2α)·C(m,2) ≤ ⌊m/2⌋` and `n ≥ m + 2⌊m/2⌋` imply `m < F(n, α)`. Since `C(m,2) = m(m − 1)/2`, the last
condition is `(1 − 2α)(m − 1) ≤ 1` for even `m` and `(1 − 2α)·m ≤ 1` for odd `m`: in both cases it gives
`m < F(n, α)` at least throughout `m ≤ 1/(1 − 2α)`, and for even `m` throughout `m ≤ 1 + 1/(1 − 2α)` (with `m ≥ 3`):
a dependence of order $(1-2\alpha)^{-1}$ with the constant `1`, in one statement for every `α`. The uniform family of v0.2.0 is the case `m = D + 1` with `D` odd, read at the
threshold `α = (D − 1)/(2D)`: the *threshold interval* has the width `σ = (D − 3)/2` and dies at the size `2D`, and
`F_gt_of_dichotomy` needs `n ≥ m + 2σ + 2 = 2D`, the death size of v0.2.0. For a larger `α` the actual `α`-window of
the same size is contained in the threshold interval (the window shrinks as `α` grows), so it dies no later than the
threshold interval: at `D = 7` the threshold interval is `[13, 15]` at the size `8` and first becomes empty at the size
`14`, while at `α = 13/28` the window is `[14, 14]` and is empty from the size `10` on. The uniform bound applies
throughout `α ≥ (D − 1)/(2D)` because it argues on the threshold interval, which contains the admissible counts of
every larger `α`. **What this is:** the exact range of validity of the window method: constant `1` in
$(1-2\alpha)^{-1}$ is its ceiling, since no subcritical or supercritical window ever dies. **What it is not:** a
better constant; that needs the second moment.

**The second-moment obstruction: the constant `2`** (v0.3.0, `Erdos563/Variance.lean`, `Erdos563/Subcritical.lean`).
In the subcritical range the propagated window never dies, so the first-order argument gives nothing; the second
moment of the edge counts of the `j`-subsets does. Write `E` for the number of red edges of the colouring (the graph
`G` on `Fin n`), `T = ∑_v deg(v)(deg(v) − 1)`, `N₂ = n(n − 1)`, `J₂ = j(j − 1)`, and
`Q = ∑_{|X| = j} (N₂ e(X) − J₂ E)²` (`Erdos563Struct.Q`).

| Declaration | Statement |
|---|---|
| `Erdos563Struct.sum_edgeCount_sq_subsets` | `j ≥ 4`: `∑ e(X)² = E·C(n − 2, j − 2) + T·C(n − 3, j − 3) + (E² − E − T)·C(n − 4, j − 4)`. The ordered pairs of edges are counted by the size of their union: `2` (the same edge), `3` (two adjacent edges, `Erdos563Struct.adjacentPairs`, of which there are `T`) or `4` (two disjoint edges, `E² − E − T` of them). |
| `Erdos563Struct.cauchy_degrees` | `4E² ≤ n·T + 2nE`: Cauchy–Schwarz on the degrees, whose sum is `2E`. |
| `Erdos563Struct.Q_identity` | `4 ≤ j ≤ n − 1`: `(n − 2)(n − 3)·Q = N₂·C(n − 2, j − 2)·(n − j)(n − j − 1)·E·(N₂ − 2E) + C(n, j)·J₂·(j − 2)(n − j)(n − 1)·(nT + 2nE − 4E²)`. An exact identity. |
| `Erdos563Struct.Q_lower` | `j ≥ 4`: `N₂·C(n − 2, j − 2)·(n − j)(n − j − 1)·E·(N₂ − 2E) ≤ (n − 2)(n − 3)·Q`: the identity and `cauchy_degrees`. |
| `Erdos563Struct.Q_upper` | If every `j`-set has `2e(X)` within `σj` of `C(j,2)` and `2E` lies within `σn` of `C(n,2)`: `4·J₂·Q ≤ N₂·C(n − 2, j − 2)·(N₂σj + J₂σn)²`. |
| `Erdos563Struct.C6_inequality` | For `m ≥ 10`, `j = 10m + 1`, `n ≥ 100j`, `2σj ≤ j + m − 3`, `2σn ≤ n + m − 3`: `2(n − 2)(n − 3)(N₂σj + J₂σn)² < J₂(n − j)(n − j − 1)(N₂² − 4σn²)`. An inequality between integers, with no graph in it. |

The argument: suppose a colouring of `K_n` is balanced at the threshold `m`, and the `α`-window of size `m` is a
symmetric window `[a, b]` of width `σ` with `⌊m/2⌋ ≤ σ ≤ m − 2`. By `edgeCount_in_propagated_window` every `j`-set
lies in the propagated window at the size `j`, and the whole graph in the one at the size `n`; in the subcritical
regime those windows have widths `σj`, `σn` with `2σj ≤ j + m − 3` and `2σn ≤ n + m − 3` (`width_bound_subcritical`).
`Q_lower` and `Q_upper` sandwich `Q`, and the window of `E` gives `N₂² − 4σn² ≤ 8E(N₂ − 2E)` (`E_bound_of_window`);
multiplied out, the two bounds on `Q` force `J₂(n − j)(n − j − 1)(N₂² − 4σn²) ≤ 2(n − 2)(n − 3)(N₂σj + J₂σn)²`
(`false_of_bounds_of_variance`), which `C6_inequality` denies at `j = 10m + 1`, `n ≥ 100j` (`m ≥ 10`)
(`false_of_subcritical_windows` puts the pieces together; it is not a compared theorem). Hence:

* `Erdos563Struct.F_gt_of_subcritical`: for `0 ≤ α`, `m ≥ 10`, `n ≥ 100(10m + 1)`, if the `α`-window of size `m`
  has the width `σ = C(m,2) − 2⌊α·C(m,2)⌋ − 2` with `⌊m/2⌋ ≤ σ ≤ m − 2`, then `m < F(n, α)`: the whole subcritical
  range.
* `Erdos563Struct.F_gt_of_delta`: the same when `⌊m/2⌋ + 2 ≤ (1 − 2α)·C(m,2) ≤ m − 1` (a range slightly narrower than
  the subcritical one, an effect of the floors).
* `Erdos563Struct.F_gt_of_floor_two_delta`: for `0 ≤ α < 1/2` with `m = ⌊2/(1 − 2α)⌋ ≥ 10` and `n ≥ 100(10m + 1)`:
  `m < F(n, α)`, i.e. `F(n, α) > 2/(1 − 2α)`.

That is what the Lean theorems give. Against v0.2.0: `2⌊(1 − α)/(1 − 2α)⌋ + 1 ≤ F(n, α)` for
`n ≥ 4⌊(1 − α)/(1 − 2α)⌋ − 2` is of order $(1-2\alpha)^{-1}$ with the constant `1`; v0.3.0 gives the constant `2`,
for `n ≥ 100(10⌊2/(1 − 2α)⌋ + 1)`. At `α = 2/5`: `7 ≤ F(n, 2/5)` for `n ≥ 10` (v0.2.0), and `11 ≤ F(n, 2/5)` for
`n ≥ 10100` (v0.3.0). At `α = 11/25`: `9 ≤ F(n, α)` for `n ≥ 14`, and `17 ≤ F(n, α)` for `n ≥ 16100`. At
`n = 100(10m + 1)` the Erdős–Szekeres bound `log n / log 4` of this repository is below `m − 3`, since
`100(10m + 1) < 4^{m − 3}` for `m ≥ 10` (an elementary remark, not a Lean theorem here), against the bound `m + 1`
of this section. The threshold `n ≥ 100(10m + 1)` is the one the proof reaches by crude estimates; it is not meant
to be sharp. **What this is:** a uniform lower bound on `F(n, α)` of order $(1-2\alpha)^{-1}$ with the constant
`2`, by an exact second-moment identity, Cauchy–Schwarz and an integer inequality. **What it is not:** a bound with
the classical dependence $(1-2\alpha)^{-2}$ (see **What is not claimed**), a statement about the `n` below
`100(10m + 1)`, or new mathematics: a second-moment count with Cauchy–Schwarz is a standard technique of
discrepancy arguments.

**The shifted-window recursion: a lower bound of order `log n` with a constant depending on `α`** (v0.4.0,
`Erdos563/Shift.lean`). A window `[a, b]` at size `k` on a vertex set `S` is the property that every `k` vertices
of `S` have between `a` and `b` edges. The lower bounds above that grow with `n` come from Erdős–Szekeres and have
a constant that does not depend on `α` (`F_gt_log`); the bounds above that depend on `α` are constants in `n`.
The recursion splits `S` at a vertex `v`: the `k`-sets `Y ∪ {v}` with `Y` inside the neighbourhood of `v` have
`e(Y) + (k − 1)` edges and those with `Y` outside it have `e(Y)` edges (`edgeCount_eq_erase_add_nbrCount`).

| Declaration | Statement |
|---|---|
| `Erdos563Struct.window_shift` | **The neighbourhood split.** If every `k`-set of `S` (`2 ≤ k`) has between `a` and `b` edges and `v ∈ S`, then the `(k − 1)`-sets of `S ∖ {v}` whose vertices are all neighbours of `v` have between `a − (k − 1)` and `b − (k − 1)` edges, and the `(k − 1)`-sets of `S ∖ {v}` with no neighbour of `v` have between `a` and `b` edges. |
| `Erdos563Struct.card_lt_choose_of_window` | **The leaf bound** (an asymmetric Erdős–Szekeres bound, from `es_aux`). If every `k`-set of `S` has between `a` and `b` edges, with `1 ≤ a`, `b + 1 ≤ binom k 2` and `b < binom l 2` for some `l ≤ k`, then `S` has fewer than `binom (k + l − 2) (k − 1)` vertices: Erdős–Szekeres gives an `l`-clique (too many edges inside any `k`-set containing it) or an independent `k`-set (too few). With `l = k` this is `S.card < 4^(k − 1)`. |
| `Erdos563Struct.leafSize_choose_two_gt`, `leafSize_pred_choose_two_le` | `leafSize b = (⌊√(8b + 1)⌋ + 3)/2` is the least `l` with `binom l 2 > b`. |
| `Erdos563Struct.card_lt_sum_of_window` | **The recursion with the sum bound.** If every `k`-set of `S` has between `a` and `b` edges, `binom k 2 − binom (k − t) 2 + 1 ≤ a` and `b + 1 ≤ binom (k − t) 2`, then `S.card < sumBound (k − t) t b = ∑_{r ≤ t} binom t r · leafBound (k − t) (b − minShift (k − t) r)`, where `leafBound k b = binom (k + leafSize b − 2) (k − 1)` and `minShift k r = r k + r(r − 1)/2` is the least total shift of a path with `r` red steps: over the number `r` of "red" steps (into the neighbourhood), the leaf bound for the upper end `b` shifted by the least possible amount. |
| `Erdos563Struct.card_lt_two_pow_of_window` | **The readable form.** Under the same hypotheses `S.card < 2^(2k − t − 2)`, which is below the Erdős–Szekeres bound `4^(k − 1)` as soon as `t ≥ 1`. |
| `Erdos563Struct.F_gt_of_shift` | For `0 ≤ α`, `t + 2 ≤ m`, `(1 − α)·binom m 2 + 1 ≤ binom (m − t) 2` and `2^(2m − t − 2) ≤ n`: `m < F(n, α)`. The largest admissible depth is the one to use. |
| `Erdos563Struct.F_gt_of_sqrt` | **The closed form.** For `0 ≤ α < 1/2`, `2 ≤ m`, `⌈√(1 − α) m⌉ + 1 ≤ m` and `2^(m + ⌈√(1 − α) m⌉ − 1) ≤ n`: `m < F(n, α)` (the depth `t = m − ⌈√(1 − α) m⌉ − 1` is admissible). |
| `Erdos563Struct.F_ge_log_sqrt` | **The log form.** For `0 < α < 1/2` and `2^((⌈4/α⌉ + 1)(1 + √(1 − α))) ≤ n`: `⌊log n / log 2 / (1 + √(1 − α))⌋ ≤ F(n, α)`. |
| `Erdos563Struct.F_gt_log_of_alpha` | **Strictly above Erdős–Szekeres.** For `0 < α < 1/2` and `2^(4(1 + √(1 − α))/(1 − √(1 − α))) ≤ n`: `log n / log 4 + 1 < F(n, α)`. |
| `Erdos563Struct.erdos_563_shift_bound` | Five of them in one statement: the power bound on vertex sets, `F_gt_of_shift`, `F_gt_of_sqrt`, `F_ge_log_sqrt` and `F_gt_log_of_alpha`. |

That is what the Lean theorems give. In words: every colouring of `K_n` that is balanced on the `m`-sets carries
the `α`-window `[f + 1, C − f − 1]` of size `m` (`f = ⌊α·binom m 2⌋`, `C = binom m 2`, by `window_of_alpha`),
and the largest admissible depth is the one for which the shifted upper end still fits below the number of edges
of a set of `m − t` vertices, `C − f ≤ binom (m − t) 2`; the depth is about `m(1 − √(1 − α))`, so the bound reads
`m < F(n, α)` roughly once `n ≥ 2^((1 + √(1 − α)) m)` and, the other way round, `F(n, α) ≥ c(α) log₂ n` with
`c(α) = 1/(1 + √(1 − α))`. Against the Erdős–Szekeres bound of this repository, `log n / log 4 < F(n, α)`, the
constant goes from `1/2` to `1/(1 + √(1 − α))`, which tends to `1/2` as `α → 0` (no gain there, as it must be:
`α = 0` is the Ramsey case) and to `1/(1 + √(1/2)) = 0.5858` as `α → 1/2`: a gain of `17%`. Some explicit values
from the check program (`data/e563_shift_recursion.txt`; `m < F(n, α)` once `n` reaches the stated bound): at
`α = 7/15` and `m = 80` the largest admissible depth is `t = 21`, the power bound is `2^137` against the
Erdős–Szekeres bound `4^79 = 2^158`, and the sum bound is `2^123.4`; at `α = 0.49` and `m = 120` the depth is
`t = 34`, the power bound `2^204` against `2^238`, the sum bound `2^184`. The sum bound is at most the power
bound on a grid of `6787` instances and strictly smaller in every one (smallest ratio of the logarithms
`0.712`, at `α = 7/15`, `m = 6`). **What this is:** a bound of order `log n` with an explicit constant depending on
`α`, by Erdős–Szekeres and a recursion over a vertex split. **What it is not:** the best explicit constant: a
third-party manuscript (Prior work) claims `F(n, α) ≥ 1 + ⌊(⌊log n / log 2⌋ + 1)/(1 − √α + √(1 − α))⌋`, whose constant
`1/(1 − √α + √(1 − α))` is larger than `1/(1 + √(1 − α))` for every `α ∈ (0, 1/2)` (at `α = 1/4`: `0.732` against
`0.536`; as `α → 1/2`: `1` against `0.586`); it is not refereed and not formalised, and nothing here formalises or
improves it. Nor is it a bound with the classical dependence `(1 − 2α)^-2` (see **What is not claimed**); the
thresholds are not meant to be sharp, and the constant is far from the constant of the random upper bound as `α`
tends to `1/2`. **Where the method stops:** at
a depth `t` with `f + 1 ≤ binom (m − t) 2 ≤ C − f − 1` the complete graph satisfies the window of the "all-blue"
leaf on every number of vertices, so no finite leaf bound exists there (the leaf class is the original problem at an asymmetric
window); the exact ceiling of the integer conditions is computed by the check program, which finds the extreme
leaf unbounded at `63923` of `65018` ceiling instances of its grid. The depth `m(1 − √(1 − α))` is the limit of
this method.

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
For v0.3.0: the instance `seven_le_F_of_two_fifths` of v0.1.1 is a dying window (`[7, 8]` at the size `6`, width
`1 < ⌊6/2⌋`) whose death `dying_window_even` places at the size `10`, the value of the `decide` witness; the `2/5`-window
`[15, 21]` of the size `9` is subcritical and still non-empty at the size `100`; and the hypotheses of the new lower
bounds on `F` hold together at their instances: `6 < F(12, 2/5)` (`F_ge_of_dichotomy` at its boundary),
`10 < F(10100, 2/5)` (`F_gt_of_delta`, `F_gt_of_floor_two_delta`), `16 < F(16100, 11/25)`
(`F_gt_of_subcritical`, `F_gt_of_floor_two_delta`, where `2/(1 − 2α)` is not an integer). For v0.4.0,
`Erdos563/Witnesses.lean` is unchanged from v0.3.0: the non-vacuity instances of the eleven new theorems are checked by
the exact check program `tools/erdos563_shift_recursion.py` and were confirmed again by the two blind reviews — the
neighbourhood split and the leaf bound on the pentagon (`k = 3`, the window `[1, 2]`: `5 < 6`), the recursion at
`k = 5`, `t = 1`, the window `[5, 5]` (`5 < sumBound 4 1 5 = 30 < 2^7`), and at `α = 2/5` `F_gt_of_shift` at `m = 6`,
`t = 1`, `n = 512`; `F_gt_of_sqrt` at `m = 6`, `n = 1024`; `F_ge_log_sqrt` at `n = 2^20`; `F_gt_log_of_alpha` at
`n = 2^32`. Two of them are stated for `0 ≤ α` and are vacuous at `α = 0`, as it must be since `α = 0` is the Ramsey
case: `F_gt_of_shift` (`binom m 2 + 1 ≤ binom (m − t) 2` is impossible) and `F_gt_of_sqrt` (`⌈m⌉ + 1 ≤ m` fails);
`F_ge_log_sqrt` and `F_gt_log_of_alpha` require `0 < α < 1/2`.

**Statement fidelity.** `HasBalancedSubsets` and `F` are the upstream definitions word for word, three ways:
`Erdos563/Upstream.lean` repeats the two definitions from the pinned file (a verbatim copy is kept under
`upstream/`, its SHA-256 in `NOTICE`, and `scripts/check_statements.py` compares the two texts byte for byte) and
proves by `rfl` that `Erdos563Struct.HasBalancedSubsets` and `Erdos563Struct.F` are those definitions. So every
theorem of this repository about `Erdos563Struct.F` is a theorem about the upstream `Erdos563.F`. Before the port to
`v4.37.0` the same identities were checked against the FormalConjectures package itself. The repository imports
Mathlib only and does not depend on that package; nothing is claimed about the statement `erdos_563` itself. The
match between the `71` statements of `Challenge.lean`, `Solution.lean` and the backing theorems is a text
comparison made by `scripts/check_statements.py`; a registry's comparator (`lake comparator --config comparator.json`)
checks it in Lean. Its dry run prints `Your solution is okay!`. The project definitions `subsets`, `adjacentPairs`
and `Q` are the entry's own, like `edgeCount`, `BalancedCard`, `winLo` and `winHi`, and are restated in
`Challenge.lean` from `Erdos563/Variance.lean` with text identical to the project file; so are the four definitions
of v0.4.0, `leafSize`, `minShift`, `leafBound` and `sumBound`, restated from `Erdos563/Shift.lean`: thirteen
definitions in all, each in the `variable` and `open scoped` context of its source file (`docs/statement_comparison.md`).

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
- **The v0.3.0 check program** (`tools/erdos563_regimes_variance.py`, `data/e563_regimes_variance.txt`): the
  symmetry of the propagated symmetric window (every window with `a ≤ C(m,2)/4` of size `3 ≤ m ≤ 12`, 40 sizes
  ahead, 3157 steps); the three regimes with the closed forms of their widths and their exact death sizes (every
  symmetric window of size `3 ≤ m ≤ 40`: 2679 windows, 190 dying, 200 subcritical, 2289 supercritical, 200 sizes
  ahead for `m ≤ 24` and 60 beyond; no exception); the first- and second-moment identities and Cauchy–Schwarz on the
  degrees (1158 graphs: every graph on `n ≤ 5` vertices and ten seeded random graphs on each size `6 ≤ n ≤ 11`);
  the exact two-term identity `Q_identity` and the lower bound `Q_lower` in their Lean form, with truncated
  subtraction (the same graphs, every `4 ≤ j ≤ n + 2`); the two bounds `Q_lower` and `Q_upper` on real graphs, in
  the symmetric window of each size whose width is the true range of the edge counts (every graph on `n ≤ 5` and
  seeded random graphs on `6 ≤ n ≤ 8`; 5764 cases, both bounds attained); the final inequality `C6_inequality` at
  `j = 10m + 1` for `m = 10..60` with the true widths of the propagated subcritical windows and `n` from `100j` to
  `500j` (2200 cases; the right side over the left is at least `1.608`), and under its own crude hypotheses for
  `n` from `100j` to `1000·100j` on a sample of widths, with the monotonicity in the widths that makes the largest
  widths the worst case (52146 cases; at least `1.603`). `--self-test` plants eight violations
  (`data/e563_regimes_variance_selftest.txt`). The Lean proofs do not use this program.

- **The v0.4.0 check program** (`tools/erdos563_shift_recursion.py`, `data/e563_shift_recursion.txt`): the
  neighbourhood shift (the identity `e(X ∪ {v}) = e(X) + |N(v) ∩ X|` on every graph on `n ≤ 5` vertices and on
  seeded samples at `n = 5, 6`: 98408 cases; the two window implications over all windows: 16488 cases); Erdős–Szekeres
  on every order up to `6` that it can be exhausted (100511 graphs); the closed form of `leafSize` for `x ≤ 10^4`;
  the leaf bound against the brute-force maxima for every window of size `k ≤ 6` (19 pairs decided by all graphs on
  at most 6 vertices; the closest is `f = 5` against the bound `6`); the recursion inequality on its exact instance
  `f(5, 5, 5) = 5 ≤ f(4, 1, 1) + f(4, 5, 5) + 1 = 4 + 4 + 1`; the admissibility grid (551 reduced fractions with
  denominator at most 60, `m ≤ 120`: 64047 pairs, 65018 ceilings); the closed form (65450 cases; strictly below
  Ramsey in 49740); the sum bound against the power bound (6787 cases). `--self-test` plants seven violations
  (`data/e563_shift_recursion_selftest.txt`). The Lean proofs do not use this program.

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
| the three regimes of a symmetric window and the dichotomy bound (`Erdos563/Regimes.lean`, v0.3.0) | lean | own-formulation | the dichotomy for every symmetric window and the ceiling `1` of the window method: original-unclaimed (no earlier claim found on 2026-12-25); the mathematics is elementary arithmetic and is not claimed as new |
| the second-moment identities and the constant-`2` bound (`Erdos563/Variance.lean`, `Erdos563/Subcritical.lean`, v0.3.0) | lean | own-formulation | the identities, `m < F(n, α)` in the subcritical range and `⌊2/(1 − 2α)⌋ < F(n, α)` (for `⌊2/(1 − 2α)⌋ ≥ 10`): original-unclaimed (no earlier claim found on 2026-12-25); a second-moment count with Cauchy–Schwarz is a standard technique and is not claimed as new |
| the v0.3.0 checks (`tools/erdos563_regimes_variance.py`) | computer-assisted-shared-tcb | — | finite checks of statements that are Lean theorems |
| the shifted-window recursion and the log n lower bound with a constant depending on α (`Erdos563/Shift.lean`, v0.4.0) | lean | own-formulation | `window_shift`, `card_lt_sum_of_window`, `card_lt_two_pow_of_window`, `F_gt_of_shift`, `F_gt_of_sqrt`, `F_ge_log_sqrt`, `F_gt_log_of_alpha`, `erdos_563_shift_bound`: first-formalization as far as found on 2026-12-25 (the structured record of erdosledger.com included): a stronger explicit constant is claimed, unrefereed and not formalised, in a third-party manuscript of 24–25 December 2026 (Prior work), which lists the adaptive recursion as its own open refinement; no kernel-checked bound of this form was found earlier; the leaf bound `card_lt_choose_of_window` is an asymmetric form of the Erdős–Szekeres bound (first-formalization, from the project's `es_aux`); the mathematics is elementary and is not claimed as new |
| the v0.4.0 checks (`tools/erdos563_shift_recursion.py`) | computer-assisted-shared-tcb | — | finite checks of statements that are Lean theorems |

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
  lower bound with a dependence of $F$ on $\alpha$ of the order of the classical theory: the two uniform families
  are constants in $n$, and the lower bound of order $\log n$ of v0.4.0 has the constant $1/(1 + \sqrt{1-\alpha})$
  in base 2 (see *The log bound of v0.4.0 and its limits* and *A general dependence on $\alpha$ beyond two
  families* below).
- **A stronger bound than the classical theory.** The five propagation instances are finite lower bounds at
  concrete $(n, \alpha)$; the uniform window theorem and the second-moment bound of v0.3.0 are families of such
  bounds (see below). Graph discrepancy theory gives more: every 2-colouring of $K_n$ has a vertex set whose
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
- **A general dependence on $\alpha$ beyond two families.** The uniform window theorem is the family
  $D + 2 \le F(n,\alpha)$ for odd $D$, $n \ge 2D$, $\alpha \ge (D-1)/(2D)$, with its closed form
  $2\lfloor(1-\alpha)/(1-2\alpha)\rfloor + 1 \le F(n,\alpha)$ for $n \ge 4\lfloor(1-\alpha)/(1-2\alpha)\rfloor - 2$
  and $\alpha < 1/2$; this is more than $1/(1-2\alpha)$, a dependence of order $(1-2\alpha)^{-1}$ with the constant
  `1` (a remark, not a Lean theorem here). Since v0.3.0 the dichotomy theorem `F_ge_of_dichotomy` states the
  constant-`1` family for every `α` at once (`m < F(n, α)` for `(1 − 2α)·C(m,2) ≤ ⌊m/2⌋`, `n ≥ m + 2⌊m/2⌋`), and
  `F_gt_of_floor_two_delta` states `⌊2/(1 − 2α)⌋ < F(n, α)` for `⌊2/(1 − 2α)⌋ ≥ 10`,
  `n ≥ 100(10⌊2/(1 − 2α)⌋ + 1)`: the constant `2`, at a much larger threshold in `n` that is not meant to be sharp.
  No theorem states `m < F(n, α)` for every `m ≤ 2/(1 − 2α)` at once: `F_gt_of_delta` covers `m ≥ 10` with
  `⌊m/2⌋ + 2 ≤ (1 − 2α)·C(m,2) ≤ m − 1`, and the corollary gives the largest such `m`, from which the smaller ones
  follow because `F(n, α)` is one number. Since v0.4.0 `F_ge_log_sqrt` states the first bound of this repository
  that grows with `n` with a constant depending on `α` (above), and `F_gt_of_shift`, `F_gt_of_sqrt` its explicit
  power-of-two forms. The classical discrepancy bound $\Omega((1-2\alpha)^{-2})$ is stronger in $\alpha$ than both
  families and than the log bound, and is not formalised here.
- **The log bound of v0.4.0 and its limits.** `F_ge_log_sqrt` states
  $\lfloor \log n / \log 2 / (1 + \sqrt{1-\alpha}) \rfloor \le F(n,\alpha)$ for $0 < \alpha < 1/2$ and
  $2^{(\lceil 4/\alpha \rceil + 1)(1 + \sqrt{1-\alpha})} \le n$; `F_gt_log_of_alpha` states
  $\log n / \log 4 + 1 < F(n,\alpha)$ for $2^{4(1 + \sqrt{1-\alpha})/(1 - \sqrt{1-\alpha})} \le n$. The
  constant $1/(1 + \sqrt{1-\alpha})$ in base 2 is strictly larger than $1/2$ for every $\alpha \in (0, 1/2)$ and
  tends to $1/2$ as $\alpha \to 0$; it is not of order $(1-2\alpha)^{-2}$, and as $\alpha \to 1/2$ it stays
  below `0.59` while the random upper bound of the prior work has a constant of order $(1-2\alpha)^{-2}$: the gap
  between the two constants is not closed here. The thresholds are explicit and not meant to be sharp (for
  $\alpha \to 0$ the threshold $2^{(\lceil 4/\alpha \rceil + 1)(1 + \sqrt{1-\alpha})}$ grows like
  $2^{8/\alpha}$, while the gain over Erdős–Szekeres tends to $0$). The sharper sum bound
  `card_lt_sum_of_window` is stated only for vertex sets with a window; no closed form in $\alpha$ is derived from
  it here (on the grid of the check program the logarithm of the sum bound is between `71%` and `100%` of the
  logarithm of the power bound, the smallest ratio being `0.712`). The method stops at the depth where the complete graph satisfies every constraint it sees on the
  "all-blue" leaf; it does not reach the classical dependence.
- **$F(17,\alpha) = 4$ for $\alpha < 1/6$** (Paley graph): search only.
- **Attainability.** The propagated windows that survive are not known to be attainable: the propagation is an
  obstruction, not a construction. The second-moment bound is an obstruction too; it does not construct a
  colouring.
- **Review after the corrections.** The two blind reviews of the v0.3.0 additions (2026-12-25) were made on the tree
  before the docstring, wording and packaging corrections that they asked for; the corrected tree passed the same
  mechanical checks (kernel, kernel replay, axiom audit, comparator, two independent kernels), and the corrected
  wording was not reviewed again.
- **Review of the v0.4.0 additions.** Two blind reviews were made on 2026-12-25 by independent AI sessions of
  another model family than the writing agent, on the commit before the corrections: a proof-blind statement check
  (all 71 statements and 13 definitions identical in `Challenge.lean`, `Solution.lean` and the project files,
  faithful to the upstream definitions and non-vacuous, with the boundary cases checked by exact arithmetic; the
  thirteen earlier modules byte-identical to v0.3.0; verdict `MATCH / NON-VACUOUS`) and a blind adversarial review
  (mathematics, Lean proofs, gate records, Gate-0 packet, metadata against the live schema, anonymity and kernel
  replays sound; verdict: no mathematical or kernel objection, local corrections needed). Both asked for corrections
  of wording, metadata and packaging only; they are made in this version and listed in
  [`docs/v040_changes.md`](docs/v040_changes.md), with one docstring of `Challenge.lean` as the only Lean edit and
  the reviews made before them.
- **Human review.** None of the proofs has been reviewed by a human mathematician.

## Prior work

Checked on **2026-12-25** twice (before the v0.3.0 package and again before the v0.4.0 work, with the structured
record of `erdosledger.com` added: `/api/problems/563` and `/api/problems/563/bounds`, status `open`, no claim on
the problem), on **2026-12-23** (the day before the v0.2.0 release) and on **2026-12-22** (the day of the v0.1
release) across [`erdosproblems.com/563`](https://www.erdosproblems.com/563),
the [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems) database, `erdosproblemaday.com`,
`erdosproblems.ai`, `erdosledger.com`, `google-deepmind/formal-conjectures` (file, commits, pull requests and
issues), the public AI-review repository `BoltonBailey/formal-conjectures-ai-review`, GitHub repository and code
search, the Palomar Registry (full-text search and feed), arXiv, Zenodo and the OEIS. The full table of each search
and what was read is in [`docs/prior_work_2026-12-22.md`](docs/prior_work_2026-12-22.md),
[`docs/prior_work_2026-12-23.md`](docs/prior_work_2026-12-23.md),
[`docs/prior_work_2026-12-25.md`](docs/prior_work_2026-12-25.md) and
[`docs/prior_work_2026-12-25b.md`](docs/prior_work_2026-12-25b.md) (the one of v0.4.0). These were not complete
literature searches; the optional web-search hook could not be read on the two earlier days and answered on
2026-12-25 (with generic and number-matching hits only).

- **P. Erdős** (problem; [erdosproblems.com/563](https://www.erdosproblems.com/563), last edited 18 January 2026,
  0 proof claims; cited by the upstream file as [Er90b], *Problems and results on graphs and hypergraphs:
  similarities and differences*, Mathematics of Ramsey Theory (1990), 12–28). The teorth database and
  erdosproblemaday.com show the problem as open. The page says: "It is easy to show via the probabilistic method
  that $F(n,\alpha) \asymp_\alpha \log n$", without a constant.
- **erdosledger.com** (the structured record; read on 2026-12-25 for v0.4.0): status `open`, group `open`, part
  `Overall: Open`, no claim and no credit recorded. Two bound reports, both upper bounds: the random-colouring bound
  $F(n,\alpha) \le (2/D)(\log n - \log\log n) + O_\alpha(1)$ with $D = \log 2 + \alpha \log\alpha +
  (1-\alpha)\log(1-\alpha)$, from Theorem 1 of Balister, Bollobás, Sahasrabudhe and Veremyev, *Dense subgraphs
  in random graphs* (arXiv:1803.10349; Discrete Applied Mathematics 2019), and the same bound in the working report
  of 27 July 2026; and the special cases $R_\alpha(4) = 18, 10, 6$ and the table for $3 \le n \le 7$ of that
  report. No lower bound with a constant depending on $\alpha$ is recorded. Relation to v0.4.0: none of these
  overlaps the shifted-window recursion.
- **erdosproblems.ai/problems/563** (read on 2026-10-08 per the site; read on 2026-12-25): status open; "The only
  known result is the two-sided bound $c'_\alpha \log n < F(n,\alpha) < c''_\alpha \log n$"; the case
  $\alpha = 0$ is the existence half of Problem 77. No lower-bound constant.
- **erdosproblemaday.com working report, 27 July 2026** ([report/563](https://erdosproblemaday.com/report/563); the
  site's own attempt, labelled PARTIAL). Proves in prose the averaging lemma (= the heredity theorem here), states
  the density-Ramsey reformulation $F(n,\alpha) = \min\{k : R_\alpha(k) > n\}$, proves $R_\alpha(3)$ and
  $R_\alpha(4)$ exactly ($R_\alpha(4) = 18, 10, 6$ on $[0,1/6)$, $[1/6,1/3)$, $[1/3,1/2)$, using
  $R(4,4) = 18$ of Greenwood and Gleason 1955 and the Paley graph on 17 vertices), gives the constant-count
  obstruction on 4-sets, and computes $q(n,m)$ exhaustively for $3 \le m \le n \le 7$, which yields the complete
  table of $F(n,\alpha)$ for $n \le 7$: the same values as the table of this repository for $n = 3, \ldots, 7$. It
  records that $n = 8$ was not computed. It also records the equivalence of the problem with the existence of
  $\lim_k \log R_\alpha(k)/k$ (at $\alpha = 0$ the open diagonal Ramsey limit) and a quantitative form of the random
  upper bound. Read on 2026-12-22. Proved independently in Lean here: its averaging lemma (only the sets of size
exactly $m$ matter: `hasBalancedSubsets_iff_card_eq`), its constant-count obstruction on 4-sets
(`F_gt_of_constant_of_not_dvd` at $(m, t, k) = (4, 3, 6)$, with the instance `five_le_F`) and the values of
$F(n,\alpha)$ for $3 \le n \le 7$ (the first five rows of the table). Outside the formalisation: its density-Ramsey
reformulation $F(n,\alpha) = \min\{k : R_\alpha(k) > n\}$ and its exact numbers $R_\alpha(3)$, $R_\alpha(4)$ with the
Paley graph on 17 vertices. Re-read on 2026-12-25 for v0.4.0: its proof of
  $R_\alpha(4) = 10$ on $[1/6, 1/3)$ splits the neighbourhood of one vertex into adjacent and non-adjacent
  vertices, which is one level of the recursion of v0.4.0 (not iterated, and not stated as a bound on
  $F(n,\alpha)$); for the lower bound it uses only $R_\alpha(k) \le R(k,k)$ and it gives no constant depending on
  $\alpha$. The recursion of v0.4.0 was written independently of it.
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
- **David Balsa, 24 December 2026** ([submission](https://erdosproblemaday.com/submission/bk5szu),
  [repository](https://github.com/davidbp87-droid/erdos-563-n14-row); verdict VERIFIED of the site's review of 24
  December 2026, a partial result). The row $q(14, m)$ for $3 \le m \le 14$ ($0, 1, 2, 4, 7, 11, 15, 20$–$21,
  $25$–$27, $31$–$32, 38, 45$), which fixes $F(14,\alpha)$ for $\alpha < 4/9$; by the site's review most of the
  row was already available and what is added is $F(14,\alpha) = 10$ on $[5/12, 4/9)$. A single finite row at
  $n = 14$: no statement for all $n$ and no uniform dependence on $\alpha$. Read from the submission page on
  2026-12-24 and 2026-12-25; the programs were not run; not checked here.
- **`lefttosolve2/open-math-agents`**, `proofs/Erdos563.erdos_563.R1.H1.lean` (read on 2026-12-24 and 2026-12-25
  at two commits; byte-identical): a Lean proof of a reduction hypothesis for `erdos_563` whose premise (a constant
  and two-sided bounds for the extremal colourings) is not proved there. A reformulation; no theorem about $F$.
- **Aleznox, 25 December 2026** ([repository](https://github.com/Aleznox/erdos-563), created on 2026-12-25; README
  and `verify.py` read the same day): the finite cell $q(14, 12) = 32$, closing the interval $31$–$32$ of the row
  of David Balsa, by an explicit colouring and an averaging argument; AI assistance declared. A single finite cell at
  $n = 14$; nothing asymptotic. Read from the repository; its script was not run; not checked here.
- **Mandrilsquad1441, 24–25 December 2026** ([repository](https://github.com/Mandrilsquad1441/erdos-resultados/blob/f4160a170942e920a1e06506a75c815029083999/erdos162/cuerpo_envio.md),
  read on 2026-12-25 at this commit; a submission body, not refereed): for #162, the duplicate statement of this
  problem in Formal Conjectures (the same $F$), the claim $F(n,\alpha) \ge 1+\big\lfloor(\lfloor\log_2 n\rfloor+1)/\gamma(\alpha)\big\rfloor$
  with $\gamma(\alpha)=1-\sqrt\alpha+\sqrt{1-\alpha}$ for every $n \ge 1$ and $0 \le \alpha < 1/2$, equivalently
  $R_\alpha(k) \le 2^{\lceil\gamma(\alpha) k\rceil-1}$: a lower bound of order $\log n$ whose constant
  $1/\gamma(\alpha)$ in base 2 grows from $1/2$ at $\alpha = 0$ to $1$ as $\alpha \to 1/2$. It comes with a written
  elementary proof (an immersion lemma and a chain lemma), C and Python programs and a reported independent review.
  **It is stronger than `F_ge_log_sqrt` for every $\alpha > 0$** and was listed by the prior-work search of v0.4.0 but
  read in full only after the first v0.4.0 commit (`docs/v040_changes.md`). A small exact check of its chain lemma (every
  word of length at most 14, nine values of $\alpha$), of its optimality proposition and of its bound against the exact
  table for $n \le 8$ found no contradiction; its proof was not verified here and nothing of it is formalised here.
  Its Observation 5 describes the recursion of `Erdos563/Shift.lean` in chain form and leaves open whether that
  recursion has a smaller exponent; `docs/v040_changes.md` records where the window analysis of the recursion stops.
- **Palomar Registry:** `PALOMAR-2026-12-22-000178` (this repository: v0.1.1 and its v0.2.0 and v0.3.0 revisions; v0.4.0
  is not registered — on 2026-12-25 the registry serves the `-v3` record and no `-v4`); no other
  entry on the problem (full-text search, 2026-12-25).
- **Scope gap remaining open:** nothing in this repository or in the prior work listed proves `erdos_563`. The
  only Lean bounds on $F$ with a dependence on $\alpha$ are the near-half theorem of Ivaj (within $O(1/n^2)$ of
  $1/2$) and the two uniform families of this repository (v0.2.0, v0.3.0); since v0.4.0 also the lower bound
  $\lfloor \log n / \log 2 / (1 + \sqrt{1-\alpha}) \rfloor \le F(n,\alpha)$ of this repository; no earlier
  claim of the window-death statement for every odd $D$ was found on 2026-12-23 (v0.1.1 had recorded it as a finite
  observation), no earlier claim of the three-regime dichotomy, of a lower bound throughout the subcritical range,
  or of a uniform bound $\lfloor 2/(1-2\alpha)\rfloor < F(n,\alpha)$ (for $\lfloor 2/(1-2\alpha)\rfloor \ge 10$)
  was found on 2026-12-25. For v0.4.0 the claim is narrower: no kernel-checked lower bound on $F(n,\alpha)$ of order
  $\log n$ with an explicit constant depending on $\alpha$ was found on 2026-12-25 (the structured record of
  erdosledger.com included, which lists no claim on the problem), but a third-party manuscript of 24–25 December 2026
  (Prior work; not refereed, not formalised) claims a stronger explicit constant, $1/(1-\sqrt\alpha+\sqrt{1-\alpha})$
  in base 2, and describes the neighbourhood-split recursion as its own open refinement; the v0.4.0 constant is not
  claimed to be new as mathematics. The literature on density Ramsey numbers $R_\alpha(k)$ and on Ramsey numbers with
  a tolerance was not searched beyond these sources.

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
| v0.3.0: `Erdos563/Regimes.lean`, `Erdos563/Variance.lean`, `Erdos563/Subcritical.lean`, their check program, the sixteen new compared theorems, the witness examples, this README and the metadata (2026-12-24/25) | GLM 5.4 (an AI agent); every claim was tested with the exact check program before it was written in Lean; mechanical gate, comparator and two independent kernels; reviewed blind the same day (the next two rows) |
| Proof-blind statement check of the v0.3.0 additions (2026-12-25) | an independent AI review session (Gemini), verdict: all 60 statements and 9 definitions match and are non-vacuous, with the boundary cases checked by exact arithmetic; the mathematics, the Gate-0 record, the metadata schema, the prior-work record and the kernel receipts sound; local fixes needed (docstrings, wording, packaging) |
| Blind adversarial review of the v0.3.0 additions (2026-12-25) | an independent AI review session (Gemini), verdict: no mathematical or kernel objection; the Gate-0 re-execution reproduced and an independent spot-check passed; local corrections needed (a spliced paragraph of `README.md`, a prose arithmetic typo in the Gate-0 manuscript, untracked log files of the research record, an optional pin of the preflight workflow) |
| Docstring, wording and packaging corrections after these two reviews (2026-12-25) | GLM 5.4 (an AI agent); the Lean edits are docstrings only (the files with their comments removed are identical to the reviewed commit), no statement, no definition and no proof body changed; the corrected tree passes the same mechanical gate, comparator and two kernels; the corrected wording was not reviewed again |
| v0.4.0: `Erdos563/Shift.lean`, its check program, the eleven new compared theorems, the four new definitions, this README and the metadata (2026-12-25) | GLM 5.4 (an AI agent); every claim was tested with the exact check program before it was written in Lean; mechanical gate, comparator and two independent kernels; reviewed blind the same day (the next two rows) |
| Proof-blind statement check of the v0.4.0 additions (2026-12-25) | an independent AI review session (Gemini), verdict: all 71 statements and 13 definitions match and are non-vacuous, with the boundary cases (truncated subtraction, `Nat.floor`, the empty window, `α = 0`) checked by exact arithmetic; the mathematics, the upstream fidelity, the zero regression on v0.3.0, the metadata against the live schema and the kernel receipts sound; local fixes needed (metadata and documentation: a retracted sentence in the public abstract, stale counts, stale phrasing) |
| Blind adversarial review of the v0.4.0 additions (2026-12-25) | an independent AI review session (Gemini), verdict: no mathematical or kernel objection; the Gate-0 re-execution reproduced the receipt's digests and an independent spot-check passed; local corrections needed (the abstract and scope wording, a factor in a printed table column of the check program, a transposed pair of values in the prior-work record, stale counts and phrasing, the three nonblocking notes of the registry's editorial review of v0.3.0, a truncated docstring, an optional pin of the preflight workflow) |
| Wording, metadata and packaging corrections after these two reviews (2026-12-25) | GLM 5.4 (an AI agent); the only Lean edit is a docstring of `Challenge.lean` (the file with its comments removed is identical to the reviewed commit); no statement, no definition and no proof body changed; one factor in the printed table of the check program corrected (its checks and their counts unchanged); the corrected tree passes the same mechanical gate, comparator and two kernels; the corrected wording was not reviewed again |
| Human review | none by a mathematician; the author reviewed the result, the prior-work record and the packaging and authorized publication |

The two reviews of 2026-12-22 were made on the frozen second version of the proofs (Lean `v4.34.1`) and are
reproduced in [`docs/reviews/`](docs/reviews/statement_check_2026-12-22.md); the two reviews of the v0.2.0
additions (2026-12-24) are described in [`docs/v020_changes.md`](docs/v020_changes.md) and not reproduced; the
two reviews of the v0.3.0 additions (2026-12-25) are described in [`docs/v030_changes.md`](docs/v030_changes.md)
and not reproduced; the statement record of the author is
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

1. **Statement identity** (`scripts/check_statements.py`): the thirteen definitions reached by the compared statements
   are identical in `Challenge.lean` and the project files, in the same `variable` and `open` context; the
   `71` statements are identical in `Challenge.lean`, `Solution.lean` and the backing `*_thm` theorems;
   the two upstream definitions are the same text in `Erdos563/Upstream.lean`, `Erdos563/Definitions.lean` and the
   pinned upstream file, whose digest is the one in `NOTICE`. Seventeen negative controls must be rejected.
2. **`Challenge.lean`** elaborates with exactly `71` `sorry` warnings (the deliberate statement holes) and
   nothing else.
3. **Build:** the thirteen proof modules, the bridge, the root module and `Solution` build with zero warnings.
4. **Lean 4 gate** (`scripts/lean_gate.py`, `scripts/lean/GateAudit.lean`): source scan, build, pinned packages,
   `leanchecker` kernel replay of every module, and the out-of-band axiom audit of the `269` theorems of the
   proof files, the 2 bridge identities and the `71` public theorems.
5. **Search programs:** the five self-tests (every planted violation caught: 8, 1, 13, 8 and 7), the exact small
   values for $3 \le n \le 8$ recomputed exhaustively and compared with `data/e563_range_n8.txt`, the independence
   of the output of the number of chunks, the finite check of the propagation recursion, the v0.2.0 checks against
   `data/e563_window_death.txt`, the v0.3.0 checks against `data/e563_regimes_variance.txt`, and the v0.4.0 checks
   against `data/e563_shift_recursion.txt`.
6. **Checksums:** every file of the repository is listed in `SHA256SUMS` with a matching digest.

GitHub Actions CI ([`verify`](.github/workflows/verify.yml)) runs `bash verify.sh` on every push, tag and pull
request. A push to `main` also runs Palomar's mechanical preflight
([`palomar-preflight`](.github/workflows/palomar-preflight.yml)), which is advisory and is not a registry
submission. `verify.sh` and the gate scripts are part of this repository; a reader who does not want to trust its
author runs the checks with their own copy of the gate. To check only the Lean part: `lake build Erdos563 Solution`,
then `lake comparator --config comparator.json` (Linux; prints `Your solution is okay!`); then
`bash scripts/second_kernel.sh` replays the exports of `Challenge` and `Solution` with the two independent kernels
`con-ron` and `nanoda`, which ship with the toolchain (it prints `SECOND KERNEL DRY RUN: PASS`, and rejects the
`Challenge` export, which rests on `sorry`).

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
- `Erdos563/Regimes.lean` — (v0.3.0) the three regimes of a symmetric window: the exact step lemmas of the
  recursion in terms of the width, the dying regime with its exact death size, the closed forms of the subcritical
  and the supercritical regime, and the dichotomy bound on `F` with its form in `α`.
- `Erdos563/Variance.lean` — (v0.3.0) the first and the second moment of the edge counts of the `j`-subsets,
  Cauchy–Schwarz on the degrees, the exact identity for the variance `Q`, and its lower and upper bounds.
- `Erdos563/Subcritical.lean` — (v0.3.0) the width bound of the subcritical range, the final polynomial
  inequality, the second-order contradiction, and `m < F(n, α)` in the subcritical range, in terms of
  `δ = 1 − 2α`, and the constant-`2` corollary.
- `Erdos563/Shift.lean` — (v0.4.0) the neighbourhood split, the leaf bound, the closed form of the leaf clique
  size, the recursion with its sum bound and its power bound, and the bounds on `F` at a given depth, in closed
  form, in logarithmic form and against Erdős–Szekeres.
- `Erdos563/Upstream.lean` — the two upstream definitions word for word and the two `rfl` identities.
- `Erdos563.lean` — the root module. `Challenge.lean` — the `71` compared statements with `sorry`, over
  Mathlib only, with the thirteen definitions they reach copied word for word. `Solution.lean` — the `71`
  public theorems, declared from their backing `*_thm` theorems.
- `comparator.json` — names the `71` compared theorems and the permitted axioms.
  `formalization.yaml` — registry metadata (`formalization.yaml` format v0.4).
- `verify.sh`, `scripts/check_statements.py`, `scripts/lean_gate.py`, `scripts/leanlex.py`, `scripts/lean/GateAudit.lean`
  — the one-command check and the gate; `scripts/second_kernel.sh` (v0.3.0) — the `con-ron` / `nanoda` dry run.
- `tools/e563_profiles.c`, `tools/erdos563_finite_values.py`, `tools/e563_scaling_observation.py`,
  `tools/erdos563_window_death.py`, `tools/erdos563_regimes_variance.py`, `tools/erdos563_shift_recursion.py` —
  the enumerator and the five check programs; `data/` — their stored outputs.
- `upstream/` — the pinned upstream file, verbatim, with its commit and digest.
- `docs/prior_work_2026-12-22.md`, `docs/prior_work_2026-12-23.md`, `docs/prior_work_2026-12-25.md`,
  `docs/prior_work_2026-12-25b.md`, `docs/statement_comparison.md`, `docs/v020_changes.md`, `docs/v030_changes.md`,
  `docs/v040_changes.md`, `docs/reviews/` — the dated prior-work searches, the statement record, the v0.2.0,
  v0.3.0 and v0.4.0 change records and the two independent reviews.
- `.github/workflows/verify.yml`, `.github/workflows/palomar-preflight.yml` — CI and the advisory preflight.
- `CITATION.cff`, `LICENSE`, `NOTICE`, `SHA256SUMS` — citation, Apache-2.0 licence, attribution, checksums.

## Verification and review record

- **Version 0.4.0** (2026-12-25): one new proof file, `Erdos563/Shift.lean`, eleven new compared theorems (71 in
  all), four new definitions (`leafSize`, `minShift`, `leafBound`, `sumBound`), one new check program and the
  metadata; no statement and no definition of v0.3.0 changed. The shifted-window recursion (`window_shift`,
  `card_lt_choose_of_window`, `leafSize_choose_two_gt`, `leafSize_pred_choose_two_le`, `card_lt_sum_of_window`,
  `card_lt_two_pow_of_window`) and the bounds on `F` (`F_gt_of_shift`, `F_gt_of_sqrt`, `F_ge_log_sqrt`,
  `F_gt_log_of_alpha`, `erdos_563_shift_bound`). Checked by the mechanical gate (`RESULT: PASS` on the `269`
  theorems of the proof files, the 2 bridge identities and the `71` public theorems; kernel replay by
  `leanchecker`), the comparator and the two independent kernels `con-ron` and `nanoda`; the record is in
  [`docs/v040_changes.md`](docs/v040_changes.md). Every claim was tested with an exact check program before it was
  written in Lean. Reviewed blind on 2026-12-25 (a proof-blind statement check and an adversarial review): the
  corrections asked for, of wording, metadata and packaging only, are made in this version and listed in
  [`docs/v040_changes.md`](docs/v040_changes.md); no Lean statement, definition or proof body changed (one
  docstring of `Challenge.lean`), and the reviews were made before them. The prior-work search was repeated on
  2026-12-25 with the structured record of `erdosledger.com` included.
- **Version 0.3.0** (2026-12-25): three new proof files, `Erdos563/Regimes.lean`, `Erdos563/Variance.lean` and
  `Erdos563/Subcritical.lean`, sixteen new compared theorems (60 in all), one new check program, seven witness
  examples and the metadata; no statement and no definition of v0.2.0 changed. The exact three-regime dichotomy of a
  symmetric window (`dying_window_odd`, `dying_window_even`, `subcritical_window_odd`, `subcritical_window_even`,
  `supercritical_window`, `F_gt_of_dichotomy`, `F_ge_of_dichotomy`) and the second-moment bound
  (`sum_edgeCount_sq_subsets`, `cauchy_degrees`, `Q_identity`, `Q_upper`, `Q_lower`, `C6_inequality`,
  `F_gt_of_subcritical`, `F_gt_of_delta`, `F_gt_of_floor_two_delta`). Checked by the mechanical gate (`RESULT: PASS`
  on the `245` theorems of the proof files, the 2 bridge identities and the `60` public theorems; kernel replay by
  `leanchecker`), the comparator and the two independent kernels `con-ron` and `nanoda`; the record is in
  [`docs/v030_changes.md`](docs/v030_changes.md). Every claim was tested with an exact check program before it was
  written in Lean. Reviewed blind on 2026-12-25 (a proof-blind statement check and an adversarial review): the
  corrections asked for, of docstrings, wording and packaging only, were made in v0.3.0 and are listed in
  [`docs/v030_changes.md`](docs/v030_changes.md); no Lean statement, definition or proof body changed, and the
  reviews were made before them. The prior-work search was repeated on 2026-12-25.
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
