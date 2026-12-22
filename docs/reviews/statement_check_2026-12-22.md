<!--
A copy of the independent review, as delivered on 2026-12-22, with the local file-system paths, the
identifier of the private commit and of the review workspace, and the name of the review tool removed.
The verdict, every finding and every number are the reviewer's; nothing else was changed. The review
was made on the frozen version of the proofs (Lean and Mathlib v4.34.1), before the port to v4.37.0
that is described in README.md.
-->

# Proof-Blind Statement Check: Erdős Problem #563

- **Material:** a proof-blind listing of the statements of the frozen second version of the proofs

- **Material inspected:** an anonymous frozen packet (only `UPSTREAM_563.lean`, `UPSTREAM_COMMIT.txt`, and the eight `*_STATEMENTS_ONLY.lean` files; no proofs, `CLAIM.md`, `STATEMENT_COMPARISON.md`, build logs, or author prose were read)
- **Upstream reference:** `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/563.lean`, pinned at commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b` (byte-identical at `ca8965d9cc5007600b2d1b0a3f98a18594ad3d96`, sha256 `55c7079ddffc9d5349aa5aa2d9d73ae2890422fd8ad79aee4e6b0ad9f3d028e3`)
- **Fidelity:** Verbatim definition match (`Erdos563Struct.HasBalancedSubsets` and `Erdos563Struct.F` match `Erdos563.HasBalancedSubsets` and `Erdos563.F` byte-for-byte; bridged by `UpstreamCheck_STATEMENTS_ONLY.lean`). Because this seat is strictly proof-blind and did not execute Lean builds, kernel verification of `UpstreamCheck.lean` (`rfl` proofs, `sorry`/axiom audit) must be confirmed separately by the build gate.
- **Reviewer seat:** Independent Proof-Blind Statement Checker (Gemini Neon High)
- **Verdict:** **`MATCH / NON-VACUOUS`** *(all definitions match upstream verbatim, all theorems are mathematically sound and non-vacuous, and no statement fixes are required; see Section 5 for non-blocking scope notes and Section 6 for what remains open in `UPSTREAM_563.lean`)*

---

## 1. Blind Back-Translation into Plain Mathematical English

Every definition and headline theorem below is translated directly from the Lean signatures and definitions in the blind packet, together with its quantifiers, hypotheses, and an explicit check of what would make it trivially or vacuously true.

### 1.1 Core Definitions (`Definitions_STATEMENTS_ONLY.lean`, `Propagation_STATEMENTS_ONLY.lean`, `Table_STATEMENTS_ONLY.lean`)

- **`HasBalancedSubsets n m α G`** (`n m : ℕ`, `α : ℝ`, `G : SimpleGraph (Fin n)`):
  A simple undirected loopless graph $G$ on $\{0, \dots, n-1\}$ (representing a 2-coloring of the edges of $K_n$: edges of $G$ are color 1, non-edges are color 2) has balanced subsets at threshold $m$ and parameter $\alpha$ iff for every subset $X \subseteq \{0, \dots, n-1\}$ with $|X| \ge m$, the number $e_G(X)$ of edges of $G$ induced on $X$ satisfies the strict double inequality
  $$\alpha \binom{|X|}{2} < e_G(X) < (1 - \alpha) \binom{|X|}{2}.$$
  Equivalently, both colors have strictly more than $\alpha \binom{|X|}{2}$ edges inside $X$.
  *Triviality condition:* Vacuously true whenever $m \ge n + 1$ (no subset $X \subseteq \mathrm{Fin}\; n$ has $|X| \ge m$). Always false for $m = 0$ (take $X = \emptyset$), for $m = 1$ when $n \ge 1$ (take $X = \{a\}$), and for $m \le n$ whenever $\alpha \ge 1/2$ (the open interval is empty).

- **`F n α`** (`n : ℕ`, `α : ℝ` → `ℕ`):
  The least natural number $m$ (via `sInf` on `Set ℕ`) for which there exists a simple graph $G$ on $\mathrm{Fin}\; n$ satisfying `HasBalancedSubsets n m α G`.
  *Triviality condition:* Since `HasBalancedSubsets n (n + 1) α G` holds vacuously for every $G$, the set is always nonempty and contains $n + 1$, so $F(n, \alpha) \le n + 1$ always (avoiding `sInf ∅ = 0`).

- **`edgeCount G X`** (`G : SimpleGraph (Fin n)`, `X : Finset (Fin n)` → `ℕ`):
  The cardinality (`Set.ncard`) of $\{e \in E(G) \mid e \subseteq X\}$, i.e., the number of edges of $G$ with both endpoints in $X$.
  `edgeCount_eq` equates it to `(G.induce (X : Set (Fin n))).edgeFinset.card`; `edgeCount_eq_card` equates it to the filtered `edgeFinset` cardinality for decidable adjacency.

- **`BalancedCard α G X`**:
  $\alpha \binom{|X|}{2} < \mathrm{edgeCount}(G, X) < (1 - \alpha)\binom{|X|}{2}$. `hasBalancedSubsets_iff` states `HasBalancedSubsets n m α G ↔ ∀ X, m ≤ |X| → BalancedCard α G X`.

- **`winLo m a i` and `winHi m b i`** (`Propagation_STATEMENTS_ONLY.lean`):
  Recursively defined lower and upper integer bounds at set size $m + i$ starting from $[a, b]$ at size $m$:
  $$\mathrm{winLo}(m, a, 0) = a, \qquad \mathrm{winLo}(m, a, i+1) = \left\lceil \frac{(m+i+1)\,\mathrm{winLo}(m, a, i)}{m+i-1} \right\rceil,$$
  $$\mathrm{winHi}(m, b, 0) = b, \qquad \mathrm{winHi}(m, b, i+1) = \left\lfloor \frac{(m+i+1)\,\mathrm{winHi}(m, b, i)}{m+i-1} \right\rfloor,$$
  implemented via `ℕ` division as `((m + i + 1) * L + (m + i - 1) - 1) / (m + i - 1)` and `(m + i + 1) * U / (m + i - 1)`. Valid without division by zero or underflow for all $m \ge 3$.

- **`graphOfEdges E`** (`Table_STATEMENTS_ONLY.lean`):
  The simple graph on $\mathrm{Fin}\; n$ whose edges are the non-diagonal pairs in the finite set `E : Finset (Sym2 (Fin n))`, with a computable `DecidableRel` instance.

---

### 1.2 Double Counting and Heredity (`DoubleCount_STATEMENTS_ONLY.lean`)

- **`sum_erase_edgeCount` & `sum_powersetCard_edgeCount`**:
  For any graph $G$ on $\mathrm{Fin}\; n$ and any $Z \subseteq \mathrm{Fin}\; n$,
  $$\sum_{v \in Z} e_G(Z \setminus \{v\}) = (|Z| - 2)\,e_G(Z),$$
  and when $|Z| = k + 1$, $\sum_{W \subseteq Z,\, |W| = k} e_G(W) = (k - 1)\,e_G(Z)$. (Checked even for $|Z| \in \{0, 1, 2\}$ / $k \in \{0, 1\}$, where both sides equal $0$.)

- **`balancedCard_succ`, `balancedCard_of_card_eq`, and `hasBalancedSubsets_iff_card_eq` (Heredity)**:
  For every integer $m \ge 2$, real $\alpha$, and graph $G$ on $\mathrm{Fin}\; n$: if every $m$-element subset $X \subseteq \mathrm{Fin}\; n$ satisfies `BalancedCard α G X`, then every $k$-element subset with $k \ge m$ also satisfies `BalancedCard α G Z`. Hence `HasBalancedSubsets n m α G` holds if and only if every subset of size *exactly* $m$ is balanced.
  *Triviality check:* Non-vacuous whenever $2 \le m \le n$ and $\alpha \in [0, 1/2)$ permits a balanced graph; when $m > n$ both sides of the equivalence are vacuously true.

- **`edgeCount_eq_of_constant`**:
  For any $3 \le m \le k$ and $t \in \mathbb{N}$, if every $m$-subset of $G$ has exactly $t$ edges, then every $k$-subset $Z$ satisfies $\binom{m}{2}\,e_G(Z) = t\binom{k}{2}$. (Consequently, $\binom{m}{2} \mid t\binom{k}{2}$ is necessary for such a graph to exist on $n \ge k$ vertices.)

---

### 1.3 Structural Bounds, Jump, and Plateau (`Structural_STATEMENTS_ONLY.lean`)

- **Basic API (`F_spec`, `F_le_succ`, `F_le_iff`, `F_lt_iff`)**:
  For every $n \in \mathbb{N}$ and $\alpha \in \mathbb{R}$: there exists $G$ realizing `HasBalancedSubsets n (F n α) α G`; $F(n, \alpha) \le n + 1$; $F(n, \alpha) \le m \iff \exists G,\, \mathrm{HasBalancedSubsets}\; n\; m\; \alpha\; G$; and $m < F(n, \alpha) \iff \forall G,\, \neg\mathrm{HasBalancedSubsets}\; n\; m\; \alpha\; G$.

- **Trivial small-$n$ values (`F_zero`, `F_one`, `F_two`, `two_le_F`, `three_le_F`)**:
  $F(0, \alpha) = 1$ and $F(1, \alpha) = 2$ for all $\alpha \in \mathbb{R}$; $F(2, \alpha) = 3$ for all $\alpha \ge 0$; $F(n, \alpha) \ge 2$ for $n \ge 1$; $F(n, \alpha) \ge 3$ for $n \ge 2, \alpha \ge 0$.

- **Monotonicity in $\alpha$ (`F_mono_alpha`)**:
  For all $n \in \mathbb{N}$ and $\alpha \le \alpha'$ in $\mathbb{R}$, $F(n, \alpha) \le F(n, \alpha')$.

- **Integrality & Constant-Count Obstructions (`F_gt_of_no_integer`, `F_gt_of_constant_of_not_dvd`, `F_gt_of_singleton_window`)**:
  - If $2 \le m \le n$ and no integer $e \in \mathbb{N}$ lies strictly in $(\alpha\binom{m}{2}, (1-\alpha)\binom{m}{2})$, then $F(n, \alpha) > m$.
  - If $3 \le m \le k \le n$, the unique integer in $(\alpha\binom{m}{2}, (1-\alpha)\binom{m}{2})$ is $t$, and $\binom{m}{2} \nmid t\binom{k}{2}$, then $F(n, \alpha) > m$.
  - Concrete instances:
    - `five_le_F`: $\alpha \ge 1/3, n \ge 6 \implies F(n, \alpha) \ge 5$ (singleton $e = 3$ at $m = 4$, $6 \nmid 3 \cdot 15$).
    - `six_le_F`: $\alpha \ge 2/5, n \ge 6 \implies F(n, \alpha) \ge 6$ (singleton $e = 5$ at $m = 5$, $10 \nmid 5 \cdot 15$).
    - `seven_le_F`: $\alpha \ge 7/15, n \ge 6 \implies F(n, \alpha) \ge 7$ (no integer in $(7, 8)$ at $m = 6$).
    - `eight_le_F`: $\alpha \ge 10/21, n \ge 7 \implies F(n, \alpha) \ge 8$ (no integer in $(10, 11)$ at $m = 7$).

- **Top-Jump Characterization (`F_eq_succ_iff`, `F_eq_succ_iff_odd`, `F_eq_succ_iff_even`, `F_half`)**:
  - For all $n \in \mathbb{N}$ and $\alpha \in \mathbb{R}$, $F(n, \alpha) = n + 1$ iff no integer $0 \le e \le \binom{n}{2}$ satisfies $\alpha\binom{n}{2} < e < (1-\alpha)\binom{n}{2}$.
  - In particular, $F(n, 1/2) = n + 1$ for all $n$.
  - For $n \ge 2$ with $\binom{n}{2}$ odd: $F(n, \alpha) = n + 1 \iff \alpha \ge \frac{1}{2} - \frac{1}{2\binom{n}{2}}$.
  - For $n \ge 2$ with $\binom{n}{2}$ even: $F(n, \alpha) = n + 1 \iff \alpha \ge \frac{1}{2}$.
  *Triviality check:* Non-vacuous for all $n \ge 2$ (both odd and even $\binom{n}{2}$ occur infinitely often: e.g., $n = 3, 6, 7$ odd; $n = 4, 5, 8$ even). Note that when $\binom{n}{2}$ is odd, $F(n, \alpha)$ reaches the vacuous top value $n + 1$ *strictly inside* $[0, 1/2)$ on $[\frac{1}{2} - \frac{1}{2\binom{n}{2}}, \frac{1}{2})$.

- **Zero-Plateau Theorem (`F_eq_zero_of_lt`)**:
  For every $n \ge 3$ and every $\alpha \in \mathbb{R}$ with $0 \le \alpha < 1/\binom{n}{2}$, $F(n, \alpha) = F(n, 0)$.
  *Triviality check:* Since $n \ge 3$, $\binom{n}{2} \ge 3$, so $[0, 1/\binom{n}{2})$ is a nonempty interval strictly inside $[0, 1/2)$ (and $n \ge 3$ rules out $1/0$ division degeneracies at $n \in \{0, 1\}$).

---

### 1.4 Window Propagation Lower Bounds (`Propagation_STATEMENTS_ONLY.lean`)

- **`edgeCount_in_propagated_window`**:
  If $3 \le m \le n$ and every $m$-subset of $G$ on $\mathrm{Fin}\; n$ has edge count in $[a, b]$, then for every $i \in \mathbb{N}$ with $m + i \le n$, every $(m + i)$-subset $Z$ has edge count in $[\mathrm{winLo}(m, a, i), \mathrm{winHi}(m, b, i)]$.

- **`F_gt_of_window_dead`**:
  If $3 \le m \le j \le n$, every integer $e \in (\alpha\binom{m}{2}, (1-\alpha)\binom{m}{2})$ lies in $[a, b]$, and $\mathrm{winHi}(m, b, j - m) < \mathrm{winLo}(m, a, j - m)$, then $F(n, \alpha) > m$.

- **Five Headline Propagation Lower Bounds (`erdos_563_propagation_bounds` and individual lemmas)**:
  1. `seven_le_F_of_two_fifths`: For every $n \ge 10$ and $\alpha \ge 2/5$, $F(n, \alpha) \ge 7$.
  2. `eleven_le_F`: For every $n \ge 14$ and $\alpha \ge 7/15$, $F(n, \alpha) \ge 11$.
  3. `thirteen_le_F`: For every $n \ge 22$ and $\alpha \ge 7/15$, $F(n, \alpha) \ge 13$.
  4. **`seventeen_le_F`**: For every $n \ge 30$ and $\alpha \ge 7/15$, $F(n, \alpha) \ge 17$.
  5. **`twentythree_le_F`**: For every $n \ge 42$ and $\alpha \ge 10/21$, $F(n, \alpha) \ge 23$.

  *Independent arithmetic verification of all five windows:*

  | Theorem | $m$ | $\binom{m}{2}$ | $\alpha$ threshold | Strict open interval at $m$ | Initial $[a, b]$ | Last live size $j-1$ | Death size $j$ | Conclusion |
  |---|---|---|---|---|---|---|---|---|
  | `seven_le_F_of_two_fifths` | 6 | 15 | $2/5$ | $(6, 9)$ | $[7, 8]$ | $j-1=9$: $[18, 18]$ | $j=10$: $[23, 22]$ | $F(n,\alpha) \ge 7$ ($n \ge 10$) |
  | `eleven_le_F` | 10 | 45 | $7/15$ | $(21, 24)$ | $[22, 23]$ | $j-1=13$: $[39, 39]$ | $j=14$: $[46, 45]$ | $F(n,\alpha) \ge 11$ ($n \ge 14$) |
  | `thirteen_le_F` | 12 | 66 | $7/15$ | $(30.8, 35.2)$ | $[31, 35]$ | $j-1=21$: $[105, 105]$ | $j=22$: $[116, 115]$ | $F(n,\alpha) \ge 13$ ($n \ge 22$) |
  | `seventeen_le_F` | 16 | 120 | $7/15$ | $(56, 64)$ | $[57, 63]$ | $j-1=29$: $[203, 203]$ | $j=30$: $[218, 217]$ | $F(n,\alpha) \ge 17$ ($n \ge 30$) |
  | `twentythree_le_F` | 22 | 231 | $10/21$ | $(110, 121)$ | $[111, 120]$ | $j-1=41$: $[410, 410]$ | $j=42$: $[431, 430]$ | $F(n,\alpha) \ge 23$ ($n \ge 42$) |

  *Triviality check:* All five thresholds satisfy $2/5 < 7/15 < 10/21 < 1/2$, so every theorem applies non-vacuously on a non-empty subinterval of $[0, 1/2)$ (where $F(n, \alpha) = O_\alpha(\log n)$ asymptotically and is far below $n + 1$). Note that the upper bound $\alpha < 1/2$ is omitted from the hypotheses, which makes each theorem strictly *stronger* (for $\alpha \ge 1/2$, $F(n, \alpha) = n + 1$, which trivially exceeds the stated bound).

---

### 1.5 Ramsey Theory and Logarithmic Lower Bound (`Ramsey_STATEMENTS_ONLY.lean`)

- **`es_aux` & `exists_mono_clique`**:
  Erdős–Szekeres theorem: for all $k, l \ge 1$, every simple graph on a finite type $V$ with $|V| \ge \binom{k+l-2}{k-1}$ contains a $k$-clique or an independent $l$-set; in particular, for $k \ge 2$ and $n \ge \binom{2k-2}{k-1}$, every graph on $\mathrm{Fin}\; n$ has a monochromatic $k$-clique.
- **`four_le_F_ramsey`**: For $n \ge 6$ and $\alpha \ge 0$, $F(n, \alpha) \ge 4$ (from $R(3, 3) \le \binom{4}{2} = 6$).
- **`card_lt_choose_of_hasBalancedSubsets` & `card_lt_pow_of_hasBalancedSubsets`**:
  If $2 \le m \le n$, $\alpha \ge 0$, and $G$ satisfies `HasBalancedSubsets n m α G`, then $n < \binom{2m-2}{m-1}$ and $n < 4^{m-1}$.
- **`F_gt_log`**:
  For every integer $n \ge 1$ and every real $\alpha \ge 0$,
  $$\frac{\log n}{\log 4} < F(n, \alpha).$$
  *Triviality check:* Non-vacuous and genuinely informative for all $n \ge 1, \alpha \in [0, 1/2)$ (gives $\liminf_{n \to \infty} F(n, \alpha)/\log n \ge 1/\log 4 > 0$). Also valid for $\alpha \ge 1/2$ since $F(n, \alpha) = n + 1 > \log_4 n$.
- **`hasBalancedSubsets_zero_iff`**:
  For $m \ge 2$ and any graph $G$ on $\mathrm{Fin}\; n$, `HasBalancedSubsets n m 0 G` holds iff $G$ contains neither a red $m$-clique nor a blue $m$-clique (identifying $F(n, 0)$ with the inverse diagonal Ramsey function $\min\{m \mid R(m, m) > n\}$ for $n \ge 1$).

---

### 1.6 Exact Small-$n$ Values for $n \le 8$ (`Table_STATEMENTS_ONLY.lean`)

The individual theorems `F_three` through `F_eight_eight` and `F_eight_bounds` assert exact values (and one tight bracket) of $F(n, \alpha)$ across the partition of $[0, 1/2)$ at $1/3 < 2/5 < 7/15 < 10/21 < 1/2$:

| $n$ | $[0, 1/3)$ | $[1/3, 2/5)$ | $[2/5, 7/15)$ | $[7/15, 10/21)$ | $[10/21, 1/2)$ |
|---|---|---|---|---|---|
| 3 (`F_three`, `F_three_top`) | $3$ | $4$ | $4$ | $4$ | $4$ |
| 4 (`F_four`, `F_four_top`) | $3$ | $4$ | $4$ | $4$ | $4$ |
| 5 (`F_five`, `F_five_top`) | $3$ | $4$ | $4$ | $4$ | $4$ |
| 6 (`F_six`, `F_six_five`, `F_six_six`, `F_six_seven`) | $4$ | $5$ | $6$ | $7$ | $7$ |
| 7 (`F_seven`, `F_seven_five`, `F_seven_six`, `F_seven_seven`, `F_seven_eight`) | $4$ | $5$ | $6$ | $7$ | $8$ |
| 8 (`F_eight`, `F_eight_five`, `F_eight_bounds`, `F_eight_seven`, `F_eight_eight`) | $4$ | $5$ | $6 \le F \le 7$ | $7$ | $8$ |

- **`erdos_563_exact_small_values`**: Conjunction bundling the exact equalities:
  - $\alpha \in [0, 1/3)$: $F(3,\alpha)=F(4,\alpha)=F(5,\alpha)=3$ and $F(6,\alpha)=F(7,\alpha)=F(8,\alpha)=4$;
  - $\alpha \in [1/3, 2/5)$: $F(3,\alpha)=F(4,\alpha)=F(5,\alpha)=4$ and $F(6,\alpha)=F(7,\alpha)=F(8,\alpha)=5$;
  - $\alpha \in [2/5, 7/15)$: $F(6,\alpha)=F(7,\alpha)=6$;
  - $\alpha \in [7/15, 10/21)$: $F(6,\alpha)=F(7,\alpha)=F(8,\alpha)=7$;
  - $\alpha \in [10/21, 1/2)$: $F(7,\alpha)=F(8,\alpha)=8$.
- *Triviality & arithmetic check:* All five intervals are nonempty ($0 < 35/105 < 42/105 < 49/105 < 50/105 < 52.5/105$). Every stated equality matches the mathematical obstructions and witness edge-count windows verified in `Table_STATEMENTS_ONLY.lean` and `Witnesses_STATEMENTS_ONLY.lean`.

---

### 1.7 Upstream Bridge (`UpstreamCheck_STATEMENTS_ONLY.lean`)

- **`upstream_hasBalancedSubsets`**: `@Erdos563Struct.HasBalancedSubsets = @Erdos563.HasBalancedSubsets`.
- **`upstream_F`**: `Erdos563Struct.F = Erdos563.F`.
- **Five bridged headline theorems stated directly in terms of `Erdos563.F`**:
  1. `erdos_563_exact_small_values_upstream` (mirrors `erdos_563_exact_small_values`),
  2. `erdos_563_propagation_bounds_upstream` (mirrors `erdos_563_propagation_bounds`),
  3. `erdos_563_log_lower_bound_upstream` (mirrors `F_gt_log`),
  4. `erdos_563_plateau_upstream` (mirrors `F_eq_zero_of_lt`),
  5. `erdos_563_jump_upstream` (mirrors `F_eq_succ_iff`).

---

## 2. Comparison Against `UPSTREAM_563.lean` (Commit `2b2948b7`)

### 2.1 Verbatim Definition Comparison

| Aspect | `UPSTREAM_563.lean` (`Erdos563`) | `Definitions_STATEMENTS_ONLY.lean` (`Erdos563Struct`) | Match? |
|---|---|---|---|
| Edge 2-coloring model | `SimpleGraph (Fin n)` (loopless, symmetric) | `SimpleGraph (Fin n)` (loopless, symmetric) | Exact |
| Subset balance predicate | `∀ (X : Finset (Fin n)), m ≤ X.card → α * (X.card.choose 2 : ℝ) < ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) ∧ ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) < (1 - α) * (X.card.choose 2 : ℝ)` | Identical token-for-token | Exact (`rfl`) |
| `Classical` scope | `open scoped Classical in` on both defs | `open scoped Classical` at file scope | Exact (`rfl`) |
| `F` definition | `sInf {m \| ∃ (G : SimpleGraph (Fin n)), HasBalancedSubsets n m α G}` | Identical token-for-token | Exact (`rfl`) |
| Quantifier order | `sInf {m \| ∃ G, ∀ X, m ≤ \|X\| → ...}` (one coloring $G$ works for all $X$) | Identical | Exact |

### 2.2 `sInf ∅ = 0` Convention Check in `ℕ`

In Mathlib, `sInf (∅ : Set ℕ) = 0`, which is a frequent source of silent vacuity bugs. Here, **the `sInf ∅ = 0` trap cannot occur**:
- For every $n \in \mathbb{N}$, every $\alpha \in \mathbb{R}$, and any graph $G : \mathrm{SimpleGraph}\; (\mathrm{Fin}\; n)$, `HasBalancedSubsets n (n + 1) α G` holds vacuously because every $X : \mathrm{Finset}\; (\mathrm{Fin}\; n)$ satisfies $|X| \le n < n + 1$.
- Hence $n + 1 \in \{m \mid \exists G, \mathrm{HasBalancedSubsets}\; n\; m\; \alpha\; G\}$ unconditionally, so the set is always nonempty, `F n α` is always its genuine minimum (`F_spec`), and $F(n, \alpha) \le n + 1$ always (`F_le_succ`).
- Conversely, this means `UPSTREAM_563.lean`'s own definition assigns the vacuous ceiling value $F(n, \alpha) = n + 1$ whenever no graph on $n$ vertices is balanced on $\mathrm{Finset.univ}$ (including for all $\alpha \ge 1/2$, and for $\alpha \in [\frac{1}{2} - \frac{1}{2\binom{n}{2}}, \frac{1}{2})$ when $\binom{n}{2}$ is odd). The local theorems (`F_zero`, `F_one`, `F_two`, `F_eq_succ_iff`, `F_three_top`, `F_six_seven`, `F_seven_eight`) faithfully capture this exact upstream behavior.

### 2.3 Strict vs Non-Strict Inequalities

- Subset size threshold: `m ≤ X.card` (non-strict $\ge$), matching "$|X| \ge m$".
- Color edge counts: `α * (X.card.choose 2 : ℝ) < e` and `e < (1 - α) * (X.card.choose 2 : ℝ)` (both strict $<$), matching "more than $\alpha \binom{|X|}{2}$ edges of each color" (since the second color has $\binom{|X|}{2} - e$ edges, and $\binom{|X|}{2} - e > \alpha\binom{|X|}{2} \iff e < (1 - \alpha)\binom{|X|}{2}$).
- Strictness is load-bearing for:
  - $\alpha = 0$ (where strictness rules out monochromatic cliques, $0 < e < \binom{|X|}{2}$);
  - all exact jump thresholds ($\alpha \ge 1/3$ for $n = 3$, $\alpha \ge 7/15$ for $n = 6$, $\alpha \ge 10/21$ for $n = 7$);
  - the propagation windows (e.g., at $m = 16, \alpha = 7/15$, strict $(56, 64)$ gives $[57, 63]$ which dies at $j = 30$, whereas non-strict $[56, 64]$ would not).
- Every local theorem is 100% consistent with the upstream strictness convention.

---

## 3. Audit for Vacuity, Degenerate Hypotheses, and Coercion Traps

1. **Rational/real literals (`ℚ` vs `ℝ`)**:
   Every fraction (`1 / 3`, `2 / 5`, `7 / 15`, `10 / 21`, `1 / 2`) in `Structural`, `Propagation`, `Table`, `Witnesses`, and `UpstreamCheck` is typed at `ℝ` (either directly via comparison with `α : ℝ`, application to `F n`, or explicit `: ℝ` ascription). None silently collapses to `ℕ` integer division.
2. **Explicit `ℕ` division**:
   - `cast_div_two_of_even` and `cast_div_two_of_odd` explicitly handle `C % 2 = 0` and `C % 2 = 1` before casting `C / 2 : ℕ` to `ℝ`.
   - `winLo` and `winHi` intentionally use `ℕ` division by `m + i - 1`; both theorems referencing them (`edgeCount_in_propagated_window`, `F_gt_of_window_dead`) require `3 ≤ m`, ensuring `m + i - 1 ≥ 2 > 0` (no division by zero, no `ℕ` underflow).
3. **`ℕ` subtraction traps**:
   - `sum_erase_edgeCount` (`Z.card - 2`): verified for $|Z| \in \{0, 1, 2, \ge 3\}$ — holds in all cases because `edgeCount G Z = 0` when $|Z| < 2$.
   - `sum_powersetCard_edgeCount` (`k - 1` with `Z.card = k + 1`): verified for $k \in \{0, 1, \ge 2\}$ — both sides are $0$ for $k \in \{0, 1\}$.
   - `window_subset_of_le`, `no_integer_of_le`, `F_gt_of_singleton_window` (`((a - 1 : ℕ) : ℝ)`): verified for $a = 0$ (where `0 ≤ e` holds trivially in `window_subset_of_le`, and `(1 - c) * C ≤ 0` with `C > 0` forces `1 ≤ α` in `no_integer_of_le`) and $a \ge 1$.
   - `F_gt_of_window_dead` (`j - m`): guarded by `hmj : m ≤ j`.
   - `es_aux` (`k + l - 2`, `k - 1`): guarded by `1 ≤ k`, `1 ≤ l`.
   - `exists_mono_clique`, `card_lt_choose_of_hasBalancedSubsets`, `card_lt_pow_of_hasBalancedSubsets` (`2 * k - 2`, `k - 1`, `m - 1`): guarded by `2 ≤ k` / `2 ≤ m`.
4. **`Finset.card` vs `Nat.choose`**:
   All binomial coefficients use `X.card.choose 2` or `m.choose 2` cast cleanly to `ℝ`, matching `UPSTREAM_563.lean`. `edgeCount_eq` bridges `Set.ncard` to `(G.induce (X : Set (Fin n))).edgeFinset.card`.
5. **Non-vacuity witnesses (`Witnesses_STATEMENTS_ONLY.lean`)**:
   - Confirms non-emptiness of all five $\alpha$-intervals inside $[0, 1/2)$, joint satisfiability of the $n$ thresholds ($n = 42$), and joint satisfiability of `(7 / 15 ≤ 7 / 15 ∧ 30 ≤ 30)`.
   - Evaluates `edgeCount` by `decide` on concrete small graphs (`⊤`, `⊥`, `edge3`, `path4`, `pentagon`, `twoTriangles`, `sevenEdges`, `sevenEleven`, `bipartite34`, `hepta`, `eightFourteen`, `bipartite44`, `eightTen`).
   - Evaluates `winLo` and `winHi` by `decide` at the last live step and death step for all five propagation bounds plus the constant-count obstruction at $m = 4, t = 3, j = 6$.

---

## 4. Non-Blocking Observations and Scope Notes

None of the following are mismatches or vacuity bugs, but reviewers and readers should be aware of them:

1. **Unguarded upper bound $\alpha < 1/2$ in lower-bound theorems**:
   `erdos_563_propagation_bounds(_upstream)`, `F_gt_log` (`erdos_563_log_lower_bound_upstream`), `four_le_F`..`eight_le_F`, and `F_eq_succ_iff` do not restrict $\alpha < 1/2$. As noted above, this makes them strictly stronger and remains completely non-trivial on $[c, 1/2) \subset [0, 1/2)$, while for $\alpha \ge 1/2$ they hold via $F(n, \alpha) = n + 1$.
2. **Summary conjunction vs individual `Table` theorems**:
   - For $n = 8$ and $\alpha \in [2/5, 7/15)$, only `6 ≤ F 8 α ∧ F 8 α ≤ 7` (`F_eight_bounds`) is formalized in Lean — not the exact value $7$. This is transparently noted in the `Table_STATEMENTS_ONLY.lean` docstring and correctly omitted from `erdos_563_exact_small_values(_upstream)`.
   - In `erdos_563_exact_small_values` (and `erdos_563_exact_small_values_upstream`), the bundled conjunction omits $n \in \{3, 4, 5\}$ on $[2/5, 1/2)$ and $n = 6$ on $[10/21, 1/2)$, even though those exact values *are* proved by the individual theorems `F_three_top`, `F_four_top`, `F_five_top`, and `F_six_seven` in `Table_STATEMENTS_ONLY.lean`.
3. **Minor cosmetic signature items**:
   - `edgeCount_top` in `Ramsey_STATEMENTS_ONLY.lean` takes an unused explicit parameter `(G : SimpleGraph (Fin n))`.
   - `balancedCard_iff_zero_of_lt` and `not_balancedCard_of_mono_clique` in `Structural_STATEMENTS_ONLY.lean` carry unused hypotheses `_hX` and `_hX2`.
   - `Witnesses_STATEMENTS_ONLY.lean` checks `edgeCount` and `winLo`/`winHi` directly (not `F`, which is `noncomputable`), and omits explicit witness `example`s for the `odd`/`even` jump and `plateau` hypotheses (all of which are trivially satisfiable at $n = 3$ and $n = 4$).
   - Concrete witness graph definitions (`edge3`, ..., `eightTen`) were stripped from `Table_STATEMENTS_ONLY.lean`; they do not appear in any headline theorem statement.

---

## 5. What Remains Open in `UPSTREAM_563.lean`

`UPSTREAM_563.lean` poses the open conjecture:
```lean
theorem erdos_563 :
    ∀ (α : ℝ), 0 ≤ α → α < 1 / 2 →
      ∃ (c : ℝ), 0 < c ∧
        Tendsto (fun n : ℕ => (F n α : ℝ) / Real.log n) atTop (nhds c)
```
That is, for every $0 \le \alpha < 1/2$, there exists a constant $c_\alpha > 0$ such that $F(n, \alpha) \sim c_\alpha \log n$ as $n \to \infty$.

**Nothing in the inspected packet proves or bridges `Erdos563.erdos_563`.** Specifically, the following remain completely open:
1. **Logarithmic upper bound:** No upper bound of the form $F(n, \alpha) \le C_\alpha \log n$ (e.g., via probabilistic 2-colorings) is stated or bridged here. Only the logarithmic *lower* bound $F(n, \alpha) > \log n / \log 4$ (`F_gt_log`) is present.
2. **Existence of the asymptotic constant $c_\alpha$:** Showing that $F(n, \alpha) / \log n$ converges to a positive limit $c_\alpha$ for every $\alpha \in [0, 1/2)$ remains wide open (already for $\alpha = 0$, this is equivalent to the existence of $\lim_{m \to \infty} R(m, m)^{1/m}$ for diagonal Ramsey numbers).
3. **Finite gap in the small-$n$ table:** Within the formalized small-$n$ table itself, the exact value of $F(8, \alpha)$ on $[2/5, 7/15)$ remains unformalized (only $6 \le F(8, \alpha) \le 7$ is stated in Lean).

---

## 6. Verdict

**Verdict: `MATCH / NON-VACUOUS`**

- `Erdos563Struct.HasBalancedSubsets` and `Erdos563Struct.F` match `UPSTREAM_563.lean` (`2b2948b7`) verbatim (`rfl`), with `sInf ∅ = 0` provably unreachable, strictness `<` and quantifier order preserved exactly, and `UpstreamCheck_STATEMENTS_ONLY.lean` restating the five headline theorems directly on `Erdos563.F`.
- Every inspected theorem — including `F(n, α) ≥ 17` for $n \ge 30, \alpha \ge 7/15$, `F(n, α) ≥ 23` for $n \ge 42, \alpha \ge 10/21$, the small-$n$ exact values for $n \le 8$, heredity, jump, plateau, and the Ramsey log lower bound — is mathematically accurate, free of coercion or `ℕ`-subtraction bugs, and non-vacuous.
- `Erdos563.erdos_563` itself remains open and unbridged (as documented in `UPSTREAM_COMMIT.txt`).
