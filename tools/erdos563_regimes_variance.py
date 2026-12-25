#!/usr/bin/env python3
"""check-first verifier for the v0.3.0 claims on Erdos #563 (exact integer arithmetic; no floating point
decides anything).

Definitions are those of FormalConjectures/ErdosProblems/563.lean as copied in Erdos563/Definitions.lean;
`winLo` / `winHi` are the recursions of Erdos563/Propagation.lean.  A colouring of K_n is a bit mask over its
edges; e(X) is the number of red edges inside X; `subsets` and the variance `Q` are those of
Erdos563/Variance.lean.  For a symmetric window [a, C(m,2) - a] of width sigma = C(m,2) - 2a, propagated from
the size m, the claims of Erdos563/Regimes.lean, Erdos563/Variance.lean and Erdos563/Subcritical.lean are:

A. THE THREE REGIMES OF A SYMMETRIC WINDOW (Erdos563/Regimes.lean).
   A1  the recursion A -> ceil((j+1)A/(j-1)), B -> floor((j+1)B/(j-1)) keeps A + B = C(j,2) at every size j;
   A2  exact dichotomy, sigma = width at size m: dying iff 2 sigma < 2 floor(m/2) (the width loses one at
       every odd step; the window is empty, by exactly one, at size m + 2 sigma + 2 for even m and
       m + 2 sigma + 1 for odd m, and at no earlier size); subcritical iff floor(m/2) <= sigma <= m - 2
       (the width gains one at every odd step; never empty); supercritical iff sigma >= m - 1 (never empty).
B. THE SECOND MOMENT (Erdos563/Variance.lean), for a graph G on n vertices, E = |E(G)|, T = sum deg(v)(deg(v)-1).
   B1  sum_{|X|=j} e(X) = E C(n-2,j-2) and sum_{|X|=j} e(X)^2 = E C(n-2,j-2) + T C(n-3,j-3) + (E^2-E-T) C(n-4,j-4);
   B2  Cauchy-Schwarz on the degrees: n T + 2 n E >= 4 E^2;
   B3  with N2 = n(n-1), J2 = j(j-1), Q = sum_{|X|=j} (N2 e(X) - J2 E)^2, the exact identity
       (n-2)(n-3) Q = N2 C(n-2,j-2) (n-j)(n-j-1) E (N2 - 2E) + C(n,j) J2 (j-2)(n-j)(n-1) (nT + 2nE - 4E^2)
       (Lean `Q_identity`), and its lower bound `Q_lower` (truncated subtraction, every j >= 4);
   B4  the two key inequalities on every graph whose j-sets and whose whole vertex set lie in the propagated
       symmetric windows: (n-2)(n-3) Q >= N2 C2 (n-j)(n-j-1) E (N2 - 2E) and 4 J2 Q <= N2 C2 (N2 sj + J2 sn)^2.
C. THE FINAL INEQUALITY (Erdos563/Subcritical.lean), j = 10m + 1, n >= 100j, m >= 10:
   C1  for every subcritical width w (floor(m/2) <= w <= m - 2) of the window at size m, with the widths
       sj, sn of the propagated windows at the sizes j and n: 2 (n-2)(n-3) (N2 sj + J2 sn)^2 < J2 (n-j)(n-j-1) (N2^2 - 4 sn^2);
   C2  the same under the crude hypotheses of the Lean statement `C6_inequality`, 2 sj <= j + m - 3 and
       2 sn <= n + m - 3: the left side increases and the right side decreases in the widths, so the corner
       (largest sj, largest sn) is the worst case; the corner and a sample of smaller widths are checked;
   C3  crude bounds of the same kind as those of the Lean proof of `C6_inequality` (the Lean proof, `C6_main`,
       uses its own list), each on the same box: an exploration record.

Domains in the default mode.  A1: every window with a <= C(m,2)/4 and 3 <= m <= 12, 40 sizes ahead.  A2: every
symmetric window of size 3 <= m <= 40 (2679 windows), 200 sizes ahead for m <= 24 and 60 sizes ahead for
25 <= m <= 40.  B1, B2 and the identity of B3: every graph on 2 <= n <= 5 vertices and ten seeded random graphs on
each size 6 <= n <= 11 (1158 graphs, seed 563).  B4: every graph on 4 <= n <= 5 and twelve seeded random graphs on
each size 6 <= n <= 8, in the symmetric window of each size m whose width is the true range of the m-set edge
counts, at every size j at which all j-set counts lie in the propagated window.  The lower bound of B3 in its Lean
form: the 1158 graphs of B1 and every 4 <= j <= n + 2.  C1: m = 10..60, every subcritical width w, and n in
{100j, 100j+1, 100j+7, 200j, 500j}, with the true widths of the propagated windows.  C2: the same m, n in
{100j, 100j+1, 100j+3, 100j+13, 100j+101, 100j+1009, 200j, 500j, 1000j, 10^4 j, 10^5 j}, and a sample of the widths
(the smallest three, the largest three and a strided middle, for each of sj and sn), plus the monotonicity in the
widths on a finer sample.  C3: the m, widths and n of C1.

A pass is finite evidence on the stated domains (outcome: exhausted stated domain); the proofs are the Lean
kernels'.  Modes: default runs everything (exit 0; exit 10 on a `VIOLATION:`); --self-test plants violations
through the real check functions and expects exit 10 with one `VIOLATION:` line and one `CONTROL_OK` line per
plant (exit 2 if the checker is broken).  Deterministic output.  `--constants FILE` also writes the numeric
constants of the report as JSON to FILE (`-` for stdout; the repository's verify.sh does so).
"""

import json
import random
import sys
from math import comb, floor

EXIT_OK = 0
EXIT_VIOLATION = 10
EXIT_ERROR = 2


class Violation(Exception):
    pass


def fail(msg):
    raise Violation("VIOLATION: " + msg)


def check(cond, msg):
    if not cond:
        fail(msg)
    return cond


def cdiv(x, y):
    return -((-x) // y)


# ----------------------------------------------------------------------------------------------
# C1/C2: the window recursion
# ----------------------------------------------------------------------------------------------

def window_recursion(m, a, jmax):
    """Exact winLo/winHi recursion from the symmetric window [a, C(m,2)-a] at size m up to size jmax."""
    C = comb(m, 2)
    out = {m: (a, C - a)}
    A, B = a, C - a
    j = m
    while j < jmax:
        A = cdiv((j + 1) * A, j - 1)
        B = ((j + 1) * B) // (j - 1)
        j += 1
        out[j] = (A, B)
    return out


def check_symmetry(m_max, span):
    """C1."""
    steps = 0
    for m in range(3, m_max + 1):
        C = comb(m, 2)
        for a in range(0, C // 4 + 1):
            if a + (C - a) != C:
                fail(f"C1: window not symmetric at m={m} a={a}")
            rec = window_recursion(m, a, m + span)
            for j, (A, B) in rec.items():
                steps += 1
                if A + B != comb(j, 2):
                    fail(f"C1: A+B != C(j,2) at m={m} a={a} j={j}: {A}+{B} != {comb(j, 2)}")
    return {"m_max": m_max, "span": span, "steps": steps}


def regime_of(m, w, plant=None):
    """The claimed regime from C2 (P1 shifts the dying boundary by one)."""
    if plant == "P1":
        if 2 * w <= 2 * (m // 2):
            return "dying"
    elif 2 * w < 2 * (m // 2):
        return "dying"
    if w <= m - 2:
        return "subcritical"
    return "supercritical"


def closed_form_width(m, w, j, regime):
    """Claimed width at size j >= m in the given regime (dying / subcritical)."""
    if j == m:
        return w
    t = j - m if m % 2 == 1 else j - m - 1
    if regime == "dying":
        return w - cdiv(t, 2)
    return w + cdiv(t, 2)


def death_size(m, w, plant=None):
    d = m + 2 * w + (2 if m % 2 == 0 else 1)
    return d + 1 if plant == "P2" else d


def check_dichotomy(m_max, span_small, span_large, plant=None):
    """C2: regime, closed forms, exact death size, supercritical growth."""
    stats = {"dying": 0, "subcritical": 0, "supercritical": 0, "max_death_minus_m": 0}
    for m in range(3, m_max + 1):
        C = comb(m, 2)
        span = span_large if m <= 24 else span_small
        for w in range(0, C // 2 + 1):
            if (C - w) % 2:
                continue
            a = (C - w) // 2
            if not (2 * a + w == C):
                fail(f"C2: parity m={m} w={w}")
            regime = regime_of(m, w, plant)
            stats[regime] += 1
            rec = window_recursion(m, a, m + span)
            first_dead = None
            prev_w = None
            for j in range(m, m + span + 1):
                A, B = rec[j]
                wj = B - A
                if B < A:
                    if first_dead is None:
                        first_dead = j
                        if A != B + 1:
                            fail(f"C2: death not by exactly one at m={m} w={w} j={j}: A={A} B={B}")
                    continue
                if first_dead is not None:
                    fail(f"C2: window alive again after death m={m} w={w} j={j}")
                if not (wj == comb(j, 2) - 2 * A):
                    fail(f"C2: width bookkeeping m={m} w={w} j={j}")
                if regime in ("dying", "subcritical"):
                    cw = closed_form_width(m, w, j, regime)
                    if wj != cw:
                        fail(f"C2: closed form mismatch regime={regime} m={m} w={w} j={j}: {wj} != {cw}")
                else:
                    if not (wj >= j - 1):
                        fail(f"C2: supercritical width fell below j-1 m={m} w={w} j={j} wj={wj}")
                    if prev_w is not None and not (wj > prev_w):
                        fail(f"C2: supercritical width not strictly increasing m={m} w={w} j={j}")
                prev_w = wj
            if regime == "dying":
                if first_dead != death_size(m, w, plant):
                    fail(f"C2: death size m={m} w={w}: {first_dead} != {death_size(m, w, plant)}")
                stats["max_death_minus_m"] = max(stats["max_death_minus_m"], first_dead - m)
            else:
                if first_dead is not None:
                    fail(f"C2: {regime} window died m={m} w={w} at {first_dead}")
    return stats


# ----------------------------------------------------------------------------------------------
# C3/C4/C5: graphs
# ----------------------------------------------------------------------------------------------

def graph_stats(n, adj):
    deg = [sum(adj[u][v] for v in range(n)) for u in range(n)]
    E = sum(deg) // 2
    T = sum(d * (d - 1) for d in deg)
    return E, T, deg


def edge_count(adj, X):
    c = 0
    for i in range(len(X)):
        for k in range(i + 1, len(X)):
            c += adj[X[i]][X[k]]
    return c


def subsets(n, j):
    X = [0] * j

    def rec(i):
        if i == j:
            yield tuple(X)
            return
        start = X[i - 1] + 1 if i > 0 else 0
        for v in range(start, n - (j - i - 1)):
            X[i] = v
            yield from rec(i + 1)
    if j > 0:
        yield from rec(0)
    else:
        yield ()


def moments(n, adj, j):
    """returns (S1, S2): sum e(X), sum e(X)^2 over the j-subsets."""
    S1 = S2 = 0
    for X in subsets(n, j):
        c = edge_count(adj, X)
        S1 += c
        S2 += c * c
    return S1, S2


def _check_one_graph(n, adj, plant=None):
    E, T, _ = graph_stats(n, adj)
    Tp = T // 2 if plant == "P3" else T          # planted into the second-moment identity only
    cs = 5 if plant == "P3b" else 4                # planted into Cauchy–Schwarz only
    for j in range(2, n + 1):
        S1, S2 = moments(n, adj, j)
        C2 = comb(n - 2, j - 2)
        C3 = comb(n - 3, j - 3) if j >= 3 else 0
        C4 = comb(n - 4, j - 4) if j >= 4 else 0
        if S1 != E * C2:
            fail(f"C3: first moment n={n} j={j}: {S1} != {E * C2}")
        if S2 != E * C2 + Tp * C3 + (E * E - E - Tp) * C4:
            fail(f"C3: second moment n={n} j={j}: {S2} != {E * C2 + Tp * C3 + (E * E - E - Tp) * C4}")
        if n * (T + 2 * E) < cs * E * E:
            fail(f"C4: Cauchy–Schwarz n={n}: {n * (T + 2 * E)} < {cs * E * E}")


def random_graph(n, rng):
    p = rng.choice([0.5, 0.5, 0.3, 0.7, 0.1, 0.9])
    adj = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < p:
                adj[u][v] = adj[v][u] = 1
    return adj


def check_second_moment(n_max_exh, n_rand, trials, seed, plant=None):
    """C3 and C4 on exhaustive small graphs and seeded random graphs."""
    graphs = 0
    for n in range(2, n_max_exh + 1):
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        for mask in range(1 << len(pairs)):
            adj = [[0] * n for _ in range(n)]
            for idx, (u, v) in enumerate(pairs):
                if mask >> idx & 1:
                    adj[u][v] = adj[v][u] = 1
            graphs += 1
            _check_one_graph(n, adj, plant)
    rng = random.Random(seed)
    for n in range(n_max_exh + 1, n_rand + 1):
        for _ in range(trials):
            graphs += 1
            _check_one_graph(n, random_graph(n, rng), plant)
    return {"graphs": graphs, "n_max_exh": n_max_exh, "n_rand": n_rand, "trials": trials}


def check_key_inequalities(n_max, n_rand, trials, seed):
    """C5 on real graphs: for every graph on n vertices, every m, and the symmetric window whose width is
    the true range of the m-set edge counts (so the hypothesis holds by construction), the lower and the
    upper key inequality hold at every size j >= m for which all j-set counts lie in the window."""
    rng = random.Random(seed)
    tested = 0
    worst_low = None
    worst_up = None
    for n in range(4, n_rand + 1):
        graphs = []
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        if n <= n_max:
            for mask in range(1 << len(pairs)):
                adj = [[0] * n for _ in range(n)]
                for idx, (u, v) in enumerate(pairs):
                    if mask >> idx & 1:
                        adj[u][v] = adj[v][u] = 1
                graphs.append(adj)
        else:
            graphs = [random_graph(n, rng) for _ in range(trials)]
        N2 = n * (n - 1)
        for adj in graphs:
            E, T, _ = graph_stats(n, adj)
            counts = {j: [edge_count(adj, X) for X in subsets(n, j)] for j in range(3, n + 1)}
            for m in range(3, n):
                vals = counts[m]
                lo, hi = min(vals), max(vals)
                C = comb(m, 2)
                sigma = max(2 * hi - C, C - 2 * lo)
                if sigma % 2 != C % 2:
                    sigma += 1
                A = (C - sigma) // 2
                if sigma < 0 or A < 0:
                    continue
                rec = window_recursion(m, A, n)
                for j in range(m, n + 1):
                    Aj, Bj = rec[j]
                    cj = counts[j]
                    if not all(Aj <= c <= Bj for c in cj):
                        continue
                    J2 = j * (j - 1)
                    C2 = comb(n - 2, j - 2)
                    Q = sum((N2 * c - J2 * E) ** 2 for c in cj)
                    low = (n - 2) * (n - 3) * Q
                    lowb = N2 * C2 * (n - j) * (n - j - 1) * E * (N2 - 2 * E)
                    if N2 - 2 * E >= 0:
                        if low < lowb:
                            fail(f"C5: lower bound fails n={n} m={m} j={j}: {low} < {lowb}")
                        tested += 1
                        worst_low = min(worst_low, low - lowb) if worst_low is not None else low - lowb
                    sj = Bj - Aj
                    sn = rec[n][1] - rec[n][0]
                    up = 4 * J2 * Q
                    upb = N2 * C2 * (N2 * sj + J2 * sn) ** 2
                    if up > upb:
                        fail(f"C5: upper bound fails n={n} m={m} j={j}: {up} > {upb}")
                    worst_up = max(worst_up, up - upb) if worst_up is not None else up - upb
    return {"tested_lower": tested, "worst_low_margin": worst_low, "worst_up_margin": worst_up}


# ----------------------------------------------------------------------------------------------
# C8: the exact two-term identity (Lean Q_identity) and its Lean-form lower bound (Q_lower)
# ----------------------------------------------------------------------------------------------

def tsub(a, b):
    """Truncated natural subtraction, as in the Lean statements."""
    return a - b if a >= b else 0


def key_identity(n, j, E, T, Q, plant=None):
    """C8: returns (lhs, rhs) of Lean Q_identity.  P6 replaces (n - 1) by n in the second term."""
    N2, J2 = n * (n - 1), j * (j - 1)
    C, C2 = comb(n, j), comb(n - 2, j - 2)
    fac = n if plant == "P6" else n - 1
    lhs = (n - 2) * (n - 3) * Q
    rhs = (N2 * C2 * (n - j) * (n - j - 1) * E * (N2 - 2 * E)
           + C * J2 * (j - 2) * (n - j) * fac * (n * T + 2 * n * E - 4 * E * E))
    return lhs, rhs


def lower_bound(n, j, E, T, Q):
    """C8: Lean Q_lower, with truncated subtraction, valid for every j >= 4 (also j >= n)."""
    N2 = n * (n - 1)
    C2 = comb(n - 2, j - 2) if j >= 2 else 0
    return (N2 * C2 * tsub(n, j) * tsub(tsub(n, j), 1) * E * (N2 - 2 * E),
            tsub(n, 2) * tsub(n, 3) * Q)


def check_identity(n_max_exh, n_rand, trials, seed, plant=None):
    """C8 on exhaustive small graphs and seeded random graphs."""
    rng = random.Random(seed)
    graphs = []
    for n in range(2, n_max_exh + 1):
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        for mask in range(1 << len(pairs)):
            adj = [[0] * n for _ in range(n)]
            for idx, (u, v) in enumerate(pairs):
                if mask >> idx & 1:
                    adj[u][v] = adj[v][u] = 1
            graphs.append((n, adj))
    for n in range(n_max_exh + 1, n_rand + 1):
        for _ in range(trials):
            graphs.append((n, random_graph(n, rng)))
    tested = 0
    worst = None
    for n, adj in graphs:
        E, T, _ = graph_stats(n, adj)
        N2 = n * (n - 1)
        for j in range(4, n + 3):
            J2 = j * (j - 1)
            Q = sum((N2 * c - J2 * E) ** 2 for c in (edge_count(adj, X) for X in subsets(n, j)))
            lo, hi = lower_bound(n, j, E, T, Q)
            if lo > hi:
                fail(f"C8: Q_lower fails n={n} j={j}: {lo} > {hi}")
            tested += 1
            margin = hi - lo
            worst = min(worst, margin) if worst is not None else margin
            if j + 1 <= n:
                lhs, rhs = key_identity(n, j, E, T, Q, plant)
                if lhs != rhs:
                    fail(f"C8: exact identity fails n={n} j={j}: {lhs} != {rhs}")
    return {"graphs": len(graphs), "tested_lower": tested, "worst_low_margin": worst}


# ----------------------------------------------------------------------------------------------
# C9: the final inequality under its Lean (crude) hypotheses
# ----------------------------------------------------------------------------------------------

def c6_crude(m, n, sj, sn, lhs_const=2):
    """C9: returns (lhs, rhs, ok) of Lean C6_inequality with j = 10m + 1."""
    j = 10 * m + 1
    N2, J2 = n * (n - 1), j * (j - 1)
    lhs = lhs_const * (n - 2) * (n - 3) * (N2 * sj + J2 * sn) ** 2
    rhs = J2 * (n - j) * (n - j - 1) * (N2 * N2 - 4 * sn * sn)
    return lhs, rhs, lhs < rhs


def _grid(k, cap=24):
    """Indices 0..k-1 as a sample: the first and last `cap`, and a strided middle (never more than 3*cap)."""
    if k <= 2 * cap:
        return list(range(k))
    step = max(1, (k - 2 * cap) // cap)
    return list(range(cap)) + list(range(cap, k - cap, step)) + list(range(k - cap, k))


def c9_nsamples(nj):
    """The n-samples for C9: the threshold 100j and its neighbours, then five orders of magnitude."""
    return [nj, nj + 1, nj + 3, nj + 13, nj + 101, nj + 1009, 2 * nj, 5 * nj, 10 * nj, 100 * nj, 1000 * nj]


def check_c6_crude(m_min, m_max, lhs_const=2, full=False, nsamples=None):
    worst = None
    cases = 0
    nsamples = nsamples or c9_nsamples
    for m in range(m_min, m_max + 1):
        j = 10 * m + 1
        nj = 100 * j
        for n in nsamples(nj):
            sjmax = (j + m - 3) // 2          # largest sigma_j with 2*sigma_j <= j + m - 3
            snmax = (n + m - 3) // 2
            sjs = range(sjmax + 1) if full else _grid(sjmax + 1, 3)
            sns = range(snmax + 1) if full else _grid(snmax + 1, 3)
            for sj in sjs:
                for sn in sns:
                    lhs, rhs, ok = c6_crude(m, n, sj, sn, lhs_const)
                    cases += 1
                    if not ok:
                        fail(f"C9: crude final inequality fails n={n} m={m} sigma_j={sj} sigma_n={sn}: "
                             f"{lhs} >= {rhs}")
                    if lhs:
                        ratio = rhs / lhs
                        if worst is None or ratio < worst[0]:
                            worst = (ratio, n, m, sj, sn)
            # the monotonicity that makes the corner the worst case, on a finer sample
            for sj in _grid(sjmax):
                l1, r1, _ = c6_crude(m, n, sj, snmax, lhs_const)
                l2, r2, _ = c6_crude(m, n, sj + 1, snmax, lhs_const)
                check(l1 <= l2 and r1 == r2, f"C9: LHS not increasing in sigma_j n={n} m={m}")
            for sn in _grid(snmax):
                l1, r1, _ = c6_crude(m, n, sjmax, sn, lhs_const)
                l2, r2, _ = c6_crude(m, n, sjmax, sn + 1, lhs_const)
                check(l1 <= l2 and r2 <= r1, f"C9: monotonicity in sigma_n fails n={n} m={m}")
    return {"cases": cases, "worst_rhs_over_lhs": worst}


# ----------------------------------------------------------------------------------------------
# C6/C7: the final inequality and the crude bounds
# ----------------------------------------------------------------------------------------------

def subcritical_widths(m):
    C = comb(m, 2)
    return [w for w in range(m // 2, m - 1) if (C - w) % 2 == 0]


def final_inequality(n, m, w, jfun, lhs_const=2):
    """C6: returns (lhs, rhs, ok)."""
    j = jfun(m)
    sig_j = closed_form_width(m, w, j, "subcritical")
    sig_n = closed_form_width(m, w, n, "subcritical")
    N2, J2 = n * (n - 1), j * (j - 1)
    lhs = lhs_const * (n - 2) * (n - 3) * (N2 * sig_j + J2 * sig_n) ** 2
    rhs = J2 * (n - j) * (n - j - 1) * (N2 * N2 - 4 * sig_n * sig_n)
    return lhs, rhs, lhs < rhs


def check_final(m_min, m_max, jfun, nfun, nsamples, lhs_const=2):
    worst = None
    cases = 0
    for m in range(m_min, m_max + 1):
        for w in subcritical_widths(m):
            for n in nsamples(m, nfun):
                lhs, rhs, ok = final_inequality(n, m, w, jfun, lhs_const)
                cases += 1
                if not ok:
                    fail(f"C6: final inequality fails n={n} m={m} w={w}: {lhs} >= {rhs}")
                ratio = rhs / lhs if lhs else float("inf")
                if worst is None or ratio < worst[0]:
                    worst = (ratio, n, m, w)
    return {"cases": cases, "worst_rhs_over_lhs": worst}


def crude_bounds(n, m, w, jfun):
    """C7: the crude estimates used by the Lean proof (all must hold) for j = 10m+1, n >= 100j."""
    j = jfun(m)
    sig_j = closed_form_width(m, w, j, "subcritical")
    sig_n = closed_form_width(m, w, n, "subcritical")
    N2, J2 = n * (n - 1), j * (j - 1)
    S = N2 * sig_j + J2 * sig_n          # the quantity inside the square
    Sb = (n * n * (j + m) + j * j * (n + m))  # 2 * S <= Sb
    out = {}
    out["2*sig_j <= j + m - 3"] = 2 * sig_j <= j + m - 3
    out["2*sig_n <= n + m - 3"] = 2 * sig_n <= n + m - 3
    out["2*S <= n^2 (j+m) + j^2 (n+m)"] = 2 * S <= Sb
    out["10 m <= j"] = 10 * m <= j
    out["100 j <= n"] = 100 * j <= n
    out["1000 Sb <= 1111 j n^2"] = 1000 * Sb <= 1111 * j * n * n
    out["11 (j-1) >= 10 j"] = 11 * (j - 1) >= 10 * j
    out["50 (n-j-1) >= 49 n"] = 50 * (n - j - 1) >= 49 * n
    out["N2^2 - 4 sig_n^2 >= n^2 (n-2)^2"] = N2 * N2 - 4 * sig_n * sig_n >= n * n * (n - 2) * (n - 2)
    out["50 (n-2) >= 49 n"] = 50 * (n - 2) >= 49 * n
    out["(n+m)^2 <= n^2 (2n-3)"] = (n + m) * (n + m) <= n * n * (2 * n - 3)
    return out


def check_crude(m_min, m_max, jfun, nfun, nsamples):
    bad = {}
    for m in range(m_min, m_max + 1):
        for w in subcritical_widths(m):
            for n in nsamples(m, nfun):
                for key, ok in crude_bounds(n, m, w, jfun).items():
                    if not ok:
                        bad[key] = bad.get(key, 0) + 1
                        fail(f"C7: crude bound fails: {key} (n={n} m={m} w={w})")
    return bad


def run_all(quick, plant=None):
    report = {}
    cfg_sym = (12, 40) if not quick else (8, 20)
    cfg_dic = (40, 60, 200) if not quick else (24, 40, 100)
    cfg_final = (10, 60) if not quick else (10, 24)
    jfun = (lambda m: 10 * m + 1)
    nmin_crude = lambda m: 100 * (10 * m + 1)
    nmin = (lambda m: 20 * m) if plant == "P4" else nmin_crude   # P4: n too small for the inequality
    nsamples = lambda m, nf: [nf(m), nf(m) + 1, nf(m) + 7, 2 * nf(m), 5 * nf(m)]
    lhs_const = 4 if plant == "P5" else 2                          # P5: constant 2 strengthened to 4
    report["C1_symmetry"] = check_symmetry(*cfg_sym)
    report["C2_dichotomy"] = check_dichotomy(*cfg_dic, plant=plant)
    report["C3C4_moments"] = check_second_moment(5 if not quick else 4, 11 if not quick else 8,
                                                 10 if not quick else 6, 563, plant=plant)
    report["C5_key_inequalities"] = check_key_inequalities(5, 8 if not quick else 7, 12, 563)
    fin = check_final(cfg_final[0], cfg_final[1], jfun, nmin, nsamples, lhs_const)
    report["C6_final"] = fin
    report["C7_crude"] = check_crude(cfg_final[0], cfg_final[1], jfun, nmin_crude, nsamples)
    report["C8_identity"] = check_identity(5 if not quick else 4, 11 if not quick else 8,
                                           10 if not quick else 6, 563, plant=plant)
    # P7 strengthens the Lean constant 2 to 4 in the crude final inequality only (3 is not enough:
    # the worst ratio on the box is 1.60, see crude_worst_rhs_over_lhs).
    c9_const = 4 if plant == "P7" else 2
    if quick:
        crude = check_c6_crude(cfg_final[0], cfg_final[1], c9_const,
                               nsamples=lambda nj: [nj, nj + 1, nj + 13, 2 * nj, 100 * nj, 1000 * nj])
    else:
        crude = check_c6_crude(cfg_final[0], cfg_final[1], c9_const)
    report["C9_crude_final"] = crude
    report["constants"] = {
        "j_of_m": "10m+1", "n_min": "100j = 1000m+100", "m_min": cfg_final[0],
        "worst_rhs_over_lhs": fin["worst_rhs_over_lhs"][0] if fin["worst_rhs_over_lhs"] else None,
        "crude_worst_rhs_over_lhs": crude["worst_rhs_over_lhs"][0] if crude["worst_rhs_over_lhs"] else None,
        "crude_corner": "argmin (n, m, sigma_j, sigma_n)",
        "dying_condition": "2*sigma < 2*floor(m/2)",
        "death_size_even": "m+2*sigma+2", "death_size_odd": "m+2*sigma+1",
        "v020_constant_in_1_over_1_minus_2a": "1", "v030_constant": "2",
    }
    return report


PLANTS = [
    ("P1", "A2 dying boundary shifted by one (the boundary width enters the dying regime)"),
    ("P2", "A2 death size one too late"),
    ("P3", "B1 second moment with T replaced by T/2"),
    ("P3b", "B2 Cauchy-Schwarz constant 4 replaced by 5"),
    ("P4", "C1 n too small for the inequality (n = 20m)"),
    ("P5", "C1 left constant 2 strengthened to 4"),
    ("P6", "B3 identity with n in place of n - 1"),
    ("P7", "C2 crude inequality with left constant 2 strengthened to 4"),
]


def main(argv):
    self_test = "--self-test" in argv
    const_path = argv[argv.index("--constants") + 1] if "--constants" in argv else None
    if const_path in (None, "-") and "--constants" in argv and const_path is None:
        print("--constants needs a file name or `-`")
        return EXIT_ERROR
    if self_test:
        caught = controls = 0
        for plant, label in PLANTS:
            try:
                run_all(True, plant)
            except Violation as v:
                msg = str(v)
                if not msg.startswith("VIOLATION:"):
                    print("SELF-TEST FAIL: plant %s raised an unrelated failure: %s" % (plant, msg))
                    return EXIT_ERROR
                caught += 1
                print(msg.split("\n")[0])
            else:
                print("SELF-TEST FAIL: plant %s was NOT caught: %s" % (plant, label))
                return EXIT_ERROR
            try:
                run_all(True, None)
            except Violation as v:
                print("SELF-TEST FAIL: the unmodified control raised: %s" % v)
                return EXIT_ERROR
            controls += 1
            print("CONTROL_OK %s" % label)
        print("planted violations caught: %d of %d; controls passed: %d of %d"
              % (caught, len(PLANTS), controls, len(PLANTS)))
        return EXIT_VIOLATION
    try:
        rep = run_all(False, None)
    except Violation as v:
        print(str(v))
        return EXIT_VIOLATION
    for k in ["C1_symmetry", "C2_dichotomy", "C3C4_moments", "C5_key_inequalities", "C8_identity",
              "C6_final", "C9_crude_final", "C7_crude"]:
        print("%s: %s" % (k, json.dumps(rep[k], default=str)))
    print("outcome: exhausted stated domain for A1-A2, B1-B4 and C1-C3 (the proofs are the Lean kernels': "
          "Erdos563Struct.dying_window_odd_thm, dying_window_even_thm, subcritical_window_odd_thm, "
          "subcritical_window_even_thm, supercritical_window_thm, sum_edgeCount_sq_subsets_thm, "
          "cauchy_degrees_thm, Q_identity_thm, Q_lower_thm, Q_upper_thm, C6_inequality_thm)")
    print("VIOLATION: 0")
    if const_path:
        text = json.dumps(rep["constants"], indent=2, sort_keys=True) + "\n"
        if const_path == "-":
            sys.stdout.write(text)
        else:
            with open(const_path, "w", encoding="utf-8") as f:
                f.write(text)
    return EXIT_OK


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Violation as v:
        print(str(v))
        sys.exit(EXIT_VIOLATION)
