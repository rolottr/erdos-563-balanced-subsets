#!/usr/bin/env python3
"""Check program for Erdős #563 v0.4.0: the shifted-window recursion (the neighbourhood split).

The Lean proofs do not use this program; it is the finite check of the claims they prove (the research
toolkit's Gate-0 verifier of the seat, kept byte for byte).

Exact integer and rational arithmetic only (Python ints and `Fraction`); no floating point decides
anything (floats are printed for readability only).  Every check is a function of the real verification
functions that `run_all` calls; `--self-test` plants direction-aware violations INTO those functions
(never a mock) and expects exit code 10 with a `VIOLATION:` record for each plant, then restores the
control and expects `CONTROL_OK` (exit 0).

A colouring of K_n is a graph G (its edges are red); a window `[a, b]` at size k is the property that
every set of k vertices has between a and b edges; `e(X)` is the number of edges inside `X`; `f(k, a, b)`
is the largest order of a graph with the window `[a, b]` at size k.  The claims (the Lean file is
Erdos563/Shift.lean):

S1  neighbourhood shift: if every k-set has between a and b edges and v is any vertex, then every
    (k-1)-set Y inside the neighbourhood N(v) has between a-(k-1) and b-(k-1) edges (because
    e(Y u {v}) = e(Y) + (k-1)) and every (k-1)-set Y inside the non-neighbourhood of v has between a and
    b edges (because e(Y u {v}) = e(Y)).  The identity e(X u {v}) = e(X) + |N(v) n X| is checked on every
    graph on n <= 5 vertices (1098 graphs), every vertex and every subset; the two window implications
    are checked over all windows on every graph on n <= 4 and on 64 + 48 seeded graphs at n = 5 and n = 6.
S2  Erdős–Szekeres on small orders: every graph on C(k+l-2, k-1) <= 6 vertices has a k-clique or an
    independent l-set, for every (k, l) with that bound at most 6 (all graphs of that order).
S3  leaf bound (asymmetric Erdős–Szekeres): a graph whose k-sets have between a and b edges, with
    1 <= a, b + 1 <= C(k,2) and b < C(l,2) for some 2 <= l <= k, has fewer than C(k+l-2, l-1) vertices.
    Checked for every window of every size k <= 6 against f(k, a, b), which the brute force decides
    exactly for every window at k <= 5 (all graphs on at most 6 vertices; a graph on 6 vertices with the
    window makes the value undecided, and then only bounds above 6 are compared).  The closed form
    l(x) = (isqrt(8x+1)+3)/2 of the least l with C(l,2) > x is checked for x <= 10^4.
S4  the recursion inequality f(k,a,b) <= f(k-1,a-(k-1),b-(k-1)) + f(k-1,a,b) + 1 on every window of
    sizes k <= 5 whose two children are bounded windows decided by the brute force (the one instance,
    k = 5, [5,5], has all three values exact: 5 <= 4 + 4 + 1; its red child is [1,1] at size 4).
S5  admissibility and the ceiling, in exact rationals, for every reduced alpha = p/q in [0, 1/2) with
    q <= 60 and every m <= 120: the real condition (1-alpha) C(m,2) + 1 <= C(m-t,2) implies the two
    integer window conditions of the recursion at depth t; the largest real depth t* and the largest
    integer depth t** satisfy t* <= t** <= t* + 1; 2^(2m-t*-2) < 4^(m-1) when t* >= 1; at depth
    t** + 1 both integer conditions fail together (the alpha-window is symmetric: a + b = C(m,2)); and
    when a <= C(m-t**-1,2) the complete graph and the empty graph satisfy the two extreme leaf windows
    on every number of vertices, so no finite leaf bound exists there (the method stops).
S6  the closed form: q = ceil(sqrt(1-alpha) m) (computed exactly) satisfies C(q+1,2) >= (1-alpha) C(m,2)+1
    and (q-1)^2 < (1-alpha) m^2 (so m + q - 1 < (1 + sqrt(1-alpha)) m); for m >= M(alpha) = ceil(2/alpha)+1
    also q + 1 <= m and 2^(m+q-1) <= 4^(m-1); for m >= M2(alpha) = ceil(4/alpha) + 1 also q + 2 <= m and
    2^(m+q-1) < 4^(m-1) (strictly below the Ramsey bound).  M2 is the threshold of the Lean log form
    `F_ge_log_sqrt` (which needs `q + 1 <= m` for `q <= rho m + 1`, i.e. `m (1 - rho) >= 2`).
S7  the sharper sum bound sum_{r<=t} C(t,r) C(k + l(b - r k - r(r-1)/2) - 2, l(.) - 1) (k = m - t, b the
    upper end of the alpha-window, l as in S3): at most 2^(2m-t*-2) at the depth t* on its grid (the
    reduced fractions with q <= 20, m <= 120), strictly smaller as soon as t* >= 1, and above f on the
    exact instances of S4.

A pass is finite evidence on the stated domains (outcome: exhausted stated domain); the proofs are the
Lean kernels'.  The grids of S5-S7 are computed in integers (alpha = p/q); the table prints, per (alpha, m),
the depth, and the base-2 logarithms of the power bound, of the sum bound and of the Erdős-Szekeres bound
4^(m-1) divided by m (`log2_Ramsey_over_m` = 2(m-1)/m).  `--self-test` plants seven direction-aware violations
(P1-P7) into the real verification functions and must print one `VIOLATION:` record and one `CONTROL_OK`
record per plant.  Usage:
    python3 tools/erdos563_shift_recursion.py [--self-test] [--constants OUT.json|-] [--quick]
Exit codes: 0 pass, 10 violation (also the end of a complete self-test), 2 error.
"""

import json
import random
import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, isqrt, log2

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


def c2(k):
    return k * (k - 1) // 2


# ----------------------------------------------------------------------------------------------
# graphs on at most 6 vertices as bit masks over the edges
# ----------------------------------------------------------------------------------------------

class Order:
    def __init__(self, n):
        self.n = n
        self.pairs = list(combinations(range(n), 2))
        self.emask = [0] * (1 << n)        # the edges inside each vertex mask
        for idx, (i, j) in enumerate(self.pairs):
            bit = (1 << i) | (1 << j)
            for s in range(1 << n):
                if s & bit == bit:
                    self.emask[s] |= 1 << idx
        self.subs = {}                    # vertex masks by cardinality
        for s in range(1 << n):
            self.subs.setdefault(bin(s).count("1"), []).append(s)

    def e(self, g, s):
        return bin(g & self.emask[s]).count("1")

    def nbr(self, g, v):
        r = 0
        for idx, (i, j) in enumerate(self.pairs):
            if g >> idx & 1:
                if i == v:
                    r |= 1 << j
                elif j == v:
                    r |= 1 << i
        return r


ORDERS = {}


def order(n):
    if n not in ORDERS:
        ORDERS[n] = Order(n)
    return ORDERS[n]


# ----------------------------------------------------------------------------------------------
# S1: the neighbourhood shift
# ----------------------------------------------------------------------------------------------

def window_implications(n, g, v, X, shift=None):
    """Every window [a, b] at size k = |X| + 1 with a <= e(X u {v}) <= b: the two implications of S1
    (the red-neighbourhood window is shifted by k - 1 unless a `shift` is planted)."""
    o = order(n)
    nv = o.nbr(g, v)
    k = bin(X).count("1") + 1
    if shift is None:
        shift = k - 1
    c = c2(k)
    e0 = o.e(g, X)
    e1 = o.e(g, X | (1 << v))
    in_nbr = (nv & X) == X
    in_non = (nv & X) == 0
    for a in range(0, e1 + 1):
        for b in range(e1, c + 1):
            if in_nbr and shift <= a and not (a - shift <= e0 <= b - shift):
                return False
            if in_non and not (a <= e0 <= b):
                return False
    return True


def check_shift(n_exh, samples, seed, plant=None):
    """samples: list of (n, count) seeded random graphs beyond the exhaustive range."""
    rng = random.Random(seed)
    counts = {"graphs": 0, "identity_cases": 0, "window_cases": 0}
    todo = [(n, list(range(1 << c2(n))), n <= 4) for n in range(2, n_exh + 1)]
    for (n, cnt) in samples:
        gs = set()
        while len(gs) < cnt:
            gs.add(rng.getrandbits(c2(n)))
        todo.append((n, sorted(gs), True))
    for (n, graphs, windows_all) in todo:
        o = order(n)
        for g in graphs:
            counts["graphs"] += 1
            full = (1 << n) - 1
            for v in range(n):
                nv = o.nbr(g, v)
                rest = full & ~(1 << v)
                x = rest
                while True:
                    e0 = o.e(g, x)
                    e1 = o.e(g, x | (1 << v))
                    d = bin(nv & x).count("1")
                    counts["identity_cases"] += 1
                    if e1 != e0 + d:
                        fail(f"S1 identity fails: n={n} g={g} v={v} X={x}: {e1} != {e0} + {d}")
                    if windows_all:
                        counts["window_cases"] += 1
                        # P1: the window of the red neighbourhood shifted by k instead of k - 1
                        if not window_implications(n, g, v, x, shift=(bin(x).count("1") + 1) if plant == "P1" else None):
                            fail(f"S1 window implication fails (plant={plant}): n={n} g={g} v={v} X={x}")
                    if x == 0:
                        break
                    x = (x - 1) & rest
    return counts


# ----------------------------------------------------------------------------------------------
# S2: Erdős–Szekeres on small orders
# ----------------------------------------------------------------------------------------------

def has_clique_or_indep(n, g, k, l):
    o = order(n)
    for s in o.subs.get(k, []):
        if o.e(g, s) == c2(k):
            return True
    for s in o.subs.get(l, []):
        if o.e(g, s) == 0:
            return True
    return False


def check_es(n_max=6):
    cases = 0
    for k in range(1, n_max + 2):
        for l in range(1, n_max + 2):
            N = comb(k + l - 2, k - 1)
            if N == 0 or N > n_max:
                continue
            for g in range(1 << c2(N)):
                cases += 1
                if not has_clique_or_indep(N, g, k, l):
                    fail(f"S2 Erdős–Szekeres fails: k={k} l={l} N={N} g={g}")
    return {"graphs": cases}


# ----------------------------------------------------------------------------------------------
# S3: the leaf bound against brute-force maxima
# ----------------------------------------------------------------------------------------------

ACH = {}


def achievable(n, k):
    """The set of (min e, max e) over the k-subsets, over all graphs on n vertices."""
    key = (n, k)
    if key not in ACH:
        o = order(n)
        s = set()
        for g in range(1 << c2(n)):
            lo = c2(k) + 1
            hi = -1
            for t in o.subs[k]:
                e = o.e(g, t)
                if e < lo:
                    lo = e
                if e > hi:
                    hi = e
            s.add((lo, hi))
        ACH[key] = s
    return ACH[key]


def exact_f(k, a, b):
    """The largest N with a graph on N vertices whose k-sets all have between a and b edges, when the
    brute force over all graphs on at most 6 vertices decides it; None if some graph on 6 vertices has
    the window (the value is then at least 6 and undecided)."""
    f = k - 1                      # below k vertices the window is vacuous
    for N in range(k, 7):
        for (lo, hi) in achievable(N, k):
            if lo >= a and hi <= b:
                if N == 6:
                    return None
                f = N
                break
    return f


def ell(x):
    """The least l with C(l,2) > x, by the closed form (isqrt(8x+1)+3)/2."""
    return (isqrt(8 * x + 1) + 3) // 2


def check_ell(b_max, plant=None):
    for x in range(0, b_max + 1):
        l = ell(x)
        if plant == "P6":
            l = (isqrt(8 * x + 1) + 2) // 2      # P6: a wrong constant in the closed form
        if not (c2(l) > x and c2(l - 1) <= x):
            fail(f"S3 the closed form of l fails at x={x} (l={l})")
    return {"b_max": b_max}


def leaf_bound(k, l, plant=None):
    if plant == "P2":
        l = l - 1                          # P2: a clique size smaller by one in the leaf bound
    if l < 2:
        fail(f"S3 the leaf bound needs l >= 2 (got l={l})")
    return comb(k + l - 2, l - 1)


def check_leaf(k_max=6, plant=None):
    cases, decided = 0, []
    for k in range(2, k_max + 1):
        c = c2(k)
        for a in range(1, c + 1):
            for b in range(a, c):
                f = exact_f(k, a, b)
                for l in range(2, k + 1):
                    if not b < c2(l):
                        continue
                    bd = leaf_bound(k, l, plant)
                    cases += 1
                    if f is None:
                        if bd <= 6:
                            fail(f"S3 leaf bound fails: a graph on 6 vertices has the window k={k} "
                                 f"a={a} b={b} but the bound is {bd} (l={l})")
                        continue
                    if not f < bd:
                        fail(f"S3 leaf bound fails: k={k} a={a} b={b} l={l} bound={bd} f={f}")
                    decided.append((k, a, b, l, bd, f))
    return {"cases": cases, "decided": len(decided),
            "closest": max(decided, key=lambda r: r[5] / r[4]) if decided else None}


# ----------------------------------------------------------------------------------------------
# S4: the recursion inequality on exact values
# ----------------------------------------------------------------------------------------------

def check_recursion(k_max=5):
    tested, exact = 0, []
    for k in range(2, k_max + 1):
        c = c2(k)
        for a in range(k, c + 1):                 # a >= k - 1 + 1: the red child's window is bounded below
            for b in range(a, c):
                if b + 1 > c2(k - 1):
                    continue                      # the blue child's window is unbounded: no information
                f = exact_f(k, a, b)
                fr = exact_f(k - 1, a - (k - 1), b - (k - 1))
                fbn = exact_f(k - 1, a, b)
                if fr is None or fbn is None:
                    continue
                tested += 1
                if f is None and fr + fbn + 1 <= 6:
                    fail(f"S4 recursion inequality fails: a graph on 6 vertices has the window k={k} "
                         f"a={a} b={b} but the children give at most {fr} + {fbn} + 1")
                if f is not None and f > fr + fbn + 1:
                    fail(f"S4 recursion inequality fails: k={k} a={a} b={b}: {f} > {fr} + {fbn} + 1")
                if f is not None:
                    exact.append((k, a, b, f, fr, fbn))
    return {"tested": tested, "instances": exact}


# ----------------------------------------------------------------------------------------------
# S5-S7: exact rational arithmetic on the alpha-window
# ----------------------------------------------------------------------------------------------

def reduced_fractions(q_max):
    out = [Fr(0)]
    seen = {Fr(0)}
    for q in range(1, q_max + 1):
        for p in range(0, q):
            f = Fr(p, q)
            if f < Fr(1, 2) and f not in seen:
                seen.add(f)
                out.append(f)
    return sorted(out)


def alpha_window(m, alpha):
    """[f+1, C-f-1] with f = floor(alpha C(m,2)): the integers of the alpha-window of size m lie in it
    (alpha = p/q in integers: f = floor(p C / q))."""
    C = c2(m)
    f = (alpha.numerator * C) // alpha.denominator
    return f + 1, C - f - 1


def least_k(num, den):
    """The least k >= 1 with C(k,2) >= num/den, for integers 0 <= num and 1 <= den (in integers)."""
    two_num = 2 * num
    k = isqrt(-((-two_num) // den))
    if k < 1:
        k = 1
    while den * k * (k - 1) < two_num:            # C(k,2) < num/den
        k += 1
    while k > 1 and den * (k - 1) * (k - 2) >= two_num:   # C(k-1,2) >= num/den
        k -= 1
    return k


def depths(m, alpha):
    """(t*, t**): the largest depths of the real condition and of the integer window conditions (the
    conditions are monotone in t, so the largest depth is m - k with k the least size at which they
    hold); with alpha = p/q, (1 - alpha) C(m,2) + 1 = ((q - p) C(m,2) + q)/q."""
    C = c2(m)
    a, b = alpha_window(m, alpha)
    f = a - 1
    p, q = alpha.numerator, alpha.denominator
    k_real = least_k((q - p) * C + q, q)
    k_int = least_k(C - f, 1)
    t_real = m - k_real if 2 <= k_real <= m else None      # t = m - k is a depth iff t + 2 <= m
    t_int = m - k_int if 2 <= k_int <= m else None
    return t_real, t_int


def max_shift(m, t):
    return c2(m) - c2(m - t)


def bound_t1(m, t):
    return 2 ** (2 * m - t - 2)


def unbounded_leaf(m, t, alpha):
    """At depth t the all-blue leaf carries the window [a, b] at size k = m - t and the all-red leaf the
    window [a - S, b - S] with S = C(m,2) - C(k,2).  The complete graph satisfies the first and the empty
    graph the second on every number of vertices exactly when a <= C(k,2) <= b."""
    a, b = alpha_window(m, alpha)
    k = m - t
    return a <= c2(k) <= b


def check_admissible(q_max, m_max, plant=None):
    """Monotone in t: a condition holding at depth t holds at every smaller depth.  So the integer
    conditions are compared with the real one at the largest real depth t* (and at depth 0), and on a
    strided sample at every depth t <= t*."""
    pairs, cases, ceilings, stops = 0, 0, 0, 0
    stride = 0
    for alpha in reduced_fractions(q_max):
        for m in range(2, m_max + 1):
            a, b = alpha_window(m, alpha)
            f = a - 1
            C = c2(m)
            p, q = alpha.numerator, alpha.denominator
            t_star, t_int = depths(m, alpha)
            stride += 1
            sample = stride % 13 == 0
            if t_star is not None:
                pairs += 1
                depths_to_check = [0, t_star] if not sample else list(range(0, t_star + 1))
                q = alpha.denominator
                for t in depths_to_check:
                    if not (t + 2 <= m and (q - p) * C + q <= q * c2(m - t)):
                        fail(f"S5 the largest real depth is wrong: alpha={alpha} m={m} t={t} t*={t_star}")
                    cases += 1
                    # the two integer window conditions of the Lean theorem
                    if not (max_shift(m, t) + 1 <= a and b + 1 <= c2(m - t)):
                        fail(f"S5 the integer window conditions fail although the real one holds: "
                             f"alpha={alpha} m={m} t={t}")
                    if t >= 1 and not bound_t1(m, t) < 4 ** (m - 1):
                        fail(f"S5 the bound is not below Ramsey: alpha={alpha} m={m} t={t}")
                if t_int is None or not (t_star <= t_int <= t_star + 1):
                    fail(f"S5 t* <= t** <= t* + 1 fails: alpha={alpha} m={m} t*={t_star} t**={t_int}")
            if t_int is not None and t_int + 1 + 2 <= m:
                ceilings += 1
                t = t_int + 1
                S = max_shift(m, t)
                if not (S >= a and c2(m - t) <= b):
                    fail(f"S5 the two integer conditions do not fail together at depth t**+1: "
                         f"alpha={alpha} m={m} t={t}")
                if plant == "P3" and alpha == Fr(2, 5) and m == 40:
                    # P3: the depth t** + 1 asserted to satisfy the integer conditions
                    if S >= a:
                        fail("P3 planted: the depth beyond the ceiling was accepted")
                if unbounded_leaf(m, t, alpha):
                    stops += 1
    return {"pairs": pairs, "depths_checked": cases, "ceilings": ceilings,
            "unbounded_leaf_at_ceiling": stops}


def ceil_sqrt_times(rho2, m):
    """ceil(sqrt(rho2) * m) for the nonnegative rational rho2, exactly."""
    num, den = rho2.numerator, rho2.denominator
    q = isqrt((num * m * m) // den)
    while q * q * den < num * m * m:
        q += 1
    while q > 0 and (q - 1) * (q - 1) * den >= num * m * m:
        q -= 1
    return q


def closed_form_ok(m, alpha, plant=None):
    rho2 = 1 - alpha
    q = ceil_sqrt_times(rho2, m)
    k = q + 1 if plant != "P4" else q         # P4: the closed form without the "+ 1"
    return c2(k) * rho2.denominator >= rho2.numerator * c2(m) + rho2.denominator


def min_size(alpha, plant=None):
    """(M, M2): for m >= M = ceil(2/alpha) + 1 the closed form has q + 1 <= m (depth t >= 0); for
    m >= M2 = ceil(4/alpha) + 1 it has q + 2 <= m (depth t >= 1, strictly below Ramsey)."""
    x = 2 / alpha
    M = -((-x.numerator) // x.denominator) + 1
    if plant == "P7":
        M = max(M // 2, 2)                     # P7: a threshold M(alpha) that is too small
    return M


def check_closed_form(q_max, m_max, plant=None):
    cases, strict = 0, 0
    for alpha in reduced_fractions(q_max):
        if alpha == 0:
            continue
        M = min_size(alpha, plant)
        M2 = -((-((4 / alpha).numerator)) // (4 / alpha).denominator) + 1
        for m in range(2, m_max + 1):
            rho2 = 1 - alpha
            q = ceil_sqrt_times(rho2, m)
            if not closed_form_ok(m, alpha, plant):
                fail(f"S6 the closed form fails: alpha={alpha} m={m} q={q}")
            if not (q - 1) * (q - 1) * rho2.denominator < rho2.numerator * m * m:
                fail(f"S6 q - 1 < sqrt(1-alpha) m fails: alpha={alpha} m={m}")
            if m >= M:
                if q + 1 > m:
                    fail(f"S6 q + 1 <= m fails: alpha={alpha} m={m} M={M} q={q}")
                if not 2 ** (m + q - 1) <= 4 ** (m - 1):
                    fail(f"S6 the closed-form bound exceeds Ramsey: alpha={alpha} m={m}")
            if m >= M2:
                if q + 2 > m:
                    fail(f"S6 q + 2 <= m fails: alpha={alpha} m={m} M2={M2} q={q}")
                if not 2 ** (m + q - 1) < 4 ** (m - 1):
                    fail(f"S6 the closed-form bound is not strictly below Ramsey: alpha={alpha} m={m}")
                strict += 1
            cases += 1
    return {"cases": cases, "strictly_below_ramsey": strict}


def min_shift(k, r):
    return r * k + r * (r - 1) // 2


def bound_t2(k, t, b):
    """sum_{r<=t} C(t,r) C(k + l(b - r k - r(r-1)/2) - 2, l(.) - 1)."""
    total = 0
    for r in range(0, t + 1):
        mr = min_shift(k, r)
        bp = b - mr if b >= mr else 0
        l = ell(bp)
        if l > k:
            fail(f"S7 l exceeds the leaf size: k={k} t={t} b={b} r={r} l={l}")
        total += comb(t, r) * comb(k + l - 2, l - 1)
    return total


def check_sharp(q_max, m_max, plant=None):
    cases, strict = 0, 0
    worst = None
    for alpha in reduced_fractions(q_max):
        for m in range(2, m_max + 1):
            t_star, _ = depths(m, alpha)
            if t_star is None or t_star < 1:
                continue
            t = t_star
            k = m - t
            a, b = alpha_window(m, alpha)
            if not (max_shift(m, t) + 1 <= a and b + 1 <= c2(k)):
                fail(f"S7 the window conditions fail: alpha={alpha} m={m} t={t}")
            b1 = bound_t1(m, t)
            b2 = bound_t2(k, t, b)
            cases += 1
            if plant == "P5":
                # P5: the direction of the comparison planted the other way round
                if not b1 <= b2:
                    fail(f"S7 planted direction (power bound <= sum bound) fails: alpha={alpha} m={m} t={t}")
            elif not b2 <= b1:
                fail(f"S7 the sum bound exceeds the power bound: alpha={alpha} m={m} t={t}: {b2} > {b1}")
            if b2 < b1:
                strict += 1
                r = log2(b2) / log2(b1)
                if worst is None or r < worst[0]:
                    worst = (r, str(alpha), m, t)
    # the exact instances of S4: the sum bound and the power bound are above f
    inst = check_recursion(5)["instances"]
    for (k, a, b, f, _, _) in inst:
        if max_shift(k, 0) + 1 <= a and b + 1 <= c2(k):
            if not f < bound_t1(k, 0):
                fail(f"S7 the power bound is not above f({k},{a},{b}) = {f}")
            if not f < bound_t2(k, 0, b):
                fail(f"S7 the sum bound is not above f({k},{a},{b}) = {f}")
    check(len(inst) >= 1, "S7 too few exact instances of the recursion inequality")
    return {"cases": cases, "strictly_smaller": strict, "exact_instances": len(inst),
            "smallest_log_ratio": [round(worst[0], 6)] + list(worst[1:]) if worst else None}


def table(alphas, ms):
    rows = []
    for alpha in alphas:
        for m in ms:
            t_star, t_int = depths(m, alpha)
            if t_star is None or t_star < 1:
                continue
            k = m - t_star
            a, b = alpha_window(m, alpha)
            b1 = bound_t1(m, t_star)
            b2 = bound_t2(k, t_star, b)
            rows.append({"alpha": str(alpha), "m": m, "t*": t_star, "t**": t_int, "k": k,
                         "log2_T1_over_m": round(log2(b1) / m, 4),
                         "log2_T2_over_m": round(log2(b2) / m, 4),
                         "log2_Ramsey_over_m": round(2 * (m - 1) / m, 4),      # 4^(m - 1) = 2^(2(m - 1))
                         "implied_c_T1": round(m / log2(b1), 4),
                         "implied_c_T2": round(m / log2(b2), 4)})
    return rows


# ----------------------------------------------------------------------------------------------
# driver
# ----------------------------------------------------------------------------------------------

def run_all(quick, plant=None):
    report = {}
    qmax, mmax = (24, 60) if quick else (60, 120)
    qsharp = 10 if quick else 20
    report["S1_shift"] = check_shift(4 if quick else 5, [(5, 64), (6, 48)], 563, plant=plant)
    report["S2_es"] = check_es(6)
    report["S3_ell"] = check_ell(3000 if quick else 10000, plant=plant)
    report["S3_leaf"] = check_leaf(6, plant=plant)
    report["S4_recursion"] = check_recursion(5)
    report["S5_admissible"] = check_admissible(qmax, mmax, plant=plant)
    report["S6_closed_form"] = check_closed_form(qmax, mmax, plant=plant)
    report["S7_sharp"] = check_sharp(qsharp, mmax, plant=plant)
    report["constants"] = {
        "script": "erdos563_shift_recursion.py",
        "power_bound": "2^(2m - t - 2)",
        "closed_form_bound": "2^(m + ceil(sqrt(1-alpha) m) - 1)",
        "log_constant": "1/(1 + sqrt(1-alpha)) (base 2)",
        "log_constant_at_half": round(1 / (1 + 0.5 ** 0.5), 6),
        "ramsey_log_constant": "1/2 (base 2)",
        "gain_at_half": round(2 / (1 + 0.5 ** 0.5), 6),
        "leaf_bound": "C(k + l - 2, l - 1), l the least integer with C(l,2) > b",
        "ell_closed_form": "(isqrt(8b+1)+3)/2",
        "min_shift": "r*k + r(r-1)/2 (k = m - t)",
        "max_depth": "largest t with t + 2 <= m and (1-alpha) C(m,2) + 1 <= C(m-t,2)",
        "M_alpha": "ceil(2/alpha) + 1 (q + 1 <= m)",
        "M2_alpha": "ceil(4/alpha) + 1 (q + 2 <= m: strictly below Ramsey)",
        "smallest_log_ratio_T2_over_T1": (report["S7_sharp"]["smallest_log_ratio"] or [None])[0],
    }
    return report


PLANTS = [
    ("P1", "the window of the red neighbourhood shifted by k instead of k - 1"),
    ("P2", "the clique size of the leaf bound smaller by one"),
    ("P3", "the depth t** + 1 asserted to satisfy the integer window conditions"),
    ("P4", "the closed form q + 1 replaced by q"),
    ("P5", "the comparison of the sum bound with the power bound planted the other way round"),
    ("P6", "a wrong constant in the closed form of l"),
    ("P7", "the threshold M(alpha) too small for q + 1 <= m"),
]


def main(argv):
    self_test = "--self-test" in argv
    quick = "--quick" in argv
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
        rep = run_all(quick, None)
    except Violation as v:
        print(str(v))
        return EXIT_VIOLATION
    for k in ["S1_shift", "S2_es", "S3_ell", "S3_leaf", "S4_recursion", "S5_admissible", "S6_closed_form",
              "S7_sharp"]:
        print("%s: %s" % (k, json.dumps(rep[k], default=str)))
    # the numerical table of the two bounds (illustration; exact integers, floats only for the logarithms)
    for row in table([Fr(1, 10), Fr(1, 4), Fr(2, 5), Fr(7, 15), Fr(49, 100), Fr(499, 1000)], [20, 40, 80, 120]):
        print("T %s" % json.dumps(row, sort_keys=True))
    print("outcome: exhausted stated domain for S1-S7 (the proofs are the Lean kernels': "
          "Erdos563Struct.window_shift_thm, card_lt_choose_of_window_thm, card_lt_sum_of_window_thm, "
          "card_lt_two_pow_of_window_thm, leafSize_choose_two_gt_thm, leafSize_pred_choose_two_le_thm, "
          "F_gt_of_shift_thm, F_gt_of_sqrt_thm, F_ge_log_sqrt_thm, F_gt_log_of_alpha_thm)")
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
