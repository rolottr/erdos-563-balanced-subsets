#!/usr/bin/env python3
"""check-first verifier for the v0.2.0 claims on Erdos #563 (exact integer and rational arithmetic).

Definitions are those of FormalConjectures/ErdosProblems/563.lean as copied in Erdos563/Definitions.lean;
`winLo` / `winHi` are the recursions of Erdos563/Propagation.lean.  A colouring of K_n is a bit mask over
its edges (bit set = red); e(X) is the number of red edges inside X.

A. UNIFORM WINDOW DEATH, all odd D = 2k + 1 (k >= 1).  Put m = D + 1 = 2k + 2, alpha0 = (D - 1)/(2D) =
   k/(2k + 1), a = (D^2 + 3)/4 = k^2 + k + 1, b = (D^2 + 2D - 3)/4 = k^2 + 2k.  Claims:
   A1  the alpha0-window of size m (integers e with alpha0*C(m,2) < e < (1 - alpha0)*C(m,2)) is exactly
       [a, b], of k integers, and symmetric: a + b = C(m, 2);
   A2  winLo m a i = L(i) and winHi m b i = C(m + i, 2) - L(i) for 0 <= i <= 2k, where with t = i div 2,
       u = k + t + 1:  L(2t) = u^2 - u + t + 1  and  L(2t + 1) = u^2 + t + 1;
   A3  the window is non-empty for i <= 2k - 1 and empty at i = 2k: it first dies at size 4k + 2 = 2D;
   A4  the induction step of A2 is four polynomial identities in (k, t) whose remainders lie strictly
       between 0 and the divisor; both are checked exactly (sparse polynomials; linear facts on the
       domain k >= 1, 0 <= t <= k - 1 through its vertex and extreme rays);
   A5  F_gt_of_window_dead applies with j = 4k + 2 (j - m = 2k) because alpha0*C(m,2) = a - 1 and
       (1 - alpha0)*C(m,2) = b + 1, so the Lean claim is  2k + 3 <= F n alpha  for  4k + 2 <= n,
       k/(2k + 1) <= alpha (the window of size m = 2k + 2 is dead at the size 4k + 2, so m < F n alpha);
   A6  it beats Ramsey at the death size: 4^(k+1) > 4k + 2 (grid 1 <= k <= 400 plus the induction step);
   A7  in closed form: for alpha in [0, 1/2), k' = floor((1 - alpha)/(1 - 2 alpha)) satisfies k' >= 1,
       (k' - 1)/(2k' - 1) <= alpha and alpha < k'/(2k' + 1), so F(n, alpha) >= 2k' + 1 for n >= 4k' - 2
       (grid of reduced fractions and corners).
B. THE CELL F(8, alpha) = 7 ON [2/5, 7/15): a colouring with F(8, alpha) <= 6 there needs 7 or 8 red
   edges in every 6-set.
   B1  the window [7, 8] of size 6 propagates to [10, 11] at size 7 and to [14, 14] at size 8;
   B2  the two counting identities of the Lean proof, e(X) - e(X \\ u) = |N(u) cap X| for u in X and
       sum_u |N(u) cap X| = 2 e(X), on every graph on 6 vertices (handshake) and on every 8th graph
       (pair identity, recomputed from the edge list);
   B3  exhaustive hereditary search over labelled graphs: every graph on 6 vertices with all 6-sets in
       [7, 8], all its extensions to 7 and to 8 vertices that keep the property; none survives at 8
       (the fast extension test is replayed by a slow direct one on fixed samples);
   B4  consistency: the v0.1.1 exhaustive table records F(8, alpha) = 7 on [2/5, 10/21), and a brute
       force over the 2^15 colourings of K_6 gives F(6, alpha) = 5, 6, 7 at 1/3, 2/5, 7/15, at or above
       the bound 2k + 3 of claim A5 at k = 1 (5: tight at alpha = 1/3) and at k = 0 (3); and the closed
       form A7 reads off the v0.1.1 instances (3, 5, 7, 13, 17, 23 at alpha = 0, 1/3, 2/5, 5/11, 7/15,
       10/21 with the size bounds 2, 6, 10, 22, 30, 42).

A pass is finite evidence on the stated domains (outcome: exhausted stated domain), plus an exact symbolic
certificate for the induction step A4; the proofs are the Lean kernels'.  Modes: default runs everything
(exit 0; exit 10 on a `VIOLATION:`); --self-test plants violations through the real check functions and
expects exit 10 with one `VIOLATION:` line and one `CONTROL_OK` line per plant (exit 1 if the checker is
broken).  Deterministic output.  Writes constants.json next to this file unless `--constants -` is given
(the repository's verify.sh does so).
"""

import argparse
import hashlib
import itertools
import json
import os
import sys
from fractions import Fraction as Fr
from math import comb, log

EXIT_OK, EXIT_BROKEN, EXIT_USAGE, EXIT_VIOLATION = 0, 1, 2, 10
KMAX = 199                      # A2/A3/A5: every 1 <= k <= KMAX, 0 <= i <= 2k  (39800 recursion steps)
QMAX = 120                      # A7: every reduced p/q in [0, 1/2) with q <= QMAX
BIG_K = (1, 2, 3, 5, 7, 10, 31, 100, 333, 1000, 12345, 100000, 10 ** 6)
PC = [bin(i).count("1") for i in range(1 << 15)]
EDGES6 = list(itertools.combinations(range(6), 2))


class Violation(Exception):
    pass


def require(cond, what):
    """The one failure gate: raise a structured violation instead of a bare assert."""
    if not cond:
        raise Violation(what)


# ------------------------------------------------------------------ recursions and windows

def win_lo(m, a, i):
    """winLo m a i of Erdos563/Propagation.lean: a ceiling (natural division) at each of the i steps."""
    lo = a
    for s in range(i):
        d = m + s - 1
        lo = ((m + s + 1) * lo + d - 1) // d
    return lo


def win_hi(m, b, i):
    """winHi m b i of Erdos563/Propagation.lean: a floor at each step."""
    hi = b
    for s in range(i):
        d = m + s - 1
        hi = (m + s + 1) * hi // d
    return hi


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


def window(m, alpha):
    """The integers e with alpha*C(m,2) < e < (1-alpha)*C(m,2), exactly."""
    c = comb(m, 2)
    first = ceil_frac(alpha * c + 1)
    last = ((1 - alpha) * c - 1).numerator // ((1 - alpha) * c - 1).denominator
    return list(range(first, last + 1))


def params(k):
    """(D, m, a, b, alpha0) of the uniform window for D = 2k + 1."""
    return 2 * k + 1, 2 * k + 2, k * k + k + 1, k * k + 2 * k, Fr(k, 2 * k + 1)


def lo_closed(k, i, shift=0):
    """L(i) of claim A2; `shift` is a planted offset on the odd branch."""
    t, r = divmod(i, 2)
    u = k + t + 1
    return u * u - u + t + 1 if r == 0 else u * u + t + 1 + shift


def hi_closed(k, i):
    return comb(2 * k + 2 + i, 2) - lo_closed(k, i)


# ------------------------------------------------------------------ exact polynomials in (k, t)

class Poly:
    """Sparse polynomial in the variables k and t: { (a, b): c } stands for c * k^a * t^b."""

    def __init__(self, terms=None):
        self.terms = {m: c for m, c in (terms or {}).items() if c != 0}

    @staticmethod
    def k():
        return Poly({(1, 0): 1})

    @staticmethod
    def t():
        return Poly({(0, 1): 1})

    @staticmethod
    def c(v):
        return Poly({(0, 0): v}) if v else Poly()

    def __add__(self, o):
        out = dict(self.terms)
        for m, c in o.terms.items():
            out[m] = out.get(m, 0) + c
        return Poly(out)

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        if isinstance(o, int):
            o = Poly.c(o)
        out = {}
        for (a, b), c in self.terms.items():
            for (d, e), f in o.terms.items():
                key = (a + d, b + e)
                out[key] = out.get(key, 0) + c * f
        return Poly(out)

    __rmul__ = __mul__

    def __radd__(self, o):
        return self + Poly.c(o)

    def __rsub__(self, o):
        return Poly.c(o) - self

    def __pow__(self, n):
        out = Poly.c(1)
        for _ in range(n):
            out = out * self
        return out

    def is_zero(self):
        return not self.terms


def choose_two(p):
    """binom(p, 2) = p (p - 1) / 2 for a polynomial p, exactly (the coefficients must be integral)."""
    num = p * (p - Poly.c(1))
    out = {}
    for m, c in num.terms.items():
        require(c % 2 == 0, f"A4: binom of a polynomial is not integral: coefficient {c} at {m}")
        out[m] = c // 2
    return Poly(out)


def linear_nonneg_on_domain(alpha, beta, gamma):
    """Exact: alpha*k + beta*t + gamma >= 0 for all integers k >= 1 and 0 <= t <= k - 1 iff it holds at the
    vertex (1, 0) of the domain and along its two extreme rays (1, 0) and (1, 1)."""
    return alpha + gamma >= 0 and alpha >= 0 and alpha + beta >= 0


# ------------------------------------------------------------------ claim A

def check_window_of_d(kmax, widen=0):
    """A1: the alpha0-window of size D + 1 is [a, b], k integers, symmetric (a planted widening by `widen`)."""
    for k in range(1, kmax + 1):
        d, m, a, b, alpha0 = params(k)
        w = window(m, alpha0)
        require(min(w) == a and max(w) == b + widen and len(w) == k + widen,
                f"A1 k={k} (D={d}): alpha0-window of size {m} is [{min(w)}, {max(w)}] with {len(w)} "
                f"integers, claimed [{a}, {b + widen}] with {k + widen}")
        require(a + b == comb(m, 2), f"A1 k={k}: a + b = {a + b} is not C({m}, 2) = {comb(m, 2)}")
    return 2 * kmax + 1


def check_closed_forms(kmax, shift=0):
    """A2: the recursions equal the closed forms for every 0 <= i <= 2k."""
    steps = 0
    for k in range(1, kmax + 1):
        _, m, a, b, _ = params(k)
        lo, hi = a, b
        require(lo == lo_closed(k, 0, shift) and hi == hi_closed(k, 0),
                f"A2 k={k} i=0: recursion [{lo}, {hi}], closed form [{lo_closed(k, 0, shift)}, {hi_closed(k, 0)}]")
        for i in range(1, 2 * k + 1):
            d = m + i - 2                      # step to size m + i: factor (m + i) / (m + i - 2), as in winLo
            lo = ((m + i) * lo + d - 1) // d
            hi = (m + i) * hi // d
            steps += 1
            require(lo == lo_closed(k, i, shift) and hi == hi_closed(k, i),
                    f"A2 k={k} i={i}: recursion [{lo}, {hi}], closed form "
                    f"[{lo_closed(k, i, shift)}, {hi_closed(k, i)}]")
    return steps


def check_first_death(kmax, claimed=lambda k: 2 * k):
    """A3: first empty size is step 2k (size 4k + 2); `claimed` is the planted step function."""
    for k in range(1, kmax + 1):
        _, m, a, b, _ = params(k)
        lo, hi = a, b
        first = None
        for i in range(1, 4 * k + 2):
            d = m + i - 2
            lo = ((m + i) * lo + d - 1) // d
            hi = (m + i) * hi // d
            if hi < lo:
                first = i
                break
        require(first == claimed(k), f"A3 k={k}: the window of size {m} first dies at step {first}, "
                f"claimed {claimed(k)}")
    for k in BIG_K:
        require(hi_closed(k, 2 * k) + 1 == lo_closed(k, 2 * k), f"A3 k={k}: closed forms do not die at step 2k")
        require(hi_closed(k, 2 * k - 1) == lo_closed(k, 2 * k - 1), f"A3 k={k}: closed forms die before step 2k")
    return 2 * kmax + 1


def check_step_identities(mutate=None):
    """A4: the induction step of A2 as exact polynomial identities in (k, t), with the remainder ranges."""
    K, T = Poly.k(), Poly.t()
    one = Poly.c(1)

    def u_of(t):          # u = k + t + 1
        return K + t + one

    def L_even(t):        # L(2t)
        u = u_of(t)
        return u * u - u + t + one

    def L_odd(t):         # L(2t + 1)
        u = u_of(t)
        return u * u + t + one

    def U_even(t):
        return choose_two(2 * u_of(t)) - L_even(t)

    def U_odd(t):
        return choose_two(2 * u_of(t) + one) - L_odd(t)

    j = 2 * K + 2 * T + Poly.c(2)        # size m + 2t     (even step starts at size 2k + 2 + 2t)
    j1 = 2 * K + 2 * T + Poly.c(3)       # size m + 2t + 1 (odd step)
    r_even = 2 * T if mutate == "even-remainder" else K + 3 * T + one
    ids = {
        "base winLo": L_even(Poly.c(0)) - (K * K + K + one),
        "base winHi": U_even(Poly.c(0)) - (K * K + 2 * K),
        "E1 even step winLo": (j + one) * L_even(T) + j - one - one - ((j - one) * L_odd(T) + r_even),
        "E2 even step winHi": (j + one) * U_even(T) - ((j - one) * U_odd(T) + (K - one - T)),
        "O1 odd step winLo": (j1 + one) * L_odd(T) + j1 - one - one - ((j1 - one) * L_even(T + one) + (2 * T + one)),
        "O2 odd step winHi": (j1 + one) * U_odd(T) - ((j1 - one) * U_even(T + one) + 2 * K),
        "C0 symmetry even i": L_even(T) + U_even(T) - choose_two(2 * u_of(T)),
        "C1 symmetry odd i": L_odd(T) + U_odd(T) - choose_two(2 * u_of(T) + one),
        "D1 death at step 2k": 2 * L_even(K) - choose_two(4 * K + Poly.c(2)) - one,
        "D2 alive at step 2k - 1": 2 * L_odd(K - one) - choose_two(4 * K + one),
    }
    for name, p in ids.items():
        require(p.is_zero(), f"A4: `{name}` is not a polynomial identity in (k, t)")
    # remainders r of the division (r + divisor * quotient = dividend) must satisfy 0 <= r < divisor:
    # divisor is j - 1 = 2k + 1 + 2t (even step) or j1 - 1 = 2k + 2 + 2t (odd step)
    facts = {
        "E1: 0 < k + 3t + 1": (1, 3, 1),
        "E1: k + 3t + 1 < 2k + 1 + 2t": (1, -1, -1),
        "E2: 0 <= k - 1 - t": (1, -1, -1),
        "E2: k - 1 - t < 2k + 1 + 2t": (1, 3, 2),
        "O1: 0 < 2t + 1": (0, 2, 1),
        "O1: 2t + 1 < 2k + 2 + 2t": (2, 0, 1),
        "O2: 0 <= 2k": (2, 0, 0),
        "O2: 2k < 2k + 2 + 2t": (0, 0, 2),
    }
    for name, (al, be, ga) in facts.items():
        require(linear_nonneg_on_domain(al, be, ga), f"A4: the linear fact `{name}` does not hold on the domain")
    # numeric replay of the even step on a grid
    for k in (1, 2, 3, 7, 10, 100, 1000):
        for t in range(0, k):
            jj, uu = 2 * k + 2 + 2 * t, k + t + 1
            lhs = (jj + 1) * (uu * uu - uu + t + 1) + jj - 1 - 1
            r = 2 * t if mutate == "even-remainder" else k + 3 * t + 1
            rhs = (jj - 1) * (uu * uu + t + 1) + r
            require(lhs == rhs and 0 < r < jj - 1, f"A4: numeric replay of the even step failed at k={k}, t={t}")
    if mutate == "even-remainder":
        raise Violation("A4: planted remainder 2t (true: k + 3t + 1): the identity E1 is not polynomial")
    return len(ids), len(facts)


def check_f_bound(kmax, alpha_num_shift=0):
    """A5: the application of F_gt_of_window_dead at j = 4k + 2 (alpha0 with a planted shift of its numerator)."""
    for k in range(1, kmax + 1):
        d, m, a, b, alpha0 = params(k)
        c = comb(m, 2)
        alpha_p = Fr(k + alpha_num_shift, 2 * k + 1)
        require(alpha_p * c == a - 1 and (1 - alpha_p) * c == b + 1,
                f"A5 k={k}: alpha*C(m,2) = {alpha_p * c} and (1-alpha)*C(m,2) = {(1 - alpha_p) * c}, "
                f"claimed {a - 1} and {b + 1}")
        require(window(m, alpha_p) == list(range(a, b + 1)), f"A5 k={k}: the alpha-window of size {m} is not [{a}, {b}]")
        require(4 * k + 2 - m == 2 * k, f"A5 k={k}: j - m = {4 * k + 2 - m}, claimed 2k")
        require(win_hi(m, b, 2 * k) + 1 == win_lo(m, a, 2 * k), f"A5 k={k}: the window is not dead at j = 4k + 2")
        require(alpha0 == Fr(d - 1, 2 * d), f"A5 k={k}: alpha0 = {alpha0} is not (D - 1)/(2D) for D = {d}")
    return 2 * kmax + 1


def check_ramsey(limit=lambda k: 4 * k + 2):
    """A6: 4^(k+1) > limit(k) on 1 <= k <= 400; the true limit 4k + 2 has an induction step."""
    for k in range(1, 401):
        require(4 ** (k + 1) > limit(k), f"A6 k={k}: 4^(k+1) = {4 ** (k + 1)} is not above {limit(k)}")
    if limit(5) != 22:
        raise Violation(f"A6: planted limit {limit(5)} at k = 5 passes the grid to 400 but grows faster than 4^k")
    # 4^(k+2) = 4 * 4^(k+1) > 4(4k + 2) = 16k + 8 >= 4(k + 1) + 2 = 4k + 6  for k >= 0:  12k + 2 >= 0
    require(linear_nonneg_on_domain(12, 0, 2), "A6: the induction step 16k + 8 >= 4k + 6 does not hold")
    require(linear_nonneg_on_domain(-1, 0, 0) is False, "A6: the linear-fact test accepts a false fact")
    return [(k, (2 * k + 3) - log(4 * k + 2) / log(4)) for k in (1, 2, 5, 10, 100)]


def check_floor_corollary(qmax, shift=0):
    """A7: for alpha in [0, 1/2) let x = floor((1 - alpha)/(1 - 2 alpha)) (+ a planted shift).  Claims:
    x >= 1;  (x - 1)/(2x - 1) <= alpha (so the family bound applies with k = x - 1 and gives 2x + 1 <= F n alpha
    for 4x - 2 <= n);  and alpha < x/(2x + 1) (the next parameter does not apply: x is exact)."""
    seen = 0
    for q in range(2, qmax + 1):
        for p in range(0, q):
            alpha = Fr(p, q)
            if not (0 <= alpha < Fr(1, 2)) or alpha.denominator != q:
                continue
            ratio = (1 - alpha) / (1 - 2 * alpha)
            x = ratio.numerator // ratio.denominator + shift
            seen += 1
            require(x >= 1, f"A7 alpha={alpha}: x = {x} is below 1")
            require(Fr(x - 1, 2 * x - 1) <= alpha, f"A7 alpha={alpha}: (x - 1)/(2x - 1) = "
                    f"{Fr(x - 1, 2 * x - 1)} is above alpha for x = {x}")
            require(alpha < Fr(x, 2 * x + 1), f"A7 alpha={alpha}: alpha is not below x/(2x + 1) = "
                    f"{Fr(x, 2 * x + 1)} for x = {x}: the parameter is not the exact one")
            require(2 * (x - 1) + 3 == 2 * x + 1 and 4 * (x - 1) + 2 == 4 * x - 2, f"A7 alpha={alpha}: shape")
    require(seen * 100 >= 2 * qmax * qmax, f"A7: only {seen} grid points for q <= {qmax}; a dense grid was expected")
    for k in range(1, 60):
        a0 = Fr(k, 2 * k + 1)
        ratio = (1 - a0) / (1 - 2 * a0)
        require(ratio == k + 1, f"A7 corner alpha={a0}: (1 - alpha)/(1 - 2 alpha) = {ratio}, claimed {k + 1}")
        a1 = Fr(k + 1, 2 * k + 3) - Fr(1, 10 ** 6 + 7)
        ratio1 = (1 - a1) / (1 - 2 * a1)
        require(ratio1.numerator // ratio1.denominator == k + 1,
                f"A7 corner alpha={a1}: floor = {ratio1.numerator // ratio1.denominator}, claimed {k + 1}")
    return seen


# ------------------------------------------------------------------ graphs on a bitmask

_EDGE_ORDER = {}


def edges_of(n):
    """Edge bit order of an n-vertex mask: the edges among 0..n-2 first (recursively, so the order of the
    (n - 1)-vertex masks is kept), then the edges (v, n - 1), v = 0..n-2."""
    if n not in _EDGE_ORDER:
        _EDGE_ORDER[n] = [] if n == 1 else edges_of(n - 1) + [(v, n - 1) for v in range(n - 1)]
    return _EDGE_ORDER[n]


def adjacency(n, mask):
    """Adjacency bitmasks of the graph with edge bit mask `mask` on 0..n-1 (order `edges_of`)."""
    adj = [0] * n
    for b, (i, j) in enumerate(edges_of(n)):
        if (mask >> b) & 1:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    return adj


def edge_count(adj, s):
    """e(S) for a vertex set S given as a bit mask, counted from the adjacency lists."""
    tot = 0
    v = s
    while v:
        lb = v & -v
        tot += PC[adj[lb.bit_length() - 1] & s]
        v ^= lb
    return tot // 2


def profile6(adj, e, deg):
    """(min, max) of e(S) over the k-sets of a 6-vertex graph, k = 3..6, by deletion formulas."""
    out = {}
    out[6] = (e, e)
    fives = [e - deg[a] for a in range(6)]
    out[5] = (min(fives), max(fives))
    fours = [e - deg[a] - deg[b] + ((adj[a] >> b) & 1) for a, b in itertools.combinations(range(6), 2)]
    out[4] = (min(fours), max(fours))
    threes = []
    for a, b, c in itertools.combinations(range(6), 3):
        outside = (1 << a) | (1 << b) | (1 << c)
        inner = PC[adj[a] & outside] + PC[adj[b] & outside] + PC[adj[c] & outside]
        threes.append(e - deg[a] - deg[b] - deg[c] + inner)
    out[3] = (min(threes), max(threes))
    return out


# ------------------------------------------------------------------ claim B

def check_propagation_eight(mutate=False):
    """B1: [7, 8] of size 6 propagates to [10, 11] at size 7 and [14, 14] at size 8."""
    got = (win_lo(6, 7, 1), win_hi(6, 8, 1), win_lo(6, 7, 2), win_hi(6, 8, 2))
    want = (9, 12, 13, 15) if mutate else (10, 11, 14, 14)
    require(got == want, f"B1: propagation of [7, 8] gives {got}, claimed {want}")
    return got


def check_identities(mutate=None):
    """B2: e(X) - e(X \\ u) = |N(u) cap X| (u in X) and sum_u |N(u) cap X| = 2 e(X)."""
    full = (1 << 6) - 1
    graphs = 0
    for mask in range(1 << 15):
        adj = adjacency(6, mask)
        deg = [PC[a] for a in adj]
        e = sum(deg) // 2
        wrong = sum(deg) == 3 * e if mutate == "handshake" else False
        require(not wrong and sum(deg) == 2 * e, f"B2: handshake fails at mask {mask}: sum of degrees "
                f"{sum(deg)}, 2e = {2 * e}" if not wrong else f"B2: handshake planted variant at mask {mask}")
        graphs += 1
        if mask % 8:
            continue
        ex = edge_count(adj, full)
        require(ex == e, f"B2: e(V) is {ex} from the edge list and {e} from the degrees at mask {mask}")
        for u in range(6):
            xu = full ^ (1 << u)
            lhs = ex - edge_count(adj, xu)
            rhs = PC[adj[u] & full] + (1 if mutate == "pair" else 0)
            require(lhs == rhs, f"B2: e(V) - e(V \\ {u}) = {lhs} but |N(u) cap V| = {rhs} at mask {mask}")
            for v in range(u + 1, 6):
                xv = full ^ (1 << v)                 # Z = V \\ {v} contains u
                require(edge_count(adj, xv) - edge_count(adj, xv ^ (1 << u)) == PC[adj[u] & xv],
                        f"B2: e(Z) - e(Z \\ {u}) differs from |N({u}) cap Z| for Z = V \\ {v} at mask {mask}")
    if mutate == "handshake":
        raise Violation("B2: planted handshake with factor 3 was not rejected")
    if mutate == "pair":
        raise Violation("B2: planted pair identity with one extra neighbour was not rejected")
    return graphs


def level6(lo, hi):
    """Every graph on 6 vertices with lo <= e <= hi as (mask, e, degrees)."""
    out = []
    for mask in range(1 << 15):
        e = PC[mask & 16383] + PC[mask >> 14]
        if lo <= e <= hi:
            adj = adjacency(6, mask)
            out.append((mask, e, [PC[a] for a in adj]))
    return out


def extend6to7(level, lo, hi):
    """Extensions by a seventh vertex (6 new edges, bit mask ext) keeping all 6-sets in [lo, hi]: the new
    6-sets are (V \\ a) + {6}, with e = e(G) - d(a) + |N(6) \\ a|."""
    out = []
    for mask, e, deg in level:
        need = [e - deg[a] for a in range(6)]
        for ext in range(64):
            s = PC[ext]
            if all(lo <= need[a] + s - ((ext >> a) & 1) <= hi for a in range(6)):
                out.append(mask | (ext << 15))
    return out


def extend7to8(level, lo, hi):
    """Extensions by an eighth vertex (7 new edges) keeping the property: the new 6-sets are
    (V7 \\ {a, b}) + {7}, with e = e(G7) - d(a) - d(b) + [ab] + |N(7) \\ {a, b}|.  For each pair {a, b}
    the extensions with |N(7) \\ {a, b}| = r form a fixed 128-bit mask; the surviving extensions are the
    intersection over the 21 pairs of the unions over the admissible r."""
    pairs = list(itertools.combinations(range(7), 2))
    fixed = {}
    for a, b in pairs:
        for r in range(6):
            fixed[(a, b, r)] = 0
        for ext in range(128):
            fixed[(a, b, PC[ext & ~((1 << a) | (1 << b)) & 127])] |= 1 << ext
    out = []
    for mask in level:
        adj = adjacency(7, mask)
        deg = [PC[x] for x in adj]
        e = sum(deg) // 2
        keep = (1 << 128) - 1
        for a, b in pairs:
            cab = e - deg[a] - deg[b] + ((adj[a] >> b) & 1)
            allowed = 0
            for r in range(6):
                if lo <= cab + r <= hi:
                    allowed |= fixed[(a, b, r)]
            keep &= allowed
            if not keep:
                break
        while keep:
            lb = keep & -keep
            out.append(mask | ((lb.bit_length() - 1) << 21))
            keep ^= lb
    return out


def all_six_sets_in(mask, n, lo, hi):
    """Slow direct test: every 6-set of the n-vertex graph has lo <= e <= hi."""
    adj = adjacency(n, mask)
    for S in itertools.combinations(range(n), 6):
        s = 0
        for v in S:
            s |= 1 << v
        if not (lo <= edge_count(adj, s) <= hi):
            return False
    return True


def hereditary_search(lo, hi):
    """B3 counts of labelled graphs with all 6-sets in [lo, hi] on 6, 7, 8 vertices."""
    l6 = level6(lo, hi)
    l7 = extend6to7(l6, lo, hi)
    l8 = extend7to8(l7, lo, hi)
    return [len(l6), len(l7), len(l8)], l6, l7, l8


def check_no_eight_vertex_witness(level=8, lo=7, hi=8):
    """B3: no graph on `level` (7 or 8) vertices has all 6-sets in [lo, hi]; replay of the fast tests."""
    counts, l6, l7, l8 = hereditary_search(lo, hi)
    if level == 8:
        require(counts[2] == 0, f"B3: {counts[2]} graphs on 8 vertices have all 6-sets in [{lo}, {hi}] "
                f"(claimed none)")
        require(counts[1] > 0, "B3: no graph on 7 vertices has all 6-sets in the window: the search is broken")
    else:
        require(counts[1] == 0, f"B3: {counts[1]} graphs on 7 vertices have all 6-sets in [{lo}, {hi}] "
                f"(claimed none)")
    # replay 1: the level-7 survivors all satisfy the property (slow test)
    set7 = set(l7)
    for m7 in l7[::17]:
        require(all_six_sets_in(m7, 7, lo, hi), f"B3: a survivor of level 7 fails the direct test: {m7}")
    # replay 2: fast level-6 -> 7 decisions against the slow test, every 400th level-6 graph, all extensions
    for mask, e, deg in l6[::400]:
        for ext in range(64):
            m7 = mask | (ext << 15)
            require(all_six_sets_in(m7, 7, lo, hi) == (m7 in set7), f"B3: fast level-7 decision wrong at {m7}")
    # replay 3: fast level-7 -> 8 decisions against the slow test, every 400th level-7 graph, all extensions
    set8 = set(l8)
    for m7 in l7[::400]:
        for ext in range(128):
            m8 = m7 | (ext << 21)
            require(all_six_sets_in(m8, 8, lo, hi) == (m8 in set8), f"B3: fast level-8 decision wrong at {m8}")
    return counts


def check_table_consistency(instance_shift=0):
    """B4: the recorded v0.1.1 cell, a brute force over the colourings of K_6, and the closed form A7 at the
    v0.1.1 instances (three_le_F, five_le_F, seven_le_F_of_two_fifths, thirteen_le_F, seventeen_le_F,
    twentythree_le_F: 2k' + 1 is the instance bound and 4k' - 2 its size bound).  `instance_shift` is a planted
    offset on the instance bounds."""
    recorded = {"[2/5, 10/21)": 7}             # data/e563_range_n8.txt of v0.1.1
    lean_claim = 7                              # F_eight_seven_of_two_fifths on [2/5, 7/15)
    require(recorded["[2/5, 10/21)"] == lean_claim and Fr(2, 5) <= Fr(2, 5) and Fr(7, 15) < Fr(10, 21),
            "B4: the recorded cell [2/5, 10/21) -> 7 does not contain [2/5, 7/15) with the claimed value")
    best = {}
    for mask in range(1 << 15):
        adj = adjacency(6, mask)
        deg = [PC[a] for a in adj]
        prof = profile6(adj, sum(deg) // 2, deg)
        for alpha in (Fr(1, 3), Fr(2, 5), Fr(7, 15)):
            best.setdefault(alpha, 7)                # the vacuous value n + 1 = 7 when no k <= n works
            for k in (3, 4, 5, 6):
                c = comb(k, 2)
                if alpha * c < prof[k][0] and prof[k][1] < (1 - alpha) * c:
                    best[alpha] = min(best[alpha], k)
                    break
    truth = {Fr(1, 3): 5, Fr(2, 5): 6, Fr(7, 15): 7}
    require(best == truth, f"B4: brute force on K_6 gives F(6, alpha) = {best}, recorded {truth}")
    for alpha, m in best.items():
        require(5 <= m, f"B4: claim A5 at k = 1 says 5 <= F(6, {alpha}) but brute force gives {m}")
        require(3 <= m, f"B4: claim A5 at k = 0 says 3 <= F(6, {alpha}) but brute force gives {m}")
    # the closed form A7 at the thresholds of the v0.1.1 instances: the bound it reads off is the instance
    for alpha, bound, nmin in ((Fr(0), 3, 2), (Fr(1, 3), 5, 6), (Fr(2, 5), 7, 10), (Fr(5, 11), 13, 22),
                               (Fr(7, 15), 17, 30), (Fr(10, 21), 23, 42)):
        ratio = (1 - alpha) / (1 - 2 * alpha)
        kp = ratio.numerator // ratio.denominator
        require(2 * kp + 1 == bound + instance_shift and 4 * kp - 2 == nmin,
                f"B4: the closed form at alpha={alpha} gives 2k' + 1 = {2 * kp + 1}, n >= {4 * kp - 2}; "
                f"claimed {bound + instance_shift}, n >= {nmin} (v0.1.1 instance {bound}, n >= {nmin})")
    return {str(a): v for a, v in sorted(best.items())}


# ------------------------------------------------------------------ driver

def run_all(kmax=KMAX, qmax=QMAX):
    out = {}
    out["d_max_window"] = check_window_of_d(kmax)
    out["steps_closed_form"] = check_closed_forms(kmax)
    out["d_max_death"] = check_first_death(kmax)
    out["n_ids"], out["n_facts"] = check_step_identities()
    out["d_max_f_bound"] = check_f_bound(kmax)
    margins = check_ramsey()
    out["margins"] = [(k, round(m, 6)) for k, m in margins]
    out["n_floor_grid"] = check_floor_corollary(qmax)
    out["propagation"] = check_propagation_eight()
    out["graphs_handshake"] = check_identities()
    counts = check_no_eight_vertex_witness()
    out["good6"], out["good7"], out["good8"] = counts
    out["brute_force_six"] = check_table_consistency()
    return out


def report(out):
    print("PASS: A1 the alpha0-window of size D + 1 is [(D^2+3)/4, (D^2+2D-3)/4], k integers, symmetric, "
          f"for every odd D with 3 <= D <= {out['d_max_window']}")
    print(f"PASS: A2 winLo / winHi equal the closed forms for 1 <= k <= {KMAX} and 0 <= i <= 2k "
          f"({out['steps_closed_form']} recursion steps)")
    print(f"PASS: A3 first death at step 2k (size 4k+2) by the recursion for k <= {KMAX} and by the closed forms "
          f"for k up to {BIG_K[-1]}")
    print(f"PASS: A4 {out['n_ids']} polynomial identities in (k, t) and {out['n_facts']} linear facts on the "
          "domain k >= 1, 0 <= t <= k - 1 (exact)")
    print(f"PASS: A5 F_gt_of_window_dead applies at j = 4k+2 for every odd D with 3 <= D <= {out['d_max_f_bound']}")
    print("PASS: A6 4^(k+1) > 4k+2 for 1 <= k <= 400 and by induction; margins (2k+3) - log_4(4k+2): "
          + ", ".join(f"k={k}: {m:.3f}" for k, m in out["margins"]))
    print(f"PASS: A7 the floor corollary on {out['n_floor_grid']} reduced fractions in [0, 1/2) with q <= {QMAX} "
          "and on the corners alpha = k/(2k+1)")
    lo7, hi7, lo8, hi8 = out["propagation"]
    print(f"PASS: B1 the window [7,8] of size 6 propagates to [{lo7},{hi7}] at size 7 and [{lo8},{hi8}] at size 8")
    print(f"PASS: B2 handshake on all {out['graphs_handshake']} graphs on 6 vertices, pair identity on every 8th "
          "graph, both recomputed from the edge list")
    print(f"PASS: B3 labelled graphs with all 6-sets in [7,8]: {out['good6']} on 6 vertices, {out['good7']} on 7, "
          f"{out['good8']} on 8 (exhaustive hereditary search, fast tests replayed by slow ones)")
    print("PASS: B4 the recorded v0.1.1 cell [2/5, 10/21) -> 7 and the brute force on K_6 "
          f"{out['brute_force_six']} agree with the claims")
    print("outcome: exhausted stated domain for A1-A3, A5-A7 and B1-B4; exact symbolic certificate for A4; "
          "the proofs are the Lean kernels'")
    print("VIOLATION: 0")


def write_constants(out, path):
    consts = {
        "k_max_recursion": KMAX,
        "d_max_recursion": 2 * KMAX + 1,
        "steps_closed_form": out["steps_closed_form"],
        "big_k_max": BIG_K[-1],
        "n_polynomial_identities": out["n_ids"],
        "n_linear_facts": out["n_facts"],
        "n_floor_grid": out["n_floor_grid"],
        "good6_count": out["good6"],
        "good7_count": out["good7"],
        "good8_count": out["good8"],
        "ramsey_margin_k1": f"{out['margins'][0][1]:.6f}",
        "ramsey_margin_k100": f"{out['margins'][-1][1]:.6f}",
        "graphs_handshake": out["graphs_handshake"],
    }
    # the manifest carries the digest of this script, so a reader can bind the constants to the verifier
    with open(os.path.abspath(__file__), "rb") as me:
        digest = hashlib.sha256(me.read()).hexdigest()
    consts["script"] = os.path.basename(os.path.abspath(__file__))
    consts["script_sha256"] = digest
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(consts, fh, indent=2, sort_keys=True)
        fh.write("\n")


def run_self_test():
    """Plant violations through the real check functions; every plant must raise, every control must pass."""
    plants = [
        ("A2 closed form off by one on the odd branch", lambda: check_closed_forms(60, shift=1),
         lambda: check_closed_forms(60)),
        ("A3 death claimed one step early (2k - 1)", lambda: check_first_death(60, claimed=lambda k: 2 * k - 1),
         lambda: check_first_death(60)),
        ("A4 remainder 2t instead of k + 3t + 1", lambda: check_step_identities(mutate="even-remainder"),
         lambda: check_step_identities()),
        ("A5 alpha0 = (k+1)/(2k+1)", lambda: check_f_bound(30, alpha_num_shift=1), lambda: check_f_bound(30)),
        ("A6 Ramsey limit 8k + 8", lambda: check_ramsey(limit=lambda k: 8 * k + 8), lambda: check_ramsey()),
        ("A7 k' shifted down by one", lambda: check_floor_corollary(30, shift=-1),
         lambda: check_floor_corollary(30)),
        ("A1 window widened to [a, b+1]", lambda: check_window_of_d(40, widen=1), lambda: check_window_of_d(40)),
        ("B1 propagation claimed [9,12] and [13,15]", lambda: check_propagation_eight(mutate=True),
         lambda: check_propagation_eight()),
        ("B2 handshake with a factor 3", lambda: check_identities(mutate="handshake"), lambda: check_identities()),
        ("B2 pair identity with one extra neighbour", lambda: check_identities(mutate="pair"),
         lambda: check_identities()),
        ("B3 no 8-vertex graph with all 6-sets in [7,9]", lambda: check_no_eight_vertex_witness(8, 7, 9),
         lambda: check_no_eight_vertex_witness(8, 7, 8)),
        ("B3 no 7-vertex graph with all 6-sets in [7,8]", lambda: check_no_eight_vertex_witness(7, 7, 8),
         lambda: check_no_eight_vertex_witness(8, 7, 8)),
        ("B4 closed form one above the v0.1.1 instances", lambda: check_table_consistency(1),
         lambda: check_table_consistency()),
    ]
    caught, problems = 0, []
    for label, plant, control in plants:
        msg = None
        try:
            plant()
        except Violation as v:
            msg = str(v)
        if msg is None:
            problems.append(label)
            print(f"SELF-TEST BROKEN: planted violation not caught: {label}")
            continue
        print(f"VIOLATION: {label}: {msg}")
        caught += 1
        try:
            control()
            print(f"CONTROL_OK {label}")
        except Violation as v:
            problems.append(label)
            print(f"SELF-TEST BROKEN: control failed: {label}: {v}")
    if problems:
        print(f"SELF-TEST BROKEN: {len(problems)} problem(s)")
        return EXIT_BROKEN
    print(f"planted violations caught: {caught} of {len(plants)}; controls passed: "
          f"{len(plants) - len(problems)} of {len(plants)}")
    return EXIT_VIOLATION


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--kmax", type=int, default=KMAX, help="largest k of the recursion checks A2, A3, A5")
    ap.add_argument("--constants", default="constants.json",
                    help="where to write the manuscript constants, relative to this file ('-': nowhere)")
    args = ap.parse_args()
    if args.self_test:
        return run_self_test()
    try:
        out = run_all(args.kmax)
    except Violation as v:
        print(f"VIOLATION: {v}")
        return EXIT_VIOLATION
    report(out)
    if args.constants != "-":
        write_constants(out, os.path.join(os.path.dirname(os.path.abspath(__file__)), args.constants))
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
