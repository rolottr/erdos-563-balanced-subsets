#!/usr/bin/env python3
"""check-first script for Erdos #563: exact small values of F(n, alpha) and structural bounds.

Claim under test (upstream definition, formal-conjectures `563.lean`):

    F(n, alpha) = sInf {m | exists a 2-colouring G of K_n such that every set X of at least m
                          vertices has  alpha*C(|X|,2) < e_G(X)  and  e_G(X) < (1-alpha)*C(|X|,2)},

where e_G(X) is the number of red edges inside X (G is the red graph).  A colouring is a bit
mask over the E = n(n-1)/2 edges (bit set = red).  The profile of a colouring is
(min_k, max_k) = the smallest and the largest number of red edges inside a k-subset, k = 3..n.
F(n, alpha) is determined by the list of the profiles of all colourings of K_n.

Modes:

  --self-test   plants 8 violations into the real verification functions and expects each one to
                raise a `VIOLATION:` line; the 8 restored controls print `CONTROL_OK`.
                Exit 10: every planted violation caught and every control passed.
                Exit 1:  the checker is broken (a violation was not caught, or a control failed).
  --range       the real run.  Exit 0: every claim holds on the stated domain.
                Exit 10: a claim is false (`VIOLATION:` line).  Exit 2: usage.

Claims (all on the stated finite domains, all fully enumerated: outcome class `exhausted stated
domain`; the structured colourings are `verified witness`):

  CROSSCHECK  the C enumerator (e563_profiles.c, Gray code) and the pure-Python reference give
              the same profile counts for every colouring of K_n, n <= FULL_PYTHON.
  HEREDITY    every colouring of K_n, every alpha on the grid, every m: all sets of size >= m
              are balanced  iff  all sets of size exactly m are balanced (n <= MAX_N).
  PLATEAU     F(n, alpha) = F(n, 0) for every 0 <= alpha < 1/6 on the grid (n <= MAX_N); the
              exact end of the plateau is printed per n (it is 1/3 for 3 <= n <= 8).
  JUMP        F(n, alpha) = n + 1 iff alpha >= 1/2 - 1/(2 C(n,2)) when C(n,2) is odd, iff
              alpha >= 1/2 when it is even (alpha < 1/2 on the grid).
  STEPS       F(n, .) is not decreasing and constant between consecutive breakpoints
              e / C(k,2), 3 <= k <= n (grid = breakpoints and three inner points).
  CONSTANT    if every m-set of a colouring has exactly t red edges then C(m,2) e(Z) = t C(|Z|,2)
              for every Z (every colouring of K_n, n <= 6; first masks of every profile for
              n = 7, 8).  No colouring of K_n (6 <= n <= MAX_N) has all 4-sets at 3 red edges or
              all 5-sets at 5.  The 5-cycle on K_5 has both.
  TABLE       the exact values of F(n, alpha) on each alpha interval, n <= 8 (LEAN_INTERVALS), and
              the bounds Lean proves for n = 8 on [2/5, 7/15) (LEAN_BOUNDS).
  WITNESS     the structured colourings have the claimed profiles, the best colourings that the
              search found for each table entry appear in the enumerator output, and the
              colourings of Erdos563/Table.lean have exactly the windows stated there
              (LEAN_WITNESSES).
  RAMSEY      log n / log 4 < F(n, alpha) on the grid (float, with the margin printed).
  PROPAGATION the window propagation of Erdos563/Propagation.lean: if every m-set has
              between a and b red edges, every j-set (j >= m) has between win_lo and win_hi edges,
              for every profile of K_n (n <= MAX_N) and every window (tight and neighbours).  The
              Lean instances (window valid for alpha >= c, first death size) are recomputed, and
              a second independent implementation (exact rationals, ceil/floor on the size) must
              agree with the first on every window of size m <= 24.

Exact integer and rational arithmetic for every pass/fail decision.  Deterministic output,
independent of `--procs`: the stored mask of a profile is the colouring with that profile that
comes first in the enumeration order, whatever the chunking, and a tie in `best_profile` goes to
the least profile (sorted order).
"""

import argparse
import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as Fr

N_PLANTS = 8
EXIT_VIOLATION = 10
EXIT_BROKEN = 1
EXIT_USAGE = 2

HERE = os.path.dirname(os.path.abspath(__file__))
C_SRC = os.path.join(HERE, "e563_profiles.c")

#: The exact values stated in Erdos563/Table.lean: F(n, alpha) = v on [left, right).
LEAN_INTERVALS = {
    3: [(Fr(0), Fr(1, 3), 3), (Fr(1, 3), Fr(1, 2), 4)],
    4: [(Fr(0), Fr(1, 3), 3), (Fr(1, 3), Fr(1, 2), 4)],
    5: [(Fr(0), Fr(1, 3), 3), (Fr(1, 3), Fr(1, 2), 4)],
    6: [(Fr(0), Fr(1, 3), 4), (Fr(1, 3), Fr(2, 5), 5), (Fr(2, 5), Fr(7, 15), 6),
        (Fr(7, 15), Fr(1, 2), 7)],
    7: [(Fr(0), Fr(1, 3), 4), (Fr(1, 3), Fr(2, 5), 5), (Fr(2, 5), Fr(7, 15), 6),
        (Fr(7, 15), Fr(10, 21), 7), (Fr(10, 21), Fr(1, 2), 8)],
    8: [(Fr(0), Fr(1, 3), 4), (Fr(1, 3), Fr(2, 5), 5), (Fr(7, 15), Fr(10, 21), 7),
        (Fr(10, 21), Fr(1, 2), 8)],
}

#: Bounds (not exact values) that Lean proves for n = 8: F(8, alpha) in [lo, hi] on [l, r).
LEAN_BOUNDS = {8: [(Fr(2, 5), Fr(7, 15), 6, 7), (Fr(7, 15), Fr(10, 21), 7, 7)]}

#: The propagation instances of Erdos563/Propagation.lean:
#: (c, m, a, b, j): for alpha >= c the window of size m lies in [a, b]; the propagated window
#: first dies at size j.  The Lean theorem says: m < F n alpha for n >= j.
PROPAGATION_INSTANCES = [
    (Fr(2, 5), 6, 7, 8, 10),
    (Fr(7, 15), 10, 22, 23, 14),
    (Fr(7, 15), 12, 31, 35, 22),
    (Fr(7, 15), 16, 57, 63, 30),
    (Fr(10, 21), 22, 111, 120, 42),
]

#: Values stated in Erdos563/Witnesses.lean: (m, a, b, i, lo, hi).
WITNESS_VALUES = [
    (6, 7, 8, 3, 18, 18), (6, 7, 8, 4, 23, 22), (10, 22, 23, 3, 39, 39), (10, 22, 23, 4, 46, 45),
    (12, 31, 35, 9, 105, 105), (12, 31, 35, 10, 116, 115), (16, 57, 63, 1, 65, 71),
    (16, 57, 63, 13, 203, 203), (16, 57, 63, 14, 218, 217), (22, 111, 120, 19, 410, 410),
    (22, 111, 120, 20, 431, 430), (4, 3, 3, 2, 8, 7),
]


class Violation(Exception):
    """A claim is false on the tested domain.  Carries the structured VIOLATION record."""


def require(cond, name, msg):
    """The one failure path of every verification function (never a bare assert)."""
    if not cond:
        raise Violation(f"{name}: {msg}")


# ---------------------------------------------------------------- colourings and profiles

def c2(k):
    return k * (k - 1) // 2


def edge_index(n, a, b):
    if a > b:
        a, b = b, a
    return a * n - a * (a + 1) // 2 + (b - a - 1)


def mask_of_edges(n, edges):
    m = 0
    for a, b in edges:
        m |= 1 << edge_index(n, a, b)
    return m


def edges_of_mask(n, mask):
    out = []
    for a in range(n):
        for b in range(a + 1, n):
            if (mask >> edge_index(n, a, b)) & 1:
                out.append((a, b))
    return out


def edge_masks(n):
    """For every vertex subset X (bit mask), the mask of the edges inside X."""
    edges = [(a, b) for a in range(n) for b in range(a + 1, n)]
    em = [0] * (1 << n)
    for X in range(1 << n):
        m = 0
        for b, (a, c) in enumerate(edges):
            if (X >> a) & 1 and (X >> c) & 1:
                m |= 1 << b
        em[X] = m
    return em


def popcount(x):
    return bin(x).count("1")


def counts_by_size(mask, n, em):
    """counts[k] = red-edge counts of all k-subsets, k = 3..n (reference code)."""
    counts = {k: [] for k in range(3, n + 1)}
    for X in range(1 << n):
        k = popcount(X)
        if k >= 3:
            counts[k].append(popcount(mask & em[X]))
    return counts


def profile(mask, n, em=None):
    if em is None:
        em = edge_masks(n)
    c = counts_by_size(mask, n, em)
    return tuple((min(c[k]), max(c[k])) for k in range(3, n + 1))


def enumerate_python(n):
    """Reference: every colouring of K_n.  profile -> [count, first mask]."""
    em = edge_masks(n)
    res = {}
    for mask in range(1 << c2(n)):
        p = profile(mask, n, em)
        if p in res:
            res[p][0] += 1
        else:
            res[p] = [1, mask]
    return res


def gray_to_mask(i):
    return i ^ (i >> 1)


_C_BIN = None


def compile_c():
    global _C_BIN
    if _C_BIN is None:
        d = tempfile.mkdtemp(prefix="e563_")
        _C_BIN = os.path.join(d, "e563_profiles")
        r = subprocess.run(["gcc", "-O2", "-std=c11", "-Wall", "-o", _C_BIN, C_SRC],
                           capture_output=True, text=True)
        if r.returncode != 0:
            raise SystemExit(f"cannot compile {C_SRC}: {r.stderr}")
    return _C_BIN


def enumerate_c(n, procs=1):
    """C enumerator over all colourings of K_n.  profile -> [count, first mask].  `count` is the
    number of colourings with the profile.  `first mask` is the colouring with that profile that
    comes first in the enumeration order (the least Gray index over all chunks), so the result
    does not depend on `procs`."""
    exe = compile_c()
    total = 1 << c2(n)
    res = {}
    for i in range(procs):
        s, e = i * total // procs, (i + 1) * total // procs
        r = subprocess.run([exe, str(n), str(s), str(e)], capture_output=True, text=True)
        if r.returncode != 0:
            raise SystemExit(f"enumerator failed: {r.stderr}")
        for line in r.stdout.splitlines():
            head, tail = line.split(" : ")
            nums = [int(x) for x in head.split()]
            cnt, first = [int(x) for x in tail.split()]
            p = tuple((nums[2 * j], nums[2 * j + 1]) for j in range(n - 2))
            rec = res.setdefault(p, [0, None])
            rec[0] += cnt
            rec[1] = first if rec[1] is None else min(rec[1], first)
    for rec in res.values():
        rec[1] = gray_to_mask(rec[1])
    return res


def canonical_profiles(res):
    """Canonical bytes: sorted `min_3 max_3 ... : count first_mask` lines."""
    lines = []
    for p in sorted(res):
        nums = [str(x) for pair in p for x in pair]
        lines.append(" ".join(nums) + f" : {res[p][0]} {res[p][1]}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- F on exact rationals

def window(k, alpha):
    """Integers e with alpha*C(k,2) < e < (1-alpha)*C(k,2)."""
    c = c2(k)
    return [e for e in range(c + 1) if alpha * c < e < (1 - alpha) * c]


def size_ok(p, k, alpha):
    mn, mx = p[k - 3]
    return alpha * c2(k) < mn and mx < (1 - alpha) * c2(k)


def least_m(p, n, alpha):
    """The least m such that every set of size >= m is balanced.  No set of size <= 2 is ever
    balanced (a 2-set has one edge: 0 < e < 1 is impossible), so the least m is at least 3;
    then 2 + the largest size k >= 3 that fails."""
    worst = 3
    for k in range(3, n + 1):
        if not size_ok(p, k, alpha):
            worst = max(worst, k + 1)
    return worst


def all_sizes_ok(p, n, m, alpha):
    """Every set of size >= m is balanced.  False for m <= 2: a 2-set is never balanced."""
    if m <= 2:
        return False
    return all(size_ok(p, k, alpha) for k in range(m, n + 1))


def exact_size_ok(p, n, m, alpha):
    return 3 <= m <= n and size_ok(p, m, alpha)


def F(n, alpha, profiles):
    return min(least_m(p, n, alpha) for p in profiles)


def breakpoints(n):
    """Every alpha where F(n, .) can change: e / C(k,2), 3 <= k <= n, 1 <= e <= C(k,2)/2."""
    pts = {Fr(0)}
    for k in range(3, n + 1):
        for e in range(1, c2(k) // 2 + 1):
            if Fr(e, c2(k)) < Fr(1, 2):
                pts.add(Fr(e, c2(k)))
    return sorted(pts)


def inner_points(n):
    """Three points strictly inside every interval between consecutive breakpoints: the quarter,
    the half and a point just below the next breakpoint."""
    b = breakpoints(n)
    out = []
    for i in range(len(b) - 1):
        l, r = b[i], b[i + 1]
        step = Fr(1, 10 ** 6) / (r - l).denominator
        out += [l + (r - l) / 4, (l + r) / 2, r - step]
    return out


def grid(n):
    return sorted(set(breakpoints(n)) | set(inner_points(n)))


def jump_point(n):
    c = c2(n)
    return Fr(1, 2) if c % 2 == 0 else Fr(1, 2) - Fr(1, 2 * c)


def intervals(bps, values):
    """Merge consecutive equal values: [(left, right_open, value)].  The right end of the last
    interval is None (the value holds up to 1/2, which is not in the domain)."""
    out = []
    for a, f in zip(bps, values):
        if out and out[-1][2] == f:
            continue
        if out:
            out[-1] = (out[-1][0], a, out[-1][2])
        out.append((a, None, f))
    return out


def witness_for(n, alpha, profiles):
    """A colouring (mask) that attains F(n, alpha): the least m over all colourings, and among
    the profiles with that m the one with the least stored mask.  The stored mask of a profile
    (`enumerate_c`) is its first colouring in enumeration order: a valid witness, not necessarily
    the least mask with that profile.  Returns (mask, m)."""
    best = min(profiles, key=lambda p: (least_m(p, n, alpha), profiles[p][1]))
    return profiles[best][1], least_m(best, n, alpha)


def str_fr(a):
    return f"{a.numerator}/{a.denominator}"


# ---------------------------------------------------------------- structured witnesses

def w_pentagon():
    """The 5-cycle on 0..4: red edges i-(i+1)."""
    return 5, [((i + 1) % 5, i) for i in range(5)]


def w_two_triangles():
    """Two red triangles 012 and 345; every other edge blue."""
    return 6, [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]


def w_hepta():
    """C_7 plus the chords 0-3, 1-4, 2-5: degrees (3,3,3,3,3,3,2), 10 red edges."""
    return 7, [((i + 1) % 7, i) for i in range(7)] + [(0, 3), (1, 4), (2, 5)]


def w_edge3():
    return 3, [(0, 1)]


def w_path4():
    return 4, [(0, 1), (1, 2), (2, 3)]


def w_star4():
    return 4, [(0, 1), (0, 2), (0, 3)]


def w_seven_edges():
    return 6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3)]


def w_seven_eleven():
    return 7, [(0, 2), (0, 3), (0, 4), (0, 6), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (3, 4),
               (3, 5)]


def w_bipartite34():
    return 7, [(a, b) for a in range(3) for b in range(3, 7)]


def w_eight_fourteen():
    return 8, [(0, 3), (0, 5), (0, 7), (1, 2), (1, 4), (1, 5), (1, 7), (2, 3), (2, 6), (2, 7),
               (3, 5), (3, 6), (4, 5), (4, 6)]


def w_bipartite44():
    return 8, [(a, b) for a in range(4) for b in range(4, 8)]


def w_eight_ten():
    return 8, [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4),
               (2, 6), (2, 7), (3, 4), (3, 5)]


QR17 = {1, 2, 4, 8, 9, 13, 15, 16}


def w_paley17():
    """Paley graph on Z_17: red iff a - b is a non-zero square mod 17."""
    return 17, [(a, b) for a in range(17) for b in range(a + 1, 17) if (a - b) % 17 in QR17]


WITNESS_PROFILES = {
    "pentagon": ((1, 2), (3, 3), (5, 5)),
    "two_triangles": ((1, 3), (2, 3), (4, 4), (6, 6)),
    "hepta": None,  # printed; its windows are claimed in LEAN_WITNESSES
    "paley17": None,  # printed; the claim is min_4 >= 1 and max_4 <= 5 (checked below)
}

#: The colourings of Erdos563/Table.lean: (n, edges) with the window [a, b] of the sets of
#: size m that the Lean file states.  The check: min_m = a and max_m = b.
LEAN_WITNESSES = {
    "edge3": (w_edge3(), 3, 1, 1),
    "path4": (w_path4(), 3, 1, 2),
    "star4": (w_star4(), 4, 3, 3),
    "pentagon@3": (w_pentagon(), 3, 1, 2),
    "pentagon@4": (w_pentagon(), 4, 3, 3),
    "twoTriangles@4": (w_two_triangles(), 4, 2, 3),
    "twoTriangles@5": (w_two_triangles(), 5, 4, 4),
    "sevenEdges": (w_seven_edges(), 6, 7, 7),
    "sevenEleven": (w_seven_eleven(), 4, 2, 4),
    "bipartite34": (w_bipartite34(), 5, 4, 6),
    "hepta@6": (w_hepta(), 6, 7, 8),
    "hepta@7": (w_hepta(), 7, 10, 10),
    "eightFourteen": (w_eight_fourteen(), 4, 2, 4),
    "bipartite44": (w_bipartite44(), 5, 4, 6),
    "eightTen": (w_eight_ten(), 7, 10, 11),
    "paley17@4": (w_paley17(), 4, 1, 5),
}


# ---------------------------------------------------------------- window propagation

def win_lo(m, a, i):
    """Lower end at size m + i (integer arithmetic, as the Lean definition)."""
    x = a
    for k in range(i):
        x = ((m + k + 1) * x + (m + k - 1) - 1) // (m + k - 1)
    return x


def win_hi(m, b, i):
    """Upper end at size m + i (integer arithmetic, as the Lean definition)."""
    x = b
    for k in range(i):
        x = (m + k + 1) * x // (m + k - 1)
    return x


def win_lo_hi_rational(m, a, b, i):
    """Independent implementation of the propagation: exact rationals with explicit ceil and
    floor on the size j (the first implementation works with integer division on the step)."""
    L, U, j = Fr(a), Fr(b), m
    while j < m + i:
        j += 1
        L = Fr(math.ceil(j * L / (j - 2)))
        U = Fr(math.floor(j * U / (j - 2)))
    return L, U


# ---------------------------------------------------------------- the real verification functions

def check_crosscheck(res_c, res_py, n):
    require(res_c.keys() == res_py.keys(), "CROSSCHECK",
            f"n={n}: profile sets differ; only C {sorted(set(res_c) - set(res_py))[:2]}, "
            f"only Python {sorted(set(res_py) - set(res_c))[:2]}")
    for p in res_c:
        require(res_c[p][0] == res_py[p][0], "CROSSCHECK",
                f"n={n} profile {p}: count {res_c[p][0]} (C) vs {res_py[p][0]} (Python)")
        require(profile(res_py[p][1], n) == p, "CROSSCHECK", f"n={n} Python first mask differs")
    require(sum(r[0] for r in res_c.values()) == 1 << c2(n), "CROSSCHECK",
            f"n={n}: total {sum(r[0] for r in res_c.values())} != 2^{c2(n)}")


def check_heredity(profiles, n, alphas, direction="up"):
    """HEREDITY.  `up`: all m-sets balanced => all sets of size >= m balanced (the theorem).
    `down` is the planted false direction: all sets of size >= m + 1 balanced => all m-sets
    balanced (m < n)."""
    for p in profiles:
        for m in range(2, n + 1):
            for a in alphas:
                exact = exact_size_ok(p, n, m, a)
                if direction == "up":
                    every = all_sizes_ok(p, n, m, a)
                    require(not exact or every, "HEREDITY",
                            f"profile {p} n={n} m={m} alpha={a}: all {m}-sets balanced but a "
                            f"larger set is not")
                elif 3 <= m < n:
                    larger = all_sizes_ok(p, n, m + 1, a)
                    require(not larger or exact, "HEREDITY_DOWN",
                            f"profile {p} n={n} m={m} alpha={a}: all sets of size >= {m + 1} "
                            f"balanced but some {m}-set is not")


def check_plateau(n, alpha, f, f0):
    """PLATEAU at one point."""
    require(alpha >= Fr(1, 6) or f == f0, "PLATEAU", f"F({n},{alpha}) = {f} but F({n},0) = {f0}")


def check_jump(n, alpha, f):
    """JUMP at one point (alpha < 1/2)."""
    if alpha < Fr(1, 2):
        require((f == n + 1) == (alpha >= jump_point(n)), "JUMP",
                f"n={n} alpha={alpha}: F={f}, jump point {str_fr(jump_point(n))}")


def check_step(n, bps, vb, inner, vi):
    """STEPS: not decreasing on the breakpoints; constant on every half-open interval between
    consecutive breakpoints (tested at the breakpoints and at three inner points)."""
    for i in range(len(vb) - 1):
        require(vb[i] <= vb[i + 1], "STEPS", f"F({n},.) drops from {vb[i]} at {bps[i]} to "
                f"{vb[i + 1]} at {bps[i + 1]}")
    for a, f in zip(inner, vi):
        i = max(j for j in range(len(bps)) if bps[j] <= a)
        require(f == vb[i], "STEPS",
                f"F({n},.) changes inside [{bps[i]}, {bps[i + 1] if i + 1 < len(bps) else '?'}): "
                f"{vb[i]} at the left end, {f} at {a}")


def check_constant_identity(n, mask, em):
    """CONSTANT: all m-sets at t edges => C(m,2) e(Z) = t C(|Z|,2) for every Z with |Z| >= m."""
    c = counts_by_size(mask, n, em)
    for m in range(3, n + 1):
        vals = c[m]
        t = vals[0]
        if any(v != t for v in vals):
            continue
        for k in range(m, n + 1):
            for e in c[k]:
                require(c2(m) * e == t * c2(k), "CONSTANT",
                        f"n={n} mask={mask}: all {m}-sets at {t} edges but a {k}-set has {e}")


def constant_colourings(res, m, t):
    """Profiles whose m-sets all have exactly t red edges: [(count, first mask)]."""
    return [tuple(r) for p, r in res.items() if p[m - 3] == (t, t)]


def check_constant_instances(all_res):
    """No colouring of K_n (6 <= n) has all 4-sets at 3 or all 5-sets at 5 red edges;
    the 5-cycle on K_5 has both."""
    for n, res in sorted(all_res.items()):
        if n < 6:
            continue
        for m, t in ((4, 3), (5, 5)):
            found = constant_colourings(res, m, t)
            require(not found, "CONSTANT_INSTANCE",
                    f"a colouring of K_{n} has every {m}-set at exactly {t} red edges "
                    f"(count, first mask) {found[:1]}")
    n5 = all_res.get(5)
    if n5 is not None:
        for m, t in ((4, 3), (5, 5)):
            found = constant_colourings(n5, m, t)
            require(found, "CONSTANT_CONTROL",
                    f"no colouring of K_5 has every {m}-set at exactly {t} red edges")


def claimed_value(n, alpha):
    for l, r, v in LEAN_INTERVALS.get(n, []):
        if l <= alpha < r:
            return v
    return None


def check_table(n, alpha, f):
    """TABLE at one point of the grid: the Lean interval claim holds there."""
    v = claimed_value(n, alpha)
    if v is not None:
        require(f == v, "TABLE", f"F({n},{alpha}) computed {f}, Lean table says {v}")


def check_witness(name, n, edges, em, claimed):
    p = profile(mask_of_edges(n, edges), n, em)
    if claimed is not None:
        require(p == claimed, "WITNESS", f"{name}: profile {p}, claimed {claimed}")
    return p


def check_ramsey(n, alpha, f):
    bound = math.log(n) / math.log(4)
    require(bound < f, "RAMSEY", f"log {n}/log 4 = {bound:.6f} >= F({n},{alpha}) = {f}")


def check_propagation_profile(p, n, m, a, b):
    """PROPAGATION on one profile and one window [a, b] at size m: every j >= m has
    win_lo <= min_j and max_j <= win_hi (the Lean theorem `edgeCount_in_propagated_window`)."""
    for j in range(m, n + 1):
        lo, hi = p[j - 3]
        require(win_lo(m, a, j - m) <= lo, "PROPAGATION",
                f"profile {p} m={m} window [{a},{b}]: lower end at size {j} is {win_lo(m, a, j - m)}"
                f" but a {j}-set has {lo} edges")
        require(hi <= win_hi(m, b, j - m), "PROPAGATION",
                f"profile {p} m={m} window [{a},{b}]: upper end at size {j} is {win_hi(m, b, j - m)}"
                f" but a {j}-set has {hi} edges")


def check_propagation_instances():
    """The Lean instances: the window of size m is valid for alpha >= c, the propagated window is
    not empty below j and empty at j; the two implementations agree."""
    for c, m, a, b, j in PROPAGATION_INSTANCES:
        C = c2(m)
        require(c * C >= a - 1 and (1 - c) * C <= b + 1, "PROPAGATION_INSTANCE",
                f"c={c} m={m}: window [{a},{b}] does not contain the alpha-window for alpha >= c")
        for i in range(0, j - m):
            require(win_hi(m, b, i) >= win_lo(m, a, i), "PROPAGATION_INSTANCE",
                    f"c={c} m={m} [{a},{b}]: the window is already empty at size {m + i}")
        require(win_hi(m, b, j - m) < win_lo(m, a, j - m), "PROPAGATION_INSTANCE",
                f"c={c} m={m} [{a},{b}]: the window is not empty at size {j}")
        for i in range(0, 60):
            L1, U1 = win_lo(m, a, i), win_hi(m, b, i)
            L2, U2 = win_lo_hi_rational(m, a, b, i)
            require((L1, U1) == (int(L2), int(U2)), "PROPAGATION_CROSSCHECK",
                    f"m={m} [{a},{b}] step {i}: integer ({L1},{U1}) vs rational ({L2},{U2})")
    for m, a, b, i, lo, hi in WITNESS_VALUES:
        got = (win_lo(m, a, i), win_hi(m, b, i))
        require(got == (lo, hi), "PROPAGATION_WITNESS",
                f"winLo/winHi ({m},{a},{b}) step {i}: computed {got}, claimed {(lo, hi)}")


def check_propagation_crosscheck():
    """Both implementations agree on every window of size m <= 12 and on a sample above."""
    for m in range(3, 25):
        C = c2(m)
        windows = [(a, b) for a in range(C + 1) for b in range(a, C + 1)]
        if len(windows) > 3000:
            windows = windows[::len(windows) // 3000 + 1]
        for a, b in windows:
            L2, U2 = win_lo_hi_rational(m, a, b, 40)
            require((win_lo(m, a, 40), win_hi(m, b, 40)) == (int(L2), int(U2)),
                    "PROPAGATION_CROSSCHECK", f"m={m} [{a},{b}] step 40: integer "
                    f"({win_lo(m, a, 40)},{win_hi(m, b, 40)}) vs rational ({L2},{U2})")


def best_profile(n, m, profiles):
    """The profile that keeps every set of size >= m balanced for the largest alpha, and
    that largest alpha (exact): min over k >= m of min(min_k, C(k,2) - max_k) / C(k,2).
    The profiles are visited in sorted order, so a tie goes to the least profile."""
    best, arg = None, None
    for p in sorted(profiles):
        a = min(Fr(min(p[k - 3][0], c2(k) - p[k - 3][1]), c2(k)) for k in range(m, n + 1))
        if best is None or a > best:
            best, arg = a, p
    return best, arg


# ---------------------------------------------------------------- modes

def self_test(args):
    caught, problems = [], []

    def plant(name, fn):
        try:
            fn()
        except Violation as v:
            caught.append(name)
            print(f"VIOLATION: {v}")
        else:
            problems.append(f"{name}: the planted violation was NOT caught")

    def control(name, fn):
        try:
            fn()
            print(f"CONTROL_OK {name}")
        except Violation as v:
            problems.append(f"{name}: the control failed: {v}")

    res5py = enumerate_python(5)
    res5c = enumerate_c(5, args.procs)
    em5 = edge_masks(5)

    # S2: CROSSCHECK.  One count of the C histogram is corrupted.
    def s2_bad():
        mutated = {p: list(r) for p, r in res5c.items()}
        mutated[sorted(mutated)[0]][0] += 1
        check_crosscheck(mutated, res5py, 5)

    plant("S2 CROSSCHECK (one C count + 1)", s2_bad)
    control("S2 CROSSCHECK (C = Python on the 1024 colourings of K_5)",
            lambda: check_crosscheck(res5c, res5py, 5))

    # S1: TABLE.  A value lowered below the truth.
    res6 = enumerate_c(6, args.procs)
    t6 = {a: F(6, a, res6) for a in grid(6)}

    def claim(a, v):
        require(t6[a] == v, "TABLE", f"F(6,{a}) computed {t6[a]}, claim {v}")

    plant("S1 TABLE F(6,0) claimed 3", lambda: claim(Fr(0), 3))
    plant("S1 TABLE F(6,1/3) claimed 4", lambda: claim(Fr(1, 3), 4))
    control("S1 TABLE F(6,0) = 4, F(6,1/3) = 5, F(6,2/5) = 6, F(6,7/15) = 7",
            lambda: [claim(Fr(0), 4), claim(Fr(1, 3), 5), claim(Fr(2, 5), 6),
                     claim(Fr(7, 15), 7)])

    # S3: WITNESS.  The 5-cycle with the edge 4-0 moved to 4-2.
    bad = (5, [(1, 0), (2, 1), (3, 2), (4, 3), (4, 2)])
    plant("S3 WITNESS 5-cycle with the edge 4-0 moved to 4-2",
          lambda: check_witness("pentagon-broken", *bad, em5, WITNESS_PROFILES["pentagon"]))
    control("S3 WITNESS 5-cycle profile",
            lambda: check_witness("pentagon", *w_pentagon(), em5, WITNESS_PROFILES["pentagon"]))

    # S4: CONSTANT.  An existential claim on a failing instance, and on a passing one.
    def exists(n, m, t, res):
        found = constant_colourings(res, m, t)
        require(found, "CONSTANT_EXIST",
                f"no colouring of K_{n} has all {m}-sets at exactly {t} red edges")

    plant("S4 CONSTANT K_6 with all 4-sets at 3 red edges (does not exist)",
          lambda: exists(6, 4, 3, res6))
    control("S4 CONSTANT K_5 with all 4-sets at 3 red edges (the 5-cycle)",
            lambda: exists(5, 4, 3, res5py))

    # S5: HEREDITY goes upward only.  The downward statement fails on a real profile.
    g5 = grid(5)
    plant("S5 HEREDITY downward (all 5-sets balanced => all 4-sets balanced)",
          lambda: check_heredity(list(res5py), 5, g5, direction="down"))
    control("S5 HEREDITY upward on every profile of K_5",
            lambda: check_heredity(list(res5py), 5, g5))

    # S6: PROPAGATION.  The lower end of the window is pushed up by one (a larger lower bound on
    # the edge counts must fail); the true window passes.
    p0 = sorted(res5py)[0]
    m0 = 4
    plant("S6 PROPAGATION lower end of the window raised by 1",
          lambda: check_propagation_profile(p0, 5, m0, p0[m0 - 3][0] + 1, p0[m0 - 3][1]))
    control("S6 PROPAGATION on the tight window of every profile of K_5",
            lambda: [check_propagation_profile(p, 5, m, p[m - 3][0], p[m - 3][1])
                     for p in res5py for m in range(3, 6)])

    # S7: a death size that is one too small is not a death.
    c, m, a, b, j = PROPAGATION_INSTANCES[2]
    plant("S7 PROPAGATION_INSTANCE death size one too small",
          lambda: require(win_hi(m, b, j - 1 - m) < win_lo(m, a, j - 1 - m), "PROPAGATION_INSTANCE",
                          f"the window [{a},{b}] of size {m} is not empty at size {j - 1}"))
    control("S7 PROPAGATION_INSTANCE the five Lean instances", check_propagation_instances)

    for p in problems:
        print(f"SELF-TEST BROKEN: {p}")
    if problems:
        return EXIT_BROKEN
    if len(caught) != N_PLANTS:
        print(f"SELF-TEST BROKEN: {len(caught)} of {N_PLANTS} planted violations caught")
        return EXIT_BROKEN
    print(f"planted violations caught: {N_PLANTS} of {N_PLANTS}; controls passed: "
          f"{N_PLANTS} of {N_PLANTS}")
    return EXIT_VIOLATION


def run_range(args):
    report = {"mode": "range", "max_n": args.max_n, "full_python": args.full_python, "n": {}}
    res = {}
    for n in range(3, args.max_n + 1):
        res[n] = enumerate_c(n, args.procs)
    # CROSSCHECK against the independent reference
    for n in range(3, min(args.max_n, args.full_python) + 1):
        check_crosscheck(res[n], enumerate_python(n), n)
    tables = {}
    for n in range(3, args.max_n + 1):
        bps, inner = breakpoints(n), inner_points(n)
        vb = [F(n, a, res[n]) for a in bps]
        vm = [F(n, a, res[n]) for a in inner]
        tables[n] = (bps, vb, inner, vm)
        report["n"][str(n)] = {
            "colourings": 1 << c2(n),
            "distinct_profiles": len(res[n]),
            "profiles_sha256": hashlib.sha256(canonical_profiles(res[n]).encode()).hexdigest(),
            "table_at_breakpoints": [[str_fr(a), f] for a, f in zip(bps, vb)],
            "intervals": [[str_fr(l), None if r is None else str_fr(r), f]
                          for l, r, f in intervals(bps, vb)],
        }
    # WITNESS: a colouring that attains every table entry (checked again by the reference code)
    for n in range(3, args.max_n + 1):
        em = edge_masks(n)
        rows = []
        for l, _r, f in intervals(tables[n][0], tables[n][1]):
            mask, m = witness_for(n, l, res[n])
            require(m == f, "WITNESS_TABLE", f"n={n} alpha={l}: witness has m={m}, table {f}")
            require(least_m(profile(mask, n, em), n, l) == f, "WITNESS_TABLE",
                    f"n={n} alpha={l}: the reference code gives F={least_m(profile(mask, n, em), n, l)}")
            rows.append([str_fr(l), f, mask, edges_of_mask(n, mask)])
        report["n"][str(n)]["witnesses"] = rows
    # HEREDITY, PLATEAU, JUMP, STEPS, TABLE, RAMSEY on every grid point
    for n in range(3, args.max_n + 1):
        bps, vb, inner, vm = tables[n]
        g = grid(n)
        check_heredity(list(res[n]), n, g)
        for a, f in zip(bps + inner, vb + vm):
            check_plateau(n, a, f, vb[0])
            check_jump(n, a, f)
            check_table(n, a, f)
            check_ramsey(n, a, f)
        check_step(n, bps, vb, inner, vm)
    # CONSTANT: the identity on every colouring of K_n (n <= 6) and on the first mask of
    # every profile (n = 7, 8); the instances.
    for n in range(3, args.max_n + 1):
        em = edge_masks(n)
        masks = range(1 << c2(n)) if n <= 6 else [r[1] for r in res[n].values()]
        for mask in masks:
            check_constant_identity(n, mask, em)
    check_constant_instances({n: res[n] for n in range(3, args.max_n + 1)})
    # PROPAGATION: the window bounds on every profile (tight window and its neighbours)
    for n in range(3, args.max_n + 1):
        for p in res[n]:
            for m in range(3, n + 1):
                mn, mx = p[m - 3]
                for a in range(max(0, mn - 1), mn + 1):
                    for b in range(mx, min(c2(m), mx + 1) + 1):
                        check_propagation_profile(p, n, m, a, b)
    check_propagation_instances()
    check_propagation_crosscheck()
    # LEAN_BOUNDS for n = 8
    for nn, rows in LEAN_BOUNDS.items():
        if nn <= args.max_n:
            pts = breakpoints(nn) + inner_points(nn)
            for l, r, lo, hi in rows:
                for a in pts:
                    if l <= a < r:
                        f = F(nn, a, res[nn])
                        require(lo <= f <= hi, "TABLE_LEAN",
                                f"F({nn},{a}) = {f}, Lean says {lo} <= F <= {hi}")
    # WITNESS: the colourings of Table.lean have exactly the stated windows
    for name, ((wn, edges), m, a, b) in LEAN_WITNESSES.items():
        pw = profile(mask_of_edges(wn, edges), wn)
        require(pw[m - 3] == (a, b), "WITNESS_LEAN",
                f"{name}: sets of size {m} have {pw[m - 3][0]}..{pw[m - 3][1]} edges, "
                f"Lean says [{a}, {b}]")
        report.setdefault("lean_witnesses", {})[name] = {"n": wn, "m": m, "window": [a, b]}
    # WITNESS: the structured colourings
    for name, w in (("pentagon", w_pentagon()), ("two_triangles", w_two_triangles()),
                    ("hepta", w_hepta()), ("paley17", w_paley17())):
        n, edges = w
        p = check_witness(name, n, edges, edge_masks(n), WITNESS_PROFILES[name])
        report[name] = {"n": n, "red_edges": len(edges), "mask": mask_of_edges(n, edges),
                        "profile": [list(x) for x in p]}
        if name == "paley17":
            require(p[1] == (1, 5), "WITNESS",
                    f"paley17: every 4-set should have 1..5 red edges, profile k=4 is {p[1]}")
        if n <= args.max_n:
            require(p in res[n], "WITNESS", f"{name}: its profile is not in the K_{n} output")
            best, arg = best_profile(n, F(n, Fr(0), res[n]), res[n])
            report[name]["best_alpha_for_entry"] = str_fr(best)
    # the largest alpha with F(n, alpha) = F(n, 0), and the best mask for it
    for n in range(3, args.max_n + 1):
        m0 = F(n, Fr(0), res[n])
        best, arg = best_profile(n, m0, res[n])
        report["n"][str(n)]["plateau_end"] = str_fr(best)
        report["n"][str(n)]["plateau_witness_mask"] = res[n][arg][1]
        report["n"][str(n)]["plateau_witness_edges"] = edges_of_mask(n, res[n][arg][1])
        # the F values on [0, plateau_end) equal F(n,0)
        bps, vb, inner, vm = tables[n]
        for a, f in zip(bps + inner, vb + vm):
            check_plateau(n, a, f, m0)
    text = report_text(report, res, tables, args)
    print(text)
    report["text"] = text
    if args.json:
        with open(args.json, "w") as fh:
            json.dump(report, fh, indent=1, sort_keys=True, default=str)
    print("outcome: exhausted stated domain (every colouring of K_n enumerated, 3 <= n <= "
          f"{args.max_n}); the structured colourings are verified witnesses")
    return 0


def report_text(report, res, tables, args):
    out = ["Erdos #563: exact finite values of F(n, alpha); exact rational arithmetic; "
           "C enumerator e563_profiles.c (Gray code), cross-checked by pure Python up to n = "
           f"{min(args.max_n, args.full_python)}"]
    for n in range(3, args.max_n + 1):
        r = report["n"][str(n)]
        out.append(f"n={n}: colourings=2^{c2(n)} distinct_profiles={r['distinct_profiles']} "
                   f"profiles_sha256={r['profiles_sha256'][:16]} "
                   f"plateau F(n,alpha)=F(n,0) up to alpha={r['plateau_end']} (open)")
        for l, rt, f in r["intervals"]:
            out.append(f"  F({n},alpha) = {f} for alpha in [{l}, {rt if rt is not None else '1/2'})")
        for l, f, mask, edges in r["witnesses"]:
            out.append(f"  witness for alpha >= {l}: mask={mask} red edges={edges}")
    for name in ("pentagon", "two_triangles", "hepta", "paley17"):
        if name in report:
            r = report[name]
            out.append(f"{name}: n={r['n']} red_edges={r['red_edges']} mask={r['mask']} "
                       f"profile(k:min-max)=" + " ".join(
                           f"{k}:{mn}-{mx}" for k, (mn, mx) in
                           zip(range(3, r["n"] + 1), r["profile"])))
    for n in range(3, args.max_n + 1):
        r = report["n"][str(n)]
        bps, vb, _, _ = tables[n]
        margin = min(f - math.log(n) / math.log(4) for f in set(vb))
        out.append(f"n={n}: Ramsey margin min_alpha (F - log n/log 4) = {margin:.6f} "
                   f"(float, informational); plateau witness mask={r['plateau_witness_mask']} "
                   f"red edges={r['plateau_witness_edges']}")
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--range", action="store_true")
    ap.add_argument("--max-n", type=int, default=7, help="largest n for the C enumerator")
    ap.add_argument("--full-python", type=int, default=6,
                    help="largest n for the full pure-Python reference enumeration")
    ap.add_argument("--procs", type=int, default=4)
    ap.add_argument("--json")
    args = ap.parse_args()
    if args.self_test == args.range:
        print("use exactly one of --self-test, --range", file=sys.stderr)
        return EXIT_USAGE
    try:
        if args.self_test:
            return self_test(args)
        return run_range(args)
    except Violation as v:
        print(f"VIOLATION: {v}")
        return EXIT_VIOLATION


if __name__ == "__main__":
    sys.exit(main())
