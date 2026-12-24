#!/usr/bin/env python3
"""Finite check of the recursion behind the uniform window-death theorem (Erdos #563).

Since v0.2.0 the observation below is a theorem for every odd D, proved in Lean
(Erdos563/Symmetric.lean: winLo_symmetric_thm, winHi_symmetric_thm, symmetric_window_alive_thm,
symmetric_window_death_thm, erdos_563_uniform_window_bound_thm).  This script stays as the exact finite
check of the same recursion on [3, 399] that the v0.1.1 record kept; the Lean proof does not use it.

For an odd integer D let alpha = (D - 1) / (2 D), so 1 - 2 alpha = 1 / D, and let m = D + 1.
The alpha-window of size m is the set of integers e with alpha * C(m,2) < e < (1 - alpha) * C(m,2).
`F_gt_of_window_dead` (Erdos563/Propagation.lean) says: if this window, propagated by the
recursion `winLo` / `winHi`, is empty at size j, then m < F(n, alpha) for every n >= j.

Observed, with exact rational arithmetic and the recursion of erdos563_finite_values.py
(`win_lo`, `win_hi`): for every odd D with D_MIN <= D <= D_MAX the window of size D + 1 first dies
at size j = 2 D.  At these points the window-propagation obstruction therefore gives
F(n, alpha) >= D + 2 = 1 / (1 - 2 alpha) + 2 for n >= 2 D.

This is a finite check on a finite range.  The general statement is the Lean theorem of v0.2.0; the
v0.1.1 Lean instances (D = 5, 15, 21) are three of its points.

Modes:
  --range      exit 0: the observation holds on [D_MIN, D_MAX]; exit 10: `VIOLATION:` line.
  --self-test  plants the false variant "dies at 2 D - 1" (one size too early) and runs the true
               claim on [3, 21]: exit 10 when the planted violation is caught and the control
               passes; exit 1: broken.
"""

import argparse
import sys
from fractions import Fraction as Fr

import erdos563_finite_values as ref

D_MIN, D_MAX = 3, 399
EXIT_VIOLATION, EXIT_BROKEN, EXIT_USAGE = 10, 1, 2


class Violation(Exception):
    pass


def require(cond, what):
    if not cond:
        raise Violation(what)


def death_size(m, lo, hi, cap):
    """The first size j > m at which the propagated window is empty; None if it is alive at cap."""
    j = m
    while j < cap:
        j += 1
        L, U = ref.win_lo(m, lo, j - m), ref.win_hi(m, hi, j - m)
        if U < L:
            return j
    return None


def window_of(d):
    """The alpha-window of size d + 1 for alpha = (d - 1) / (2 d), d odd: [(d^2 + 3)/4, (d^2 + 2d - 3)/4]."""
    a = Fr(d - 1, 2 * d)
    w = ref.window(d + 1, a)
    lo, hi = (d * d + 3) // 4, (d * d + 2 * d - 3) // 4
    require(w and min(w) == lo and max(w) == hi and len(w) == (d - 1) // 2,
            f"D={d}: window {w}, claimed [{lo}, {hi}]")
    return lo, hi


def check(dmax, claimed, quiet=True):
    """Check that the window of size d + 1 first dies at size claimed(d), for odd d in [D_MIN, dmax].
    Returns the rows (d, lo, hi, j)."""
    rows = []
    for d in range(D_MIN, dmax + 1, 2):
        lo, hi = window_of(d)
        j = death_size(d + 1, lo, hi, 4 * d + 10)
        require(j == claimed(d), f"D={d}: window [{lo}, {hi}] of size {d + 1} dies at {j}, "
                                  f"claimed {claimed(d)}")
        rows.append((d, lo, hi, j))
        if not quiet:
            print(f"D={d} m={d + 1} window=[{lo}, {hi}] first empty at size {j}")
    return rows


def run_range(args):
    rows = check(args.dmax, lambda d: 2 * d, quiet=False)
    for d, lo, hi, j in rows:
        print(f"D={d} m={d + 1} window=[{lo}, {hi}] first empty at size {j} (2D)")
    print(f"observation holds for every odd D with {D_MIN} <= D <= {args.dmax}: "
          f"{len(rows)} values; the window of size D + 1 first dies at size 2 D, so the "
          f"propagation obstruction gives F(n, alpha) >= D + 2 for n >= 2 D at "
          f"alpha = (D - 1) / (2 D)")
    print("outcome: finite check of the recursion on a finite range; the all-odd-D statement is the Lean "
          "theorem erdos_563_uniform_window_bound (Erdos563/Symmetric.lean)")
    return 0


def run_self_test(args):
    caught, problems = None, []
    try:
        check(21, lambda d: 2 * d - 1)
    except Violation as v:
        caught = str(v)
    else:
        problems.append("planted violation 'dies at 2 D - 1' was not caught")
    print(f"VIOLATION: {caught}" if caught else "SELF-TEST BROKEN: planted violation not caught")
    try:
        rows = check(21, lambda d: 2 * d)
        print(f"CONTROL_OK true claim on odd D in [{D_MIN}, 21]: {len(rows)} values")
    except Violation as v:
        print(f"SELF-TEST BROKEN: control failed: {v}")
        problems.append("control failed")
    for p in problems:
        print(f"SELF-TEST BROKEN: {p}")
    if problems:
        return EXIT_BROKEN
    print("planted violations caught: 1 of 1; controls passed: 1 of 1")
    return EXIT_VIOLATION


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--range", action="store_true")
    ap.add_argument("--dmax", type=int, default=D_MAX, help="largest odd D checked by --range")
    args = ap.parse_args()
    if args.self_test == args.range:
        print("use exactly one of --self-test, --range", file=sys.stderr)
        return EXIT_USAGE
    try:
        return run_self_test(args) if args.self_test else run_range(args)
    except Violation as v:
        print(f"VIOLATION: {v}")
        return EXIT_VIOLATION


if __name__ == "__main__":
    sys.exit(main())
