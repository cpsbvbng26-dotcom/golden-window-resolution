#!/usr/bin/env python3
"""The Lean definitions, transcribed, give the paper's printed numbers (2026-12-15).

The axioms of lean/GoldenWindow/Basic.lean are statements about the formal definitions. If a definition
differed from the paper's, an axiom could be false. This check covers part of them, from the forced path to
h: it transcribes those definitions of Basic.lean literally (the recursion of forcedPath, the
stop guard of returnSet, G as a sum over returnSet, zStar as the root of G = 1 in (0,1), h = -log zStar,
dim = h / log(1/δ) as the dimension-formula axiom states) and compares what they give with numbers printed
in the paper (paper/golden-window-resolution.tex, Section 4):

1. the plateau with Aδ = {1, 4}: at its midpoint the return set is {1, 4} and h = 0.32228461597103;
   just inside its two ends dim is 0.718152 and 0.735483;
2. δ = 1/φ + 10^-k: Aδ = {1, N} with N = 44 (k = 10) and N = 379 (k = 80), and dim = 0.1317585615 and
   0.0244019292;
3. δ = 2/3 - 10^-k: (1 - dim)/(ε C) = 1.00359 (k = 4), 1.0000695 (k = 6) and 1.000000015 (k = 10),
   with C = 11.4760443557125.

survivorS and the maps that define it (T, L, R, H, survivorK, betaTransform, holeEnd) are not transcribed;
dim is computed from the axiom's formula h / log(1/δ), not from survivorS. The numbers come from the same
definitions as the paper's own scripts, so this is a check of consistency, not an independent one.
It does not prove that the definitions match the paper. It shows that they reproduce what the paper
computed from its own definitions, at these points. Boundary conventions that matter only on the countable
set D (where some sₖ equals 1 or δX exactly), such as δX ≤ sₖ against δX < sₖ, cannot be seen at these
points; they were checked by reading the definitions against the paper.

  python3 verification/check_lean_defs.py           # the check
  python3 verification/check_lean_defs.py --break   # drops the stop guard, the stopping return, or changes X; each must fail
"""
import sys

import mpmath as mp

mp.mp.dps = 140
PHI = (1 + mp.sqrt(5)) / 2


def X_def(d):
    return (2 * d - 1) / (d * (1 - d))


def return_set(d, variant="lean", kmax=20000):
    """returnSet δ = {k+1 : δX ≤ sₖ ∧ ∀ j < k, sⱼ ∉ [δX, 1)}, read until the first stop."""
    X = X_def(d) if variant != "bad_X" else (2 * d - 1) / (d * (1 + d))
    dX = d * X
    s = X
    out = []
    for k in range(kmax):
        hit = (s >= 1) if variant == "stop_not_counted" else (dX <= s)
        if hit:
            out.append(k + 1)
        stop = dX <= s < 1
        if stop and variant != "no_guard":
            break
        s = (s - 1) / d if s >= 1 else s / d
        if variant == "no_guard" and len(out) > 60:
            break
    return out


def zstar(A):
    def G(z):
        return mp.fsum(z ** n for n in A)
    lo, hi = mp.mpf(0), mp.mpf(1)
    for _ in range(460):
        mid = (lo + hi) / 2
        if G(mid) < 1:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def dim_of(d, variant="lean"):
    A = return_set(d, variant)
    z = zstar(A)
    h = -mp.log(z)
    return A, h, h / mp.log(1 / d)


def close(x, printed):
    """x agrees with the printed decimal to the digits printed."""
    s = str(printed)
    places = len(s.split(".")[1]) if "." in s else 0
    return abs(x - mp.mpf(s)) <= mp.mpf(10) ** (-places) / 2 + mp.mpf(10) ** (-places - 3)


def problems(variant="lean"):
    out = []
    lo, hi = mp.mpf("0.638413352921706"), mp.mpf("0.645200388386225")
    A, h, _ = dim_of((lo + hi) / 2, variant)
    if A != [1, 4]:
        out.append(f"plateau midpoint: return set {A[:6]}, expected [1, 4]")
    if not close(h, "0.32228461597103"):
        out.append(f"plateau midpoint: h = {mp.nstr(h, 16)}, printed 0.32228461597103")
    for d, printed in ((lo + mp.mpf("1e-13"), "0.718152"), (hi - mp.mpf("1e-13"), "0.735483")):
        _, _, dm = dim_of(d, variant)
        if not close(dm, printed):
            out.append(f"plateau end {mp.nstr(d, 16)}: dim = {mp.nstr(dm, 10)}, printed {printed}")
    for k, N, printed in ((10, 44, "0.1317585615"), (80, 379, "0.0244019292")):
        A, _, dm = dim_of(1 / PHI + mp.mpf(10) ** (-k), variant)
        if A != [1, N]:
            out.append(f"1/φ + 10^-{k}: return set {A[:6]}, expected [1, {N}]")
        if not close(dm, printed):
            out.append(f"1/φ + 10^-{k}: dim = {mp.nstr(dm, 12)}, printed {printed}")
    C = mp.mpf("11.4760443557125")
    for k, printed in ((4, "1.00359"), (6, "1.0000695"), (10, "1.000000015")):
        eps = mp.mpf(10) ** (-k)
        _, _, dm = dim_of(mp.mpf(2) / 3 - eps, variant)
        ratio = (1 - dm) / (eps * C)
        if not close(ratio, printed):
            out.append(f"2/3 - 10^-{k}: (1 - dim)/(εC) = {mp.nstr(ratio, 10)}, printed {printed}")
    return out


def main():
    if "--break" in sys.argv[1:]:
        bad = 0
        for v, name in (("no_guard", "the stop guard of returnSet removed"),
                        ("stop_not_counted", "the stopping step not counted as a return (only sₖ ≥ 1)"),
                        ("bad_X", "X with δ(1 + δ) in the denominator")):
            caught = bool(problems(v))
            print(f"  {'caught' if caught else 'MISSED'}: {name}")
            bad += not caught
        sys.exit(1 if bad else 0)
    out = problems()
    for p in out:
        print(p)
    if out:
        sys.exit(1)
    print("the transcribed Lean definitions give the paper's printed numbers at the plateau {1, 4}, "
          "at 1/φ + 10^-10 and 10^-80, and at 2/3 - 10^-4, 10^-6 and 10^-10")


if __name__ == "__main__":
    main()
