# Copyright (c) 2026 Tony Yan. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Computes the curves of chart.html and writes chart.json: python3 chart.py

A round trap with N atoms, no interactions. The temperature t is k_B T/ħω. Every number is a sum over the
levels of the trap, with the fugacity z found by bisection, as in `HarmonicTrap.condensedFraction`.
"""

import json
import math
import pathlib

ZETA3 = 1.2020569031595942


def excited(t, z):
    """Atoms outside the lowest level: the shell with n quanta has (n+1)(n+2)/2 levels."""
    total = 0.0
    for n in range(1, int(45 * t) + 2):
        q = z * math.exp(-n / t)
        total += (n + 1) * (n + 2) / 2 * q / (1 - q)
    return total


def bisect(low, high, too_high, steps):
    for _ in range(steps):
        mid = (low + high) / 2
        if too_high(mid):
            high = mid
        else:
            low = mid
    return (low + high) / 2


def fraction(atoms, t):
    """Share of the atoms in the lowest level, which holds n₀ = z/(1 - z)."""
    return bisect(0.0, float(atoms), lambda n0: n0 + excited(t, n0 / (1 + n0)) > atoms, 70) / atoms


curves = {}
for atoms in (100, 1000, 10000, 1000000):
    limit = (atoms / ZETA3) ** (1 / 3)
    critical = bisect(0.05, 2 * limit, lambda t: excited(t, 1) > atoms, 60)
    curves[atoms] = {"tc": round(critical / limit, 5), "ftc": round(fraction(atoms, critical), 4),
                     "f": [round(fraction(atoms, i / 40 * limit), 4) for i in range(1, 53)]}
pathlib.Path(__file__).with_name("chart.json").write_text(json.dumps(curves) + "\n")
