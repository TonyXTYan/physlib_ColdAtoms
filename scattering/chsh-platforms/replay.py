#!/usr/bin/env python3
"""Offline arithmetic checks for the CHSH platform examples, using Python 3.

Uniform setting pairs, one prespecified stake, threshold 20, all live shots
counted. Power assumes a conditional win floor and enough live shots.
These are checks of the models, not evidence of laboratory calibration,
causal independence or a measured violation. No data files are needed.
"""
from fractions import Fraction as Q
from itertools import product


def check(ok, message):
    if not ok:
        raise ValueError(message)


def ideal_tables():
    # Platforms.same_law. Each ideal cell is (1 + k sqrt(2)/2)/4.
    # Represent it by k. Measure phases in units of pi/4.
    def cosine(n):
        return {1: 1, 3: -1, 5: -1, 7: 1}[n % 8]

    for x, y, a, b in product(range(2), repeat=4):
        A, B = 2*x, 1-2*y
        parity = (-1)**(a+b)
        expected = parity * (-1)**(x*y)
        singlet = -cosine(A-B)
        values = (
            parity * cosine(A-B),                     # circuit
            parity * cosine(A + (2*y-1)),             # path
            parity * cosine(2*(Q(A, 2)-Q(B, 2))),     # polarisation, Phi+
            (-1)**(a+1-b) * singlet,                  # polarisation, Psi-
            (-1)**(a+1-b) * singlet,                  # spin, Bob reversed
            -parity * cosine(A + 3 + 2*y),            # Ramsey and Bragg, dark phase cancels
        )
        check(all(k == expected for k in values), f"ideal cell {(x,y,a,b)}")
    print("All 16 ideal cells agree across the six encodings.")


def retuning():
    # CircuitAxes.quarter. Equal independent Z flip probability on both wires.
    v = (1 - 2*Q(1, 4))**2
    for t, expected in [(Q(1), Q(25, 8)), (v, Q(17, 4))]:
        # Bob uses angles +/- arctan(t). E = numerator / sqrt(1 + t^2).
        numerators = (1, 1, v*t, -v*t)
        facets = [sum(s*e for s, e in zip(signs, numerators))
                  for signs in product((-1, 1), repeat=4) if sum(signs) in (-2, 2)]
        check(len(facets) == 8, "facet enumeration")
        largest_sq = max(facets)**2 / (1 + t*t)
        check(largest_sq == expected, "phase-flip score")
        print(f"Bob tangent {t}, largest squared CHSH score {largest_sq}, "
              f"{'violation' if largest_sq > 4 else 'local'}.")


def budget(name, lo, hi, stake, shots, lower, upper):
    # Circuit.moment decreases with the win probability. Uniformly in b in [0,1),
    # moment(hi,b) >= lower iff the following quadratic is nonnegative.
    a, d, c = 3*lower/16, Q(1, 4)-hi+lower/2, 1-lower
    check(0 < lower < 1 and d*d < 4*a*c, f"{name} lower bound")
    moment = lo/(1+stake/4) + (1-lo)/(1-3*stake/4)
    check(0 <= stake < 1 and 0 < lo <= hi <= 1, f"{name} parameters")
    check(lower <= moment <= upper < 1, f"{name} upper bound")
    check(400 * upper**shots <= 1 < 400 * lower**(shots-1), f"{name} shot count")
    print(f"{name:17} {shots:5,} shots   stake {stake}   verified win lower bound {lo}")


def budgets():
    # cos^2(pi/8) = 1 - sin^2(pi/8) = (2 + sqrt(2))/4.
    L, H = Q("1.414213"), Q("1.414214")
    check(0 < L and L*L < 2 < H*H, "sqrt(2) enclosure")
    check(Q(".85355") <= (2+L)/4 < (2+H)/4 <= Q(".853554"), "ideal win")
    budget("Ideal", Q(".85355"), Q(".853554"), Q(3, 10), 349,
           Q(".98296"), Q(".98297"))

    # CircuitShots.sample. Decay, phase flips, depolarisation, readout errors.
    g, p, keep, up, down = map(Q, (".0199", ".01", ".99", ".01", ".02"))
    gain, bias = keep*(1-up-down), down-up

    def win(root):
        offset = (bias+gain*g)*(bias+gain*g*root/2)
        gain_sq = (gain*(1-g))**2 + (gain*(1-2*p))**2*(1-g)
        return Q(1, 2) + (2*offset + root*gain_sq)/8

    check(Q(".810214") <= win(L) <= win(H) <= Q(".810215"), "noisy win")
    budget("Noisy circuit", Q(".810214"), Q(".810215"), Q(1, 6), 1129,
           Q(".9947027"), Q(".994705"))

    # PhotonBudget.design. Use cos(theta) >= 1 - theta^2/2 at 50 mrad.
    bg_a, bg_b = Q(".0001"), Q(".0002")
    a, b = (1-bg_a)*Q(".97"), (1-bg_b)*Q(".95")
    contrast = a*b*Q(".98")*(1-2*Q(".005"))*(1-2*Q(".008"))
    floor = 2*(1-2*bg_a-a)*(1-2*bg_b-b) + contrast*2*L*(1-Q(".05")**2/2)
    check(floor >= Q("2.48"), "photon score")
    budget("Photon floor", Q(".81"), Q(".81"), Q(1, 6), 1137,
           Q(".994742"), Q(4352, 4375))

    # FluorescenceBell.score_bound. Bound the total phase error by 0.2 rad.
    score = 2*L*Q(".91")**2*(1-Q(".2")**2/2) - 2*Q(".05")**2
    check(score >= Q("2.2") and Q(1, 2)+Q("2.2")/8 == Q(31, 40), "score boundary")
    budget("Score 2.2 floor", Q(31, 40), Q(31, 40), Q(17, 250), 6939,
           Q(".9991369"), Q(964300, 965133))
    print("Each count is minimal for the fixed-stake reciprocal bound at its")
    print("stated design or floor. The actual miss probability can be smaller.")


if __name__ == "__main__":
    ideal_tables()
    retuning()
    budgets()
