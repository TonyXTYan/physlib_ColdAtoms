#!/usr/bin/env python3
"""Exact offline checks for two-mode squeezing, homodyne bins and parity.

Only the Python 3.10+ standard library is required. The calculation uses
model parameters and rational bounds throughout. The integrated Lean
proofs justify the Gaussian integrals, spectral identities and global
inequalities used here.
"""
from fractions import Fraction as Q
from itertools import permutations, product

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
SIGNS = (1, -1)
ONE = Q(1)
BASE = Q(31, 32)
FLOOR = Q(31, 40)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def decimal(x, digits=7):
    """Nearest decimal with integer rounding for a nonnegative fraction."""
    check(x >= 0, "negative display value")
    scale = 10**digits
    whole, part = divmod((2*x.numerator*scale + x.denominator)//(2*x.denominator),
                         scale)
    return f"{whole}.{part:0{digits}d}"


def facets(corr):
    """The four ways to choose a negative term, and their sign reversals."""
    total = sum(corr.values())
    return {(i, j, s): s*(total-2*corr[i, j]) for i, j in PAIRS for s in SIGNS}


def homodyne():
    # At r = log 2 the two vacuum coordinates entering each quadrature
    # have variance 1/2. The momentum block uses the opposite sign.
    c, s = Q(5, 4), Q(3, 4)
    check(c*c-s*s == 1, "symplectic transformation")
    check(c*c+s*s == Q(17, 8) and 2*c*s == Q(15, 8), "quadrature covariance")
    # Every deterministic pair of local bins on a common sample gives
    # one of these assignments. Mixtures inherit every facet bound.
    for a0, a1, b0, b1 in product(BITS, repeat=4):
        a, b = (a0, a1), (b0, b1)
        corr = {(x, y): SIGNS[a[x]]*SIGNS[b[y]] for x, y in PAIRS}
        check(set(facets(corr).values()) == {-2, 2}, "deterministic bins")
    # Orthogonal sign bins of position and momentum come from disjoint
    # vacuum blocks with independent, unbiased signs. Missed homodyne
    # records report -1, whereas parity failures below report +1.
    p, q = Q(9, 10), Q(4, 5)
    noisy = {}
    for x, y in PAIRS:
        noisy[x, y] = Q(0)
        for a, b in PAIRS:
            mass = sum(Q(1, 4) for u, v in PAIRS if (u, v) == (a, b))
            check(mass == Q(1, 4), "orthogonal quadrature bins")
            noisy_mass = sum(Q(1, 4)*(p*(u == a) + (1-p)*(a == 1))
                             * (q*(v == b) + (1-q)*(b == 1)) for u, v in PAIRS)
            check(noisy_mass == (p/2 if not a else 1-p/2) * (q/2 if not b else 1-q/2),
                  "homodyne erasure fallback")
            noisy[x, y] += SIGNS[a]*SIGNS[b]*noisy_mass
    check(facets(noisy)[1, 1, 1] == Q(1, 25), "orthogonal dropout score")
    print("Homodyne checks passed for 16 local vertices and ideal and noisy orthogonal bins.")

    # At r = log(1+sqrt(2))/2 the settings (0, pi/2) and (-pi/4, pi/4)
    # give standardised correlations +1/2, +1/2, +1/2, -1/2. For each
    # pair separately the law is that of differences of three independent
    # identically distributed continuous Gaussian draws. Only the six
    # equiprobable ranks matter for the signs of those differences.
    ranked = {}
    for x, y in PAIRS:
        counts = dict.fromkeys(PAIRS, 0)
        for u, v, w in permutations(range(3)):
            left, right = u-v, (w-u if x and y else u-w)
            counts[left < 0, right < 0] += 1
        check(sum(counts.values()) == 6, "exhaustive ranks")
        for a, b in PAIRS:
            check(counts[a, b] == (2 if (a ^ b) == (x & y) else 1), "rank cell")
        ranked[x, y] = sum(SIGNS[a]*SIGNS[b]*Q(counts[a, b], 6) for a, b in PAIRS)
        check(ranked[x, y] == SIGNS[x & y]*Q(1, 3), "rank correlation")
    check(facets(ranked)[1, 1, 1] == Q(4, 3), "rank score")
    print("Six Gaussian ranks give all 16 calibrated sign-bin cells and CHSH 4/3.")


def marginal_bounds(k):
    # Bound (31/32)^(k/17) between consecutive multiples of 10^-14.
    scale = 10**14
    lo, hi = 0, scale
    while hi-lo > 1:
        mid = (lo+hi)//2
        if Q(mid, scale)**17 <= BASE**k:
            lo = mid
        else:
            hi = mid
    check(Q(lo, scale)**17 <= BASE**k < Q(hi, scale)**17, "fractional power")
    return tuple(Q(8*n, 17*scale) for n in (lo, hi))


def layout():
    # In units of sqrt(log(32/31)/2), the four displacement centres
    # are -1, 3 on the left and 1, -3 on the right. Thus w=4 log(32/31).
    A, B = Q(17, 8), Q(15, 8)
    check(A*A-B*B == 1, "Gaussian determinant")
    centres = (-1, 3)
    powers = {}
    for x, y in PAIRS:
        a, b = centres[x], -centres[y]
        exponent = (A*(a*a+b*b)-2*B*a*b)/2
        check(exponent == ((4, 5), (5, 36))[x][y], "joint kernel")
        powers[x, y] = BASE**int(exponent)
        # Apply equal and opposite rotations in phase space. Each
        # coordinate is still in units of sqrt(log(32/31)/2).
        ax, ap, bx, bp = 3*a*Q(1, 5), 4*a*Q(1, 5), 3*b*Q(1, 5), -4*b*Q(1, 5)
        check(ax**2+ap**2 == a*a and bx**2+bp**2 == b*b, "rotated marginal radii")
        position = A*(ax**2+bx**2)-2*B*ax*bx
        momentum = A*(ap**2+bp**2)+2*B*ap*bp
        check((position+momentum)/2 == exponent, "rotated joint kernel")
    for x in BITS:
        check(centres[x]**2/(2*A) == Q((4, 36)[x], 17), "one-arm kernel")
    print("Opposite 3-4-5 rotations preserve all 16 displaced-parity cells.")
    return powers


def read(keep, latent, observed):
    # A failed readout of the whole parity record reports even (+1).
    return keep*(latent == observed) + (1-keep)*(observed == 0)


def cells(m, joint, p, q):
    corr = {}
    game = Q(0)
    for x, y in PAIRS:
        raw = {(i, j): (1 + SIGNS[i]*m[x] + SIGNS[j]*m[y]
                         + SIGNS[i]*SIGNS[j]*joint[x, y])/4 for i, j in PAIRS}
        check(min(raw.values()) >= 0 and sum(raw.values()) == 1, "Born cells")
        left, right = 1-p+p*m[x], 1-q+q*m[y]
        target = (p*q*joint[x, y] + p*(1-q)*m[x] + (1-p)*q*m[y] + (1-p)*(1-q))
        observed = {}
        for a, b in PAIRS:
            prob = sum(raw[i, j]*read(p, i, a)*read(q, j, b) for i, j in PAIRS)
            expected = (1 + SIGNS[a]*left + SIGNS[b]*right + SIGNS[a]*SIGNS[b]*target)/4
            check(prob == expected and prob >= 0, "recorded cell")
            observed[a, b] = prob
            if (a ^ b) == (x & y):
                game += prob/4
        check(sum(observed.values()) == 1, "all trials")
        corr[x, y] = sum(SIGNS[a]*SIGNS[b]*observed[a, b] for a, b in PAIRS)
        check(corr[x, y] == target, "correlation")
    scores = facets(corr)
    check(game == Q(1, 2) + scores[1, 1, 1]/8, "game identity")
    return scores, game


def parity():
    # An explicit small-displacement witness at either sign of
    # r = log(2)/2 via exp(-u) >= 1-u and exp(-u) <= 1/(1+u).
    A, B, t = Q(5, 4), Q(3, 4), Q(1, 10)
    check(0 < t < B/(2*A*(A+B)), "small-displacement window")
    bound = 1+2*(1-A*t)-1/(1+2*(A+B)*t)
    check(bound == Q(57, 28) and bound > 2, "small-displacement violation")
    joint = layout()
    # Cells, scores and the game are affine in the inner and outer
    # marginals. Checking the four corners bounds the whole rectangle.
    corners = tuple(product(marginal_bounds(4), marginal_bounds(36)))
    for name, p, q, violates in (
        ("Ideal", ONE, ONE, True),
        ("Unequal readouts", Q(99, 100), Q(199, 200), True),
        ("Two-thirds retention", Q(2, 3), Q(2, 3), False),
    ):
        results = [cells(m, joint, p, q) for m in corners]
        for scores, game in results:
            if violates:
                check(scores[1, 1, 1] > 2 and game >= FLOOR, "violation and win floor")
            else:
                check(max(scores.values()) <= 2, "all eight local facets")
            if name == "Ideal":
                check(scores[1, 1, 1] == BASE**4+2*BASE**5-BASE**36 >= Q("2.26829"), "finite layout")
        displayed = {(decimal(scores[1, 1, 1]), decimal(game)) for scores, game in results}
        check(len(displayed) == 1, "verified rounding")
        score, game = displayed.pop()
        print(f"{name} passed 16 parity cells. CHSH {score}, uniform win probability {game}.")
    # Same value of w at r = 0. The vacuum joint kernel factorises.
    vacuum = (BASE**2, BASE**18)
    vacuum_joint = {(x, y): vacuum[x]*vacuum[y] for x, y in PAIRS}
    vacuum_scores, _ = cells(vacuum, vacuum_joint, ONE, ONE)
    check(max(vacuum_scores.values()) <= 2, "vacuum is local")
    centred_scores, _ = cells((Q(8, 17),)*2, dict.fromkeys(PAIRS, ONE), ONE, ONE)
    check(max(centred_scores.values()) == 2, "zero displacements")
    print("Vacuum and zero-displacement controls passed all eight facets.")


def limit():
    # exp(-w)=3^(-1/8) at the limiting optimum w=log(3)/8.
    # The limiting score 3 exp(-w)-exp(-9w) then equals (8/3) exp(-w).
    lo, hi = Q("2.32449"), Q("2.32450")
    check((3*lo/8)**8 < Q(1, 3) < (3*hi/8)**8, "asymptotic supremum")
    print("The displaced-parity supremum lies strictly between 2.32449 and 2.32450.")


def evidence():
    # Independent retention. The two inner one-station biases are
    # positive. The score minorant is bilinear, so it suffices to
    # test its four corners on this rectangle.
    m = Q(31, 68)
    check(marginal_bounds(4)[0] >= m, "inner bias floor")
    for p, q in product((Q(".99"), ONE), (Q(".995"), ONE)):
        lower = (p*q*Q("2.26829") + 2*m*(p*(1-q)+(1-p)*q)
                 + 2*(1-p)*(1-q))
        check(lower >= Q("2.248"), "assigned score floor")
    win = Q(1, 2)+Q("2.248")/8
    check(win-Q(3, 4) == Q(31, 1000), "separation from the local set")
    check(win-Q(3, 500) == FLOOR, "calibration allowance")
    print("The 78.1% floor allows 3/500 total variation before reaching 31/40.")
    stake, n = Q(17, 250), 6939
    rate = FLOOR/(1+stake/4) + (1-FLOOR)/(1-3*stake/4)
    check(rate == Q(964300, 965133), "reciprocal moment")
    a, b = rate.numerator, rate.denominator
    check(400*a**n <= b**n and 400*a**(n-1) > b**(n-1), "fixed-stake cutoff")
    print("At the 31/40 floor, the fixed-stake miss bound first reaches 5% at 6,939 live trials.")


if __name__ == "__main__":
    homodyne()
    parity()
    limit()
    evidence()
