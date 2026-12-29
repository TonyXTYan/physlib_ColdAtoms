#!/usr/bin/env python3
"""Offline replay of CHSH with local particle-number superselection.

Python 3.10+ standard library only. All inputs are model parameters. Each
cell is affine in the reciprocal square root used for Bob's tilt. Rational
endpoints therefore certify the comparisons and displayed decimals.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
SIGN = (1, -1)
IDEAL = (Q(1), Q(1))
RETENTION = (Q(99, 100), Q(199, 200))
FLOOR = Q(31, 40)
DRIFT = Q(3, 500)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def decimal(x, digits=7):
    """Round a nonnegative rational to the nearest decimal."""
    check(x >= 0, "negative display value")
    scale = 10**digits
    whole, part = divmod((2*x.numerator*scale+x.denominator)//(2*x.denominator),
                         scale)
    return f"{whole}.{part:0{digits}d}"


def facets(corr):
    total = sum(corr.values())
    return {(x, y, s): s*(total-2*corr[x, y]) for x, y in PAIRS for s in SIGN}


def noon():
    # The two amplitudes have opposite signs. Both survive on the
    # diagonal, but neither cross term preserves both local numbers.
    for n in (1, 3, 9):
        occ = ((0, n), (n, 0))
        check(all(sum(u) == n for u in occ), "fixed total")
        dephased = {(i, j): Q(SIGN[i]*SIGN[j], 2)*(occ[i] == occ[j])
                    for i, j in PAIRS}
        check(dephased == {(i, j): Q(i == j, 2) for i, j in PAIRS}, "NOON mixture")
    # Each occupied configuration can have its own four local answers.
    # Stochastic diagonal responses are mixtures of these assignments.
    vertices = []
    for a0, a1, b0, b1 in product(BITS, repeat=4):
        left, right = (a0, a1), (b0, b1)
        vertices.append({(x, y): SIGN[left[x]]*SIGN[right[y]] for x, y in PAIRS})
    scores = [max(facets({k: Q(u[k]+v[k], 2) for k in PAIRS}).values())
              for u, v in product(vertices, repeat=2)]
    check(len(scores) == 256 and max(scores) == 2, "NOON local bound")
    print("NOON without a reference passed all eight facets for 256 assignments, maximum 2.")


def slip(a, b):
    """Mean relative sign for independent local pi slips."""
    gain = sum((1-a, a)[i]*(1-b, b)[j]*SIGN[i ^ j] for i, j in PAIRS)
    check(gain == (1-2*a)*(1-2*b), "phase slips")
    return gain


def copies(p, shared=True, gain=Q(1)):
    # Alice's bits describe the two copies. Bob's bits are their
    # complements. Inside the one-each sector, label the two alternatives
    # in matching order at the stations. Equal weights there mean the
    # off-diagonal amplitude product equals the diagonal probability.
    weights = {u: (1-p, p)[u[0]]*(1-p, p)[u[1]] for u in PAIRS}
    check(sum(weights.values()) == 1, "copy weights")
    outside = sum(w for u, w in weights.items() if sum(u) != 1)
    rho = dict.fromkeys(PAIRS, Q(0))
    for u, v in product(PAIRS, repeat=2):
        if sum(u) != 1 or sum(v) != 1:
            continue
        check(weights[u] == weights[v], "equal middle amplitudes")
        if shared or u == v:
            rho[u[0], v[0]] += weights[u]*(1 if u == v else gain)
    check(1-outside == 2*p*(1-p), "middle-sector probability")
    return outside, rho


def reference(n, m, shared=True, gain=Q(1)):
    # A signal with occupations (i,1-i) and uniform local reference
    # amplitudes at levels 0..n and 0..m. Group terms by the two local
    # total numbers before tracing the reference. Unpaired edge states
    # use the corresponding diagonal effect and are always counted.
    sectors = {}
    for i, k, l in product(BITS, range(n+1), range(m+1)):
        sectors.setdefault((i+k, 1-i+l), []).append((i, k, l))
    size = 2*(n+1)*(m+1)
    check(sum(map(len, sectors.values())) == size, "reference normalisation")
    check(sum(len(s) == 2 for s in sectors.values()) == n*m, "paired sectors")
    check(sum(len(s) == 1 for s in sectors.values()) == 2*(n+m+1), "unpaired edges")
    rho = dict.fromkeys(PAIRS, Q(0))
    for sector in sectors.values():
        for (i, k, l), (j, r, s) in product(sector, repeat=2):
            # A common phase average preserves equal total reference
            # occupation. Independent phases require both labels equal.
            survives = k+l == r+s if shared else (k, l) == (r, s)
            if survives:
                rho[i, j] += Q(1, size)*(1 if i == j else gain)
    contrast = Q(n, n+1)*Q(m, m+1)*gain if shared else Q(0)
    check(rho[0, 1]+rho[1, 0] == contrast, "adjacent-level coherence")
    return Q(0), rho


def tilt_bounds(t):
    """Enclose 1/sqrt(1+t^2) by integer square root and verify by squaring."""
    d, scale = 1+t*t, 10**14
    k = isqrt(scale**2*d.denominator//d.numerator)
    lo, hi = Q(k, scale), Q(k+1, scale)
    check(d*lo*lo <= 1 < d*hi*hi, "tilt enclosure")
    return (lo,) if d*lo*lo == 1 else (lo, hi)


def effect(z, x, answer, i, j):
    """Matrix element of (I + sign(answer)*(z Z + x X))/2."""
    return Q((i == j) + SIGN[answer]*(SIGN[i]*z if i == j else x), 2)


def read(keep, latent, recorded):
    # A missed or ambiguous local record gives bit 0 (+1).
    return keep*(recorded == latent) + (1-keep)*(recorded == 0)


def cells(state, v, t, r, p, q):
    outside, rho = state
    w = 1-outside
    check(rho[0, 0] == rho[1, 1] == w/2, "logical populations")
    check(rho[0, 1] == rho[1, 0] == w*v/2, "logical coherence")
    corr, win = {}, Q(0)
    for x, y in PAIRS:
        az, ax = 1-x, x
        bz, bx = r, SIGN[y]*t*r
        raw = {}
        for a, b in PAIRS:
            raw[a, b] = outside*(a == b == 0) + sum(
                rho[i, j]*effect(az, ax, a, j, i)*effect(bz, bx, b, j, i)
                for i, j in PAIRS)
        check(sum(raw.values()) == 1 and min(raw.values()) >= 0, "Born cells")
        ideal_corr = outside + w*(az*bz + v*ax*bx)
        target = (p*q*ideal_corr + (p*(1-q)+(1-p)*q)*outside + (1-p)*(1-q))
        left, right = 1-p*w, 1-q*w
        observed = {}
        for a, b in PAIRS:
            mass = sum(raw[i, j]*read(p, i, a)*read(q, j, b) for i, j in PAIRS)
            predicted = (1+SIGN[a]*left+SIGN[b]*right+SIGN[a ^ b]*target)/4
            check(mass == predicted and mass >= 0, "assigned cell")
            observed[a, b] = mass
            if (a ^ b) == (x & y):
                win += mass/4
        check(sum(observed.values()) == 1, "all records retained")
        corr[x, y] = sum(SIGN[a ^ b]*observed[a, b] for a, b in PAIRS)
        check(corr[x, y] == target, "correlation")
    scores = facets(corr)
    score = scores[1, 1, 1]
    ideal = 2*(outside+w*r*(1+t*v))
    check(score == p*q*ideal + 2*(p*(1-q)+(1-p)*q)*outside + 2*(1-p)*(1-q),
          "assigned CHSH")
    check(win == Q(1, 2)+score/8, "uniform game")
    return scores, win


def replay(name, state, v, retention=IDEAL, *, tilt=None, calibrate=False):
    t = v if tilt is None else tilt
    displayed, bounds = set(), []
    for r in tilt_bounds(t):
        scores, win = cells(state, v, t, r, *retention)
        score = scores[1, 1, 1]
        if v == 0:
            check(max(scores.values()) <= 2, "dephased local facets")
        else:
            check(score > 2, "violation")
        if calibrate:
            check(score >= Q("2.248") and win-DRIFT >= FLOOR, "conditional drift budget")
        bounds.append(score)
        displayed.add((decimal(score), decimal(win)))
    if retention == IDEAL and t == v:
        # Check the optimised expression independently by squaring.
        edge, _ = state
        lo, hi = min(bounds)-2*edge, max(bounds)-2*edge
        check(0 <= lo and lo**2 <= 4*(1-edge)**2*(1+v*v) <= hi**2, "ideal optimum")
    check(len(displayed) == 1, "certified rounding")
    score, win = displayed.pop()
    print(f"{name} gave CHSH {score}, uniform win probability {win}.")


def scenarios():
    half, one, zero = Q(1, 2), Q(1), Q(0)
    for p in (half, Q(1, 4)):
        name = f"Two copies, p={p}"
        state = copies(p)
        # At p=1/2, w=1/2, so 2*(1-w+w*sqrt(2)) = 1+sqrt(2).
        replay(name, state, one)
        replay(name+" with assigned failures", state, one, RETENTION, calibrate=True)
        replay(name+" independently dephased at the same angles",
               copies(p, shared=False), zero, tilt=one)
    v = Q(81, 100)
    state = reference(9, 9)
    # The optimum at this contrast is 2*sqrt(1+(81/100)^2).
    replay("Shared reference, N=M=9", state, v)
    replay("Shared reference with assigned failures", state, v, RETENTION, calibrate=True)
    replay("Independent references at the same angles", reference(9, 9, False), zero, tilt=v)
    fair = slip(half, zero)
    check(fair == 0, "complete phase randomisation")
    replay("Fair slip on one arm", reference(9, 9, gain=fair), zero)
    check(copies(half, gain=fair) == copies(half, shared=False), "copies with a fair slip")
    check(reference(9, 9, gain=fair) == reference(9, 9, False), "reference with a fair slip")
    gain = slip(Q(1, 100), Q(1, 100))
    check(gain == Q(2401, 2500), "one per cent slips")
    replay("Two copies with 1% slips and failures",
           copies(half, gain=gain), gain, RETENTION, calibrate=True)
    replay("Reference with 1% slips and failures",
           reference(9, 9, gain=gain), v*gain, RETENTION, calibrate=True)
    print("Assigned failures use independent 99% and 99.5% retention with +1 fallback.")
    print("Conditional total variation at most 3/500 leaves a uniform game floor of 31/40.")


def evidence():
    # A conditional local win bound of 3/4 makes the capital a
    # supermartingale. The alternative floor bounds its reciprocal moment.
    stake, threshold, n = Q(17, 250), 20, 6939
    success, failure = 1+stake/4, 1-3*stake/4
    check(success > 1 > failure > 0 and (3*success+failure)/4 == 1, "local stake")
    rate = FLOOR/success+(1-FLOOR)/failure
    check(rate == Q(964300, 965133), "reciprocal moment")
    a, b = rate.numerator, rate.denominator
    check(20*threshold*a**n <= b**n and 20*threshold*a**(n-1) > b**(n-1),
          "first fixed-stake cutoff")
    print("At stake 17/250 and threshold 20 the miss bound first reaches 5% at 6,939 live trials.")


if __name__ == "__main__":
    noon()
    scenarios()
    evidence()
