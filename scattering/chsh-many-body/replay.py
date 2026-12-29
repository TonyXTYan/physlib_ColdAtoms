#!/usr/bin/env python3
"""Offline replay of the collective-spin and condensate Bell examples.

Python 3.10+ standard library. Inputs are model parameters. All arithmetic
is exact. Condensate cells and each signed score are affine in cos(pi/4),
so rational endpoints certify the comparisons and displayed decimals.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import comb, isqrt

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
RECORDS = tuple(product(BITS, repeat=4))
SIGN = (1, -1)
FLOOR = Q(31, 40)
DRIFT = Q(23, 500)
VISIBILITY = Q(99, 100)
EFFICIENCY = Q(199, 200)
POPULATIONS = {0: Q(1, 10), 2: Q(9, 20), 10: Q(9, 20)}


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


def analyse(p):
    """Check all cells, both marginal laws and the uniform-settings game."""
    check(set(p) == set(RECORDS) and min(p.values()) >= 0, "outcome table")
    corr = {}
    for x, y in PAIRS:
        check(sum(p[x, y, a, b] for a, b in PAIRS) == 1, "normalisation")
        for bit in BITS:
            check(sum(p[x, y, bit, b]-p[x, 1-y, bit, b] for b in BITS) == 0,
                  "left marginal")
            check(sum(p[x, y, a, bit]-p[1-x, y, a, bit] for a in BITS) == 0,
                  "right marginal")
        corr[x, y] = sum(SIGN[a ^ b]*p[x, y, a, b] for a, b in PAIRS)
    facets = {(x, y, s): s*(sum(corr.values())-2*corr[x, y])
              for x, y in PAIRS for s in SIGN}
    win = sum(p[x, y, a, b] for x, y, a, b in RECORDS if a ^ b == x & y)/4
    check(win == Q(1, 2)+facets[1, 1, 1]/8, "uniform game")
    return corr, facets, win


def ten_spins():
    # The amplitudes are per string, with a common denominator sqrt(2688).
    amp = {z: {4: 1, 5: 3, 6: 1}.get(sum(z), 0) for z in product(BITS, repeat=10)}
    norm = sum(a*a for a in amp.values())
    check(len(amp) == 1024 and norm == 2688, "ten-spin norm")
    target = ((43, 27, 27, 5), (27, 53, 53, 27),
              (27, 53, 53, 27), (5, 27, 27, 43))
    ordered = list(permutations(range(10), 2))
    check(len(ordered) == 90, "ordered pairs")
    for i, j in ordered:
        # Group strings by all other eight bits to perform the partial trace.
        rest = {}
        for z, a in amp.items():
            key = tuple(b for k, b in enumerate(z) if k not in (i, j))
            rest.setdefault(key, {})[z[i], z[j]] = a
        rho = {(u, v): Q(sum(row[u]*row[v] for row in rest.values()), norm)
               for u, v in product(PAIRS, repeat=2)}
        check(all(rho[u, v] == Q(target[k][l], 192)
                  for k, u in enumerate(PAIRS) for l, v in enumerate(PAIRS)),
              "two-spin marginal")

    def moment(ops):
        # Pauli actions are bit flips with phases i^r.
        real, imag = Q(0), Q(0)
        for u in PAIRS:
            v = tuple(bit ^ (op in "XY") for bit, op in zip(u, ops))
            r = sum((op == "Y")+2*bit*(op in "YZ") for bit, op in zip(u, ops))
            real += (1, 0, -1, 0)[r % 4]*rho[u, v]
            imag += (0, 1, 0, -1)[r % 4]*rho[u, v]
        check(imag == 0, "Hermitian expectation")
        return real

    m = {a+b: moment(a+b) for a, b in product("IXYZ", repeat=2)}
    expected = {"II": 1, "XI": Q(9, 16), "IX": Q(9, 16),
                "XX": Q(29, 48), "YY": Q(1, 2), "ZZ": Q(-5, 48)}
    check(all(value == expected.get(op, 0) for op, value in m.items()), "Pauli moments")
    check(10*m["XI"] == Q(45, 8) and 10+90*m["ZZ"] == Q(5, 8), "collective moments")
    check(m["XX"]**2+m["YY"]**2 < 1, "two largest squared singular values")
    print("All 90 ordered marginals agree. X sum 45/8, squared Z sum 5/8.")
    return m


def tura(n, s0, s00, s01, s11):
    return 2*n-2*s0+Q(s00+s11, 2)-s01


def local_plans():
    # Permuting the ten particles leaves every sum unchanged.
    scores = []
    for plan in combinations_with_replacement(PAIRS, 10):
        def pairs(x, y):
            return sum(SIGN[u[x] ^ v[y]] for u, v in permutations(plan, 2))
        s0 = sum(SIGN[u[0]] for u in plan)
        scores.append(tura(10, s0, pairs(0, 0), pairs(0, 1), pairs(1, 1)))
    check(len(scores) == 286 and min(scores) == 0, "particle-local minimum")

    # One laboratory controls particles 0 and 1 jointly, the other particle 2.
    def jointly(x, y):
        total = 0
        for i, j in permutations(range(3), 2):
            settings = [0, 0, 0]
            settings[i], settings[j] = x, y
            out = (0, settings[0] & settings[1], 0)
            total += SIGN[out[i] ^ out[j]]
        return total
    check(tura(3, 3, jointly(0, 0), jointly(0, 1), jointly(1, 1)) == -2,
          "two-laboratory counterexample")
    print("The 286 plan multiplicities give minimum 0. Joint laboratory control gives -2.")


def spin_score(table):
    corr, facets, _ = analyse(table)
    check(max(facets.values()) <= 2, "pair CHSH facets")
    first = sum(SIGN[a]*table[0, 0, a, b] for a, b in PAIRS)
    return tura(10, 10*first, 90*corr[0, 0], 90*corr[0, 1], 90*corr[1, 1])


def spin_evidence(table, score):
    mean, reciprocal = Q(0), Q(0)
    stake = Q(1, 4200)
    for (x, y, a, b), p in table.items():
        u, v = SIGN[a], SIGN[b]
        cost = (-80*u+180*u*v, -360*u*v, 0, 180*u*v)[2*x+y]
        payoff = Q(-20-cost, 420)
        check(abs(payoff) <= 1, "bounded collective payoff")
        mean += p*payoff/4
        reciprocal += p/4/(1+stake*payoff)
    check(score <= Q(-1, 5) and mean == -score/420, "payoff mean")
    rate, block = 1-stake**2, 4200**2
    check(reciprocal <= rate, "collective reciprocal moment")
    # By Bernoulli, (1+stake²)^block >= 1+block*stake² = 2.
    check(rate*(1+stake**2) <= 1 and 1+block*stake**2 == 2, "block bound")
    check(Q(20, 2**9) <= Q(1, 20) and 9*block == 158760000, "collective budget")


def spin_erasure(table, v):
    """Independent readout flags. Each missed or ambiguous result becomes +1."""
    for p in (Q(1), Q(9999, 10000), Q(9, 10)):
        weights = (1-p, p)
        assigned = dict.fromkeys(RECORDS, Q(0))
        for (x, y, i, j), prob in table.items():
            for left, right in PAIRS:
                # The two flags are independent of settings and latent outcomes.
                a, b = i if left else 0, j if right else 0
                assigned[x, y, a, b] += prob*weights[left]*weights[right]
        for x, y, a, b in RECORDS:
            both = p*p*table[x, y, a, b]
            only_left = p*(1-p)*(b == 0)*sum(table[x, y, a, j] for j in BITS)
            only_right = p*(1-p)*(a == 0)*sum(table[x, y, i, b] for i in BITS)
            neither = (1-p)**2*(a == b == 0)
            check(assigned[x, y, a, b] == both+only_left+only_right+neither,
                  "assigned spin cell")
        score = spin_score(assigned)
        check(score == p*(20-v*(54+273*p)/16), "erasure score")
        if p == 1:
            check(assigned == table and score == Q(-373, 1600), "ideal spin readout")
        elif p == Q(9999, 10000):
            check(Q(-373, 1600) < score < Q(-1, 5), "assigned spin margin")
            spin_evidence(assigned, score)
        else:
            check(score >= 0, "no collective detection at 90% retention")
        print(f"At 99% visibility and spin retention {p}, assigned score {score}.")
    print("At full and 99.99% retention the collective bound suffices by 158,760,000 trials.")


def collective():
    m = ten_spins()
    local_plans()
    c, s2 = Q(3, 10), Q(91, 100)
    check(c*c+s2 == 1, "unit axes")
    check(c == (10*m["XI"])/(2*(10-(10+90*m["ZZ"]))), "optimal common X component")
    for v, expected in ((Q(1), Q(-7, 16)), (Q(99, 100), Q(-373, 1600)),
                        (Q(97, 100), Q(281, 1600)), (Q(320, 327), Q(0))):
        # Axes cX ± sZ. The checked vanishing moments remove all terms linear in s.
        table = {}
        for x, y, a, b in RECORDS:
            corr = c*c*m["XX"]+SIGN[x ^ y]*s2*m["ZZ"]
            table[x, y, a, b] = (1+v*(SIGN[a]*c*m["XI"]+SIGN[b]*c*m["IX"]
                                       +SIGN[a ^ b]*corr))/4
        score = spin_score(table)
        check(score == expected == 20-Q(327, 16)*v, "collective score")
        print(f"Visibility {v} gave collective score {score} with local pair data.")
        if v == Q(99, 100):
            spin_evidence(table, score)
            spin_erasure(table, v)


def selection():
    # Alice's count is t+1. Bob has one atom. The shared bit f sets the signs.
    def cells(keep):
        out = dict.fromkeys(RECORDS, Q(0))
        for x, y in PAIRS:
            labels = PAIRS if keep is None else [(t, f) for t, f in PAIRS if keep(x, t+1)]
            check(len(labels) == (4 if keep is None else 2), "selection weight")
            for t, f in labels:
                out[x, y, f, f ^ (t & y)] += Q(1, len(labels))
        return out
    check(max(analyse(cells(None))[1].values()) == 2, "unfiltered local source")
    for t in BITS:
        check(max(analyse(cells(lambda x, n: n == t+1))[1].values()) == 2,
              "pre-choice filter")
    selected = cells(lambda x, n: n == x+1)
    check(all(selected[x, y, a, b] == Q((a ^ b) == (x & y), 2)
              for x, y, a, b in RECORDS), "PR cells")
    check(analyse(selected)[1][1, 1, 1] == 4, "postselection")
    print("Each fixed count filter is local. Switching it with Alice's setting gives CHSH 4.")


def readout(k, eff):
    """Count the surviving bright atoms, assigning every miss to +1."""
    p = [Q(0), Q(0)]
    for r in range(k+1):
        p[r % 2] += comb(k, r)*eff**r*(1-eff)**(k-r)
    check(sum(p) == 1 and p[0]-p[1] == (1-2*eff)**k, "parity readout")
    return p


def sector(n, eff, v, root, scale=1):
    # The four accumulated angles are (-1,1,1,3)*scale in units of pi/4.
    weights = [Q(comb(n, k), 2**n) for k in range(n+1)]
    check(sum(weights) == 1, "binomial weights")
    response = [readout(k, eff) for k in range(n+1)]
    terms = tuple(product(range(n+1), repeat=2))
    out = {}
    for x, y in PAIRS:
        phase = ((2*x+2*y-1)*scale) % 8
        fringe = v*root*{1: 1, 3: -1, 5: -1, 7: 1}[phase] if n else Q(0)
        raw = {(k, l): weights[k]*weights[l]*(1+SIGN[(k+l) % 2]*fringe)
               for k, l in terms}
        check(min(raw.values()) >= 0 and sum(raw.values()) == 1, "all count pairs")
        bias = (1-eff)**n
        target = bias**2+(eff**(2*n)*fringe if n else 0)
        for a, b in PAIRS:
            p = sum(raw[k, l]*response[k][a]*response[l][b] for k, l in terms)
            predicted = (1+(SIGN[a]+SIGN[b])*bias+SIGN[a ^ b]*target)/4
            check(p == predicted, "recorded parity probability")
            out[x, y, a, b] = p
    _, facets, _ = analyse(out)
    if scale == 1:
        expected = 2*(1-eff)**(2*n)+(4*root*v*eff**(2*n) if n else 0)
        check(facets[1, 1, 1] == expected, "tuned sector score")
    return out


def vacuum():
    # Polarised clouds with one or both sites empty, before detector loss.
    def single(n, a):
        return sum(Q(comb(n, k), 2**n) for k in range(a, n+1, 2))
    for n, m in ((0, 0), (0, 2), (10, 0)):
        table = {(x, y, a, b): single(n, a)*single(m, b) for x, y, a, b in RECORDS}
        expected = 2 if n == m == 0 else 0
        check(max(analyse(table)[1].values()) == expected, "empty-site sectors")


def condensates():
    selection()
    vacuum()
    check(sum(POPULATIONS.values()) == 1, "source weights")
    scale = 10**14
    k = isqrt(scale**2//2)
    lo, hi = Q(k, scale), Q(k+1, scale)
    check(2*lo**2 <= 1 < 2*hi**2, "cos(pi/4) enclosure")
    displayed = {eff: set() for eff in (EFFICIENCY, Q(9, 10))}
    for root in (lo, hi):
        two = sector(2, Q(1), Q(1), root)
        ten = sector(10, Q(1), Q(1), root)
        fixed = sector(10, Q(1), Q(1), root, 5)
        check(all((two[z]+fixed[z])/2 == Q(1, 4) for z in RECORDS), "cancellation")
        check(two == ten and analyse(ten)[1][1, 1, 1] == 4*root, "feed-forward")
        for eff in displayed:
            sectors = {n: sector(n, eff, VISIBILITY, root) for n in POPULATIONS}
            check(all(sectors[0][x, y, a, b] == (a == b == 0)
                      for x, y, a, b in RECORDS), "vacuum records")
            table = {z: sum(w*sectors[n][z] for n, w in POPULATIONS.items())
                     for z in RECORDS}
            _, facets, win = analyse(table)
            score = facets[1, 1, 1]
            if eff == EFFICIENCY:
                check(score >= Q(321, 125) and win-DRIFT >= FLOOR, "drift budget")
            else:
                check(max(facets.values()) <= 2, "lower efficiency control")
            displayed[eff].add((decimal(score), decimal(win)))
    print("Equal two- and ten-atom sectors give uniform noise at the two-atom angles.")
    print("Local count tuning recovers the ideal CHSH score 2 sqrt(2).")
    for eff, values in displayed.items():
        check(len(values) == 1, "certified rounding")
        score, win = values.pop()
        print(f"Efficiency {eff} with vacuum gave CHSH {score}, uniform win {win}.")


def evidence():
    stake, threshold, n = Q(17, 250), 20, 6939
    success, failure = 1+stake/4, 1-3*stake/4
    check(success > 1 > failure > 0 and (3*success+failure)/4 == 1, "local stake")
    rate = FLOOR/success+(1-FLOOR)/failure
    check(rate == Q(964300, 965133), "reciprocal moment")
    a, b = rate.numerator, rate.denominator
    check(20*threshold*a**n <= b**n and 20*threshold*a**(n-1) > b**(n-1),
          "first fixed-stake cutoff")
    print("At 199/200 efficiency, per-history record variation up to 23/500 leaves win floor 31/40.")
    print("At that floor, stake 17/250 and threshold 20, the reciprocal miss bound first falls below 5% at 6,939 live trials.")


if __name__ == "__main__":
    collective()
    condensates()
    evidence()
