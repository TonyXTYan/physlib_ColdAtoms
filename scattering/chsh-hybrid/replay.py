#!/usr/bin/env python3
"""Exact offline checks for atom–photon, remote-spin and repeater CHSH.

All inputs are model parameters. No measured data or packages are needed.
The calendar bound is for one prespecified monitor per example. It assumes
fresh uniform settings, independent attempts at the stated herald rate and a
conditional game floor on every flag. It is not a time-to-success guarantee.
"""
from fractions import Fraction as Q
from itertools import product

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
HALF = Q(1, 2)
IDEAL = (Q(1), Q(0))
FLOOR = Q(".81")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def channel(response, latent, record):
    p = response[latent]  # probability of reporting zero
    return p if record == 0 else 1 - p


def cells(name, raw, left, right, visibility, radicand=HALF, ideal=False):
    # All cells are affine in r = sqrt(radicand). Compare the direct
    # probabilities with the correlation formula at two distinct rational
    # arguments bracketing r. This also bounds the game and tests positivity.
    lo, hi = ((Q(".70710"), Q(".70711")) if radicand == HALF
              else (Q(".70356"), Q(".70357")))
    check(0 < lo and lo**2 < radicand < hi**2, "radical enclosure")
    la, lb = sum(left)-1, sum(right)-1
    gain = (left[0]-left[1])*(right[0]-right[1])
    for r in (lo, hi):
        game = score = Q(0)
        for x, y in PAIRS:
            latent = {(u, v): raw(x, y, u, v, r) for u, v in PAIRS}
            check(min(latent.values()) >= 0 and sum(latent.values()) == 1, name + " source")
            total = Q(0)
            corr = la*lb + gain * (-1)**(x*y) * visibility * r
            for a, b in PAIRS:
                p = sum(w*channel(left, u, a)*channel(right, v, b)
                        for (u, v), w in latent.items())
                expected = (1 + (-1)**a*la + (-1)**b*lb + (-1)**(a+b)*corr)/4
                check(p == expected and p >= 0, name + " cell")
                if ideal:
                    check(radicand == HALF and p == (1 + (-1)**(a+b+x*y)*r)/4,
                          name + " circuit")
                total += p
                if a ^ b == x & y:
                    game += p/4
                score += (-1)**(a+b+x*y)*p
            check(total == 1, name + " recording")
        check(game == HALF + score/8, name + " game identity")
        if visibility == 0:
            check(abs(score) <= 2, name + " local control")
        else:
            check(game >= FLOOR, name + " win floor")
    print(f"{name} passed all 16 cells and the {'local control' if not visibility else '81% floor'}.")


def phase(x, y):
    # Cosine sign at equatorial phases 0, pi/2 and -pi/4, pi/4.
    return {1: 1, 3: -1, 5: -1, 7: 1}[(2*x + 2*y - 1) % 8]


def interface():
    # On the atom count loss as a negative decision. On the photon count
    # port zero whenever it clicks, including a double click.
    atom = (Q(".99")*Q(".98"), Q(".99")*Q(".01"))
    bg, efficiency = Q(".001"), Q(".96")
    photon = (1 - (1-bg)*(1-efficiency), bg)
    for name, p, overlap, ideal in (
        ("Ideal interface", HALF, Q(1), True),
        ("Imbalanced interface", Q(".45"), Q(".99"), False),
        ("Distinct residual modes", Q(".45"), Q(0), False),
    ):
        # r = sqrt(2 p (1-p)) includes the spin and optical angle factor.
        square = 2*p*(1-p)
        if overlap:
            check(4*p*(1-p)*overlap**2 >= (2*Q(".99")-1)**2, "interface fidelity")

        def raw(x, y, u, v, r):
            interference = (-1)**(u+v)*phase(x, y)*overlap*r
            return (p + (1-p) + interference)/4

        cells(name, raw, IDEAL if ideal else atom, IDEAL if ideal else photon,
              overlap, square, ideal)


def remote():
    for name, transport, accidental, mode, ideal in (
        ("Ideal remote spins", Q(1), Q(0), Q(1), True),
        ("Lossy remote spins", Q(".8")*Q(".5"), Q(1, 600), Q(".99"), False),
        ("Distinguishable photons", Q(".8")*Q(".5"), Q(1, 600), Q(0), False),
        ("Only false flags", Q(0), Q(1, 600), Q(1), False),
    ):
        background = (1-transport)*accidental
        success = transport/4 + background
        visibility = mode*transport/(4*success)
        fidelity = (transport*(1+mode)/8 + background/4)/success
        if ideal:
            check(success == Q(1, 4) and fidelity == 1, "perfect herald")
        elif visibility:
            check((success, visibility, fidelity) == (Q(".101"), Q(99, 101), Q(399, 404)),
                  "remote calibration")

        def raw(x, y, u, v, r):
            joint = (1 + (-1)**(u+v)*phase(x, y)*mode*r)/16
            return (transport*joint + background/4)/success

        cells(name, raw, IDEAL if ideal else (Q(".99"), Q(".01")),
              IDEAL if ideal else (Q(".98"), Q(".01")), visibility, ideal=ideal)


def feedforward():
    # Each Bell ket omits its common 1/sqrt(2). Contract three kets,
    # apply the two local corrections, then project onto the fourth.
    def ket(e, i, j):
        return (-1)**(e[1]*i) if i ^ j == e[0] else 0

    for u, v, b in product(PAIRS, repeat=3):
        amplitudes = {}
        for a, c in PAIRS:
            amplitudes[a, c] = (-1)**(b[1]*a)*sum(
                ket(u, a, i)*ket(b, i, j)*ket(v, j, c ^ b[0]) for i, j in PAIRS)
        for e in PAIRS:
            amplitude = sum(ket(e, a, c)*amplitudes[a, c] for a, c in PAIRS)
            target = (u[0] ^ v[0], u[1] ^ v[1])
            check(Q(amplitude, 4)**2 == (Q(1, 4) if e == target else 0), "feedforward")


def repeater():
    feedforward()
    # Use one integer for the two error bits, with phase in the low bit.
    def law(v):
        return tuple((v if i == 0 else 0)+(1-v)/4 for i in range(4))

    def join(a, b):
        return tuple(sum(w*b[i ^ j] for i, w in enumerate(a)) for j in range(4))

    white = law(Q(0))
    tied = tuple(sum(w for i, w in enumerate(white) if i ^ i == j) for j in range(4))
    check(join(white, white) == white and tied == law(Q(1)), "identical white marginals")
    v = Q(".97")
    chain = law(Q(1))
    for n in range(1, 13):
        chain = join(chain, law(v))
        check(chain == law(v**n) and chain[0] == (1+3*v**n)/4, "chain fidelity")
        check((2*v**(2*n) > 1) == (n <= 11), "CHSH cutoff")
        if n == 4:
            design = chain

    for name, state, contrast in (("Ideal repeater", tied, Q(1)),
                                  ("Four noisy links", design, v**4),
                                  ("Independent white links", white, Q(0))):
        def raw(x, y, a, b, r):
            # Use Z when x=0 and X when x=1. Only X changes sign with y.
            return sum(w*(1 + (-1)**(a+b+x*y+((e >> (1-x)) & 1))*r)/4
                       for e, w in enumerate(state))

        cells(name, raw, IDEAL, IDEAL, contrast, ideal=contrast == 1)
    print("The last violating chain has 11 links at visibility 0.97 per link.")


def partial_lock(t):
    # Each hidden source state consists of a mode and a sign. A shared
    # mode occurs with probability t, with independent signs throughout.
    joint = {(i, j): (1-t)/16 + (t/8 if i[0] == j[0] else 0)
             for i, j in product(PAIRS, repeat=2)}
    for i in PAIRS:
        check(sum(joint[i, j] for j in PAIRS) == sum(joint[j, i] for j in PAIRS)
              == Q(1, 4), "source marginals")
    tv = sum(abs(p-Q(1, 16)) for p in joint.values())/2
    v = (1+t)/2
    check(tv == v-HALF, "source dependence")
    scores = [Q(0), Q(0)]
    for x, z in PAIRS:
        table = {(a, b, c): Q(0) for (a, c), b in product(PAIRS, repeat=2)}
        for ((m, p), (n, q)), weight in joint.items():
            a, c = p ^ (m & x), q ^ (n & z)
            for b in PAIRS:
                centre = Q(1, 4) if m != n else HALF * (b[m] == p ^ q)
                table[a, b, c] += weight*centre
        check(min(table.values()) >= 0 and sum(table.values()) == 1, "network law")
        for (a, b, c), w in table.items():
            parity = HALF*((-1)**b[0] + (-1)**(x+z+b[1]))
            check(w == (1+v*(-1)**(a+c)*parity)/16, "network cell")
            scores[0] += (-1)**(a+c+b[0])*w/4
            scores[1] += (-1)**(a+c+x+z+b[1])*w/4
    check(scores == [v/2, v/2] and 2*min(scores) == HALF+tv, "dependence bound")
    if t == Q(".28"):
        check(v == Q(".8")**2 and tv == Q(".14"), "two noisy edges")
    print(f"All 64 network cells agree for visibility {v} and source total variation {tv}.")


def calendar(name, success, n):
    stake = Q(1, 6)
    moment = FLOOR/(1+stake/4) + (1-FLOOR)/(1-3*stake/4)
    rate = 1-success + success*moment
    check(0 < rate == 1-success*Q(23, 4375) < 1, "attempt multiplier")
    # Threshold 20 and miss bound 1/20 require 400 rate^n <= 1.
    a, b = rate.numerator, rate.denominator
    check(400*a**n <= b**n and 400*a**(n-1) > b**(n-1), "minimal attempt count")
    print(f"{name} at success floor {success} takes {n:,} attempts under this bound.")


if __name__ == "__main__":
    interface()
    remote()
    repeater()
    for locking in (Q(0), Q(".28"), Q(1)):
        partial_lock(locking)
    calendar("Always live", Q(1), 1137)
    calendar("Remote spins", Q(".101"), 11281)
    calendar("Repeater with four-tick storage", (1-HALF**4)**4 * Q(".8")**3, 2879)
    calendar("Repeater without storage", HALF**4 * Q(".8")**3, 35613)
