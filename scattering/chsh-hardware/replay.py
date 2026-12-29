#!/usr/bin/env python3
"""Offline arithmetic for CHSH hardware, with exact rational comparisons.

The physical models and bounds on trigonometric and exponential functions
come from the Lean proofs. The monitoring examples assume fresh uniform
settings, a conditional win floor on every live trial and enough heralds.
No measured data or external packages are required.
"""
from fractions import Fraction as Q
from itertools import product

BITS = (0, 1)
HALF = Q(1, 2)
L, H = Q("1.414213"), Q("1.414214")  # Enclose sqrt(2).


def check(ok, message):
    if not ok:
        raise ValueError(message)


def certify(name, score, floor):
    check(HALF + score / 8 >= floor, name + " game bound")
    print(f"{name} give a win probability of at least {floor} under the stated calibration.")


def ideal_cells():
    # Phases in units of pi/4. Record the coefficient of sqrt(2)/2
    # in the correlation. The marginals are fair for all these cases.
    def cosine(n):
        return {1: 1, 3: -1, 5: -1, 7: 1}[n % 8]

    for x, y, a, b in product(BITS, repeat=4):
        alice, bob = 2*x, 2*y-1
        signs = (
            cosine(alice + bob),          # time bins and equatorial ion spins
            cosine(alice - (-bob)),       # frequency bins, opposite drive phase
            -cosine(alice + 3 + 2*y),     # compensated Rydberg pair at revival
            cosine(alice - (1 - 2*y)),    # fresh transmons in the ZX plane
        )
        parity = (-1)**(a + b)
        check(all(parity*s == (-1)**(a+b+x*y) for s in signs), "ideal cell")
    print("All sixteen ideal conditional probabilities agree.")


def franson():
    # At the optimal phases let r = sqrt(2)/2. Each peak weight and each
    # response of the local simulator is affine in r. Compare coefficients
    # by checking both endpoints, including the extreme r = 1 case.
    for r in (Q(0), Q(1)):
        def pair(x, y, a, b):
            return (1 + (-1)**(a+b+x*y) * r)/4

        selected = raw = Q(0)
        for x, y, a, b in product(BITS, repeat=4):
            # Alice guesses the input using a shared bit g. Bob uses his own
            # setting and the source bits only. k is the relative time tag.
            peaks = {-1: Q(0), 0: Q(0), 1: Q(0)}
            for g, c, t in product(BITS, repeat=3):
                alice = int(a == c) if x == g else HALF
                bob = 2*pair(g, y, c, b)
                k = (t if g == x else 1-t) - t
                peaks[k] += alice * bob / 8
            check(peaks[-1] == peaks[1] == Q(1, 16), "Franson side peaks")
            check(peaks[0] == pair(x, y, a, b)/2, "Franson central peak")
            weight = (-1)**(a+b+x*y)
            selected += weight * peaks[0] / HALF
            raw += weight * sum(peaks.values())
        check(selected == 4*r and raw == 2*r, "Franson scores")
    check(2*L > 2 > H, "Franson threshold")
    print("Local Franson simulation matches the three peaks. The central half")
    print("has score 2 sqrt(2) and the all-trial score is sqrt(2).")


def active_bins():
    # One pair per herald. The designated click wins ties. Use the
    # worst-phase bound from BinBell and cos(x) >= 1 - x^2/2.
    da, db = Q(".0001"), Q(".0002")
    a, b = (1-da)*Q(".97"), (1-db)*Q(".95")
    contrast = a*b*Q(".98")*(1-2*Q(".005"))*(1-2*Q(".008"))
    error = Q(".02") + Q(".03")
    score = 2*(1-2*da-a)*(1-2*db-b) + 2*L*contrast*(1-error**2/2)
    certify("Active time and frequency bins", score, Q(".81"))


def ions():
    # IonBell.robust. Half-area errors eps, delta multiply the fringe
    # by cos(2 eps) cos(delta). The one-phonon branch is retained.
    eps, delta = Q(".05"), Q(".1")
    contrast = (1-(2*eps)**2/2)*(1-delta**2/2)
    bright, dark = Q(".99")*Q(".98"), Q(".99")*Q(".01")
    bias, gain = bright+dark-1, bright-dark
    check((bias, gain) == (Q("-.0199"), Q(".9603")), "ion readout")
    certify("Trapped ions", 2*bias**2 + 2*L*gain**2*contrast, Q(".82"))


def rydberg():
    # B = sqrt(120) in units of the Rabi angular frequency. An odd number of half cycles
    # gives sin^2(11 pi/2) = 1 on the conditional branch.
    check(1+120 == 11**2 and 11 % 2 == 1, "detuned pulse")
    leak = Q(1, 121)
    check(leak/2 == Q(1, 242), "unconditional double excitation")
    v = Q(".9958")
    check(0 < v and v*v <= 1-leak, "visibility lower bound")
    # Independent survival on each arm, shared port reversal before loss.
    p = Q(".98")
    certify("Rydberg atoms", 2*(1-p)**2 + 2*L*p*p*v, Q(".81"))
    # B = sqrt(3) gives exact revival. With 80% survival, selecting
    # survivors hides the fact that the assigned binary table is local.
    p = Q(".8")
    check(1+3 == 2**2 and 2*(1-p)**2 + 2*H*p*p < 2 < 2*L, "loss control")


def transmons():
    # Transmon.Idle.switch_plane. T2 = 2 T1, so c^2 = q for each wire.
    q = Q(".72")
    zz, xx = (1-q)**2 + q*q, q
    check(zz == Q(".5968") < xx, "transmon gains")
    # Each coefficient multiplies sqrt(2)/2 at the original settings.
    fixed = (zz, zz, xx, -xx)
    facets = [sum(s*t for s, t in zip(signs, fixed))
              for signs in product((-1, 1), repeat=4) if abs(sum(signs)) == 2]
    check(len(facets) == 8 and max(facets)**2/2 <= 4, "fixed local")
    check(2*xx == Q("1.44") and 2*xx*L > 2, "equatorial violation")
    print("At survival 0.72 the fixed transmon table is local. Switching")
    print("to the equatorial plane gives score 1.44 sqrt(2).")
    # At t/T1 = t/T2 = log(2), even the largest two squared gains
    # sum to less than one.
    q = c = HALF
    zz, xx = (1-q)**2 + q*q, c*c
    check(xx**2 + max(xx**2, zz**2) < 1, "late control")
    # For the short window exp(-x) >= 1-x bounds survival and coherence.
    g = 1-2*Q(".01")
    q = c = 1-Q(".02")
    zz, xx = g*g*q*q, g*g*c*c  # lower bounds, omitting joint decay
    certify("Transmons inside the window", L*(zz+xx), Q(".825"))


def budget(p, stake, shots, lower):
    # For all stakes b in [0,1), moment(p,b) >= lower when this
    # quadratic in b is nonnegative. Test the discriminant exactly.
    a, d, c = 3*lower/16, Q(1, 4)-p+lower/2, 1-lower
    check(0 < lower < 1 and d*d < 4*a*c, "uniform reciprocal lower bound")
    moment = p/(1+stake/4) + (1-p)/(1-3*stake/4)
    check(0 <= stake < 1 and lower <= moment < 1, "chosen stake")
    check(400*moment**shots <= 1 < 400*lower**(shots-1), "minimal budget")
    print(f"Win floor {p}, stake {stake}, {shots:,} live trials.")


def variation():
    # Isotropic tables at the floor and the robust boundary. Joint mass
    # includes 1/4 for each setting pair. Compare all sixteen records.
    cells = tuple(product(BITS, repeat=4))

    def law(win):
        return tuple((win if (a ^ b) == (x & y) else 1-win)/8
                     for x, y, a, b in cells)

    def rate(p):
        check(min(p) >= 0 and sum(p) == 1, "joint probabilities")
        for x, y, a in product(BITS, repeat=3):
            check(sum(p[cells.index((x, y, a, b))] for b in BITS) == Q(1, 8),
                  "Alice marginal")
            check(sum(p[cells.index((x, y, b, a))] for b in BITS) == Q(1, 8),
                  "Bob marginal")
        return sum(m for (x, y, a, b), m in zip(cells, p) if (a ^ b) == (x & y))

    p = law(Q(".81"))
    for loss in (Q(7, 200), Q(36, 1000)):
        q = law(Q(".81")-loss)
        tv = sum(abs(x-y) for x, y in zip(p, q))/2
        check(rate(p) - rate(q) == tv == loss, "attained variation")
        check((rate(q) >= Q(31, 40)) == (tv <= Q(7, 200)), "drift boundary")
    print("Total variation 7/200 is attained by the shift from 81% to 77.5%.")


def budgets():
    floor, allowance = Q(".81"), Q(7, 200)
    check(floor - allowance == Q(31, 40) == HALF + Q("2.2")/8, "win drift")
    budget(floor, Q(1, 6), 1137, Q(".994742"))
    print("The second monitor allows 7/200 less conditional win probability.")
    budget(floor-allowance, Q(17, 250), 6939, Q(".9991369"))
    print("These minima concern the fixed-stake reciprocal criterion at each")
    print("floor, for one prespecified monitor at threshold 20 and 5% miss bound.")


if __name__ == "__main__":
    check(0 < L and L*L < 2 < H*H, "sqrt(2) enclosure")
    ideal_cells()
    franson()
    active_bins()
    ions()
    rydberg()
    transmons()
    variation()
    budgets()
