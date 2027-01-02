# Optimising the Bragg flight and filter · 27 December 2026

## Review order

`formalise/short-flight` follows [ColdAtoms #113](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/113).
The [preceding handoff](../2026-12-27-strip-optimisation/handoff.md)
covers the long-flight optimum. The dependency pins are unchanged.
Review and regenerate the reference one branch at a time.

[Proof and generated reference](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/a36ae02312c5c29dc0cdfb9861d8468b7f96e4ad) · [Numerical companion and replay archive](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/11ee9f4aa40eb1a7426f153c9e3916e55b459237/scattering/short-flight)

## Recommended design

Use one strip at time 8208.8 and phase half-width 0.0256525 radians.
The physical shear width is 1/80000 and both transverse widths are 0.02.
At least 1.39905632268226 × 10⁻⁷ of the incident pairs pass both filters.
The allowed total momentum satisfies |P₀−P₁| ≤ 1.25 × 10⁻⁸ and
|P₁|, |P₂| ≤ 2 × 10⁻⁵. The shear limit is 312,500 times that of
the 901-strip experiment. The uniform source fills this box and has
positive variance in every nonzero direction.

| Theorem | Flight time | S − 2 at least | Sufficient pairs | Exact multiplier |
| --- | ---: | ---: | ---: | ---: |
| `tuned_run` | 8208.8 | 1.009146848663 × 10⁻⁸ | 782,312,311,036 | .012160087500999 |
| `signal_run` | 8616.8931632 | 1.009237742745 × 10⁻⁸ | 782,454,025,667 | .0121567901546465 |
| `short_run` | 8000 | 1.007304458225 × 10⁻⁸ | 784,865,843,860 | 72079031/5936000000 |
| `interval_run` | [7500, 10000] | 1.0 × 10⁻⁸ | 800,000,000,000 | .01205 |
| `short_separate` | 8000 | 8.01 × 10⁻⁹ | 1,400,000,000,000 | .00857 |

All five rows use the same physical filter. The interval row allows
an unknown constant time over the run. Each arm shares one calibration
across phase settings except in the last row, which allows a different
fixed calibration for each setting.

Use a distinguishable pair of unit masses, unit hard sphere, ℏ = 1,
the common correlated relative shell within 10⁻⁹ in L² and any
setting-independent source supported in the box. Coherent local filters,
full-ladder square pulses, no further interactions or emission,
independent 85% detection. The phases are 0 and π/2 on one side and
3π/4 and 5π/4 on the other. Rejections and misses score +1. Choose
one test and count in advance. Independent identically distributed
records and independent fair settings are assumed on both hypotheses.
Each testing error is at most 5% against the local hidden-variable null.

## Proof map

1. [StripLimits](../../../PhyslibColdAtoms/Scattering/StripLimits.lean)
   puts the coverage of three or more strips below or at 15%.
   [ShellLocalisation](../../../PhyslibColdAtoms/Scattering/ShellLocalisation.lean)
   uses 50,000 disjoint rotations. Only the radial error is divided.
   [StripSettling](../../../PhyslibColdAtoms/Scattering/StripSettling.lean)
   retains the full preparation error.
2. [ShortOptimum](../../../PhyslibColdAtoms/Scattering/ShortOptimum.lean)
   proves that the rounded rule has a unique optimum at time 8000.
   [FlightInterval](../../../PhyslibColdAtoms/Scattering/FlightInterval.lean)
   keeps the filter and test fixed over an interval.
3. [YoungBounds](../../../PhyslibColdAtoms/Scattering/YoungBounds.lean)
   permits independent choices of three weight parameters and one
   scan parameter. [ScorePlanes](../../../PhyslibColdAtoms/Scattering/ScorePlanes.lean)
   and [SharpPenalty](../../../PhyslibColdAtoms/Scattering/SharpPenalty.lean)
   turn the two comparisons into polynomial inequalities.
   [StripSensitivity](../../../PhyslibColdAtoms/Scattering/StripSensitivity.lean)
   rules out one fewer trial. Multi-strip designs need over 4.79 trillion
   pairs by this rule.
4. [TunedBell](../../../PhyslibColdAtoms/Scattering/TunedBell.lean)
   applies the coefficients to the moving-source records.
   [TunedRun](../../../PhyslibColdAtoms/Scattering/TunedRun.lean)
   attains the least integer across the three rules and brackets the
   best guaranteed excess under retuning to within 10⁻²⁰.

These are extrema of sufficient estimates. There is no fundamental
sample-size or duration claim. The independent interval check brackets
the continuous optimum near 8208.8027845. The shorter decimal 8208.8
already realises the least integer. The long-flight minimum in #113
is about 34 times as many pairs.

## Verification

- `lake build` completed 9,345 jobs.
- `checked 9861 declarations; standard axioms only: true`
- Regenerated 415 reference pages and checked 11,953 links with zero faults.
- Lean consumers check both opposite source corners, an excluded point,
  both calibration limits, the timing endpoints and a concrete local null.
- A clean archive replay reproduced the plot and tables byte for byte.
  It covers 14 geometries and 56 nine-cell tables. The nominal twelve-rung
  and finite-time calculations are independent of the proofs.

## Next comparison

The numerical radial calculation suggests that the squared error of
the nominal shell decays faster than the inverse-cubic allowance used
here. To compare earlier flights, exploit the cubic zeros at the two
band edges. Keep the absolute preparation allowance unchanged and
distinguish any improved sufficient rule from the three compared here.
