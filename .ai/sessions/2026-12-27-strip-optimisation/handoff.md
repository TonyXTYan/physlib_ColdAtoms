# Choosing the strips for a long flight · 27 December 2026

## Review order

`formalise/strip-optimisation` follows [ColdAtoms #111](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/111).
See the [preceding handoff](../2026-12-27-observed-fringe/handoff.md) for
the dependency order and calibration assumptions. The pinned libraries
are unchanged. [Proof and generated reference](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/36e898b3b07351d3c0a450a3c2ebd09406826d24).
Review and regenerate the reference in order before merging.

## Results

Here t ≥ 10⁸, 0 < h ≤ 0.3 radians, and M is the radius of a consecutive
symmetric range of full turns. The full shear width of each strip is
4h/t, the transverse widths are 0.02, and the largest allowed difference
between the first two total momentum components is 0.004h/t. The other
two components have magnitude at most 2 × 10⁻⁵. The outer-edge constraint
is equivalent to 2πM + h ≤ t/320000. The first-input volume must be at
least 10⁻¹¹ for the following probability estimates.

| Design | t | h | Strips | Joint floor | S − 2 above | Sufficient pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Baseline, same analysis | 10⁹ | .01 | 901 | 4.036 × 10⁻¹⁰ | 2.963 × 10⁻¹¹ | 261,341,506,033,995 |
| Shortest test, rounded | 100,580,316 | .154221775 | 101 | 6.937 × 10⁻⁹ | 3.9515 × 10⁻¹⁰ | 26,623,955,333,661 |
| Largest excess, rounded | 100,599,986 | .215688279 | 101 | 9.701 × 10⁻⁹ | 4.4033 × 10⁻¹⁰ | 31,411,383,402,883 |
| Widest shear | 10⁸ | .3 | 99 | 1.33 × 10⁻⁸ | 3.3397 × 10⁻¹⁰ | 81,374,827,807,425 |

The exact minimum under the long-flight count rule is 26,623,955,302,657.
The rounded design permits more than 153 times the baseline shear.
No bound on production time or optimality among other tests follows.

The relative packet is within 10⁻⁹ in L² of the common correlated shell.
One distinguishable pair, unit masses and radius, ℏ = 1, independent
85% detection, fixed drive and phase error per arm, square pulses, full
ladders and no further interaction or emission. All nine outcomes count.
Choose one design and fixed count before independent identically
distributed trials with independent uniform settings. The test controls
each error at 5% under the corresponding hypothesis.

## Proof map

- [StripDesign](../../../PhyslibColdAtoms/Scattering/StripDesign.lean)
  and [DesignOverlap](../../../PhyslibColdAtoms/Scattering/DesignOverlap.lean)
  give the geometry. [DesignSource](../../../PhyslibColdAtoms/Scattering/DesignSource.lean)
  constructs a full-dimensional uniform law. The earlier filter and
  source are recovered exactly.
- [StripResidual](../../../PhyslibColdAtoms/Scattering/StripResidual.lean)
  uses the volume of narrower strips to integrate squared phase error,
  giving h²/3 in place of h². [DesignBudget](../../../PhyslibColdAtoms/Scattering/DesignBudget.lean)
  uses the larger radial weight on the actual strips.
- [StripPacking](../../../PhyslibColdAtoms/Scattering/StripPacking.lean)
  reduces time and count to 101 strips for coverage, or 99 strips at
  the earliest flight for greater shear tolerance.
  [OptimalStrips](../../../PhyslibColdAtoms/Scattering/OptimalStrips.lean)
  brackets both roots and proves uniqueness.
- [DesignBell](../../../PhyslibColdAtoms/Scattering/DesignBell.lean)
  and [StripBenchmarks](../../../PhyslibColdAtoms/Scattering/StripBenchmarks.lean)
  connect joint admission, excess and fixed counts on the same law.

## Checks

- Build completed successfully (9315 jobs).
- `checked 9706 declarations; standard axioms only: true`
- Regenerated 400 reference pages and checked 11,682 links with zero faults.
- [Numerical companion](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/3bb80f456ac6cdb2dc0e7cdc86c787513bfd2a6b/scattering/strip-optimisation) on the separate asset history.
  A clean extraction replayed all six calculations and all 24 detector
  tables byte for byte. The Lean examples check both calibration limits.
  Nominal estimates use a finite ladder and the outgoing reference.

## Next comparison

For earlier flights, the global settling allowance used here can
overestimate the error inside a strip. Use rotated disjoint copies of
the admitted region to localise the radial part of that error and keep
the full preparation allowance for nonradial perturbations.
