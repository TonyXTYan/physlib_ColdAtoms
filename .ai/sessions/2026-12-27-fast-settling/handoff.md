# Optimising earlier Bragg flights · 27 December 2026

## Review order

`formalise/fast-settling` follows [ColdAtoms #114](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/114).
The [previous handoff](../2026-12-27-short-flight/handoff.md) gives the inverse-cubic
result and the rest of the stack. The library pins are unchanged. Review
and regenerate the reference one branch at a time.

[Proof and generated reference](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/2542c64a4f705ad89534282f4b3388453a714c30) · [Companion and replay archive](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/06f13755d8899a38157dd49b293e8cd7c4bc937d/scattering/fast-settling)

## Recommended design

One centred strip at time **1137.88** with phase half-width **0.003555875** radians
attains **724,811,744,430 incident pairs**. This saves 57,500,566,606 pairs
compared with the tuned inverse-cubic rule and reduces the flight time by
a factor of about 7.21. The full physical shear width remains 1/80000.
Both transverse widths are 0.02. At least 1.40373411654389 × 10⁻⁷ of the
incident pairs pass both local filters.

| Theorem | Time | Width | S − 2 above | Pairs | Multiplier |
| --- | ---: | ---: | ---: | ---: | ---: |
| `rapid_trial` | 1137.88 | full | 1.048660250826 × 10⁻⁸ | 724,811,744,430 | 0.0126302284150598 |
| `rapid_signal` | 1166.16 | full | 1.048664301192 × 10⁻⁸ | 724,817,113,104 | 0.0126300860810854 |
| `jitter_run` | [1000,2000] | full | 1.0458 × 10⁻⁸ | 730,000,000,000 | 0.01259 |
| `jitter_separate` | [1000,2000] | full | 8.205 × 10⁻⁹ | 1,340,000,000,000 | 0.00874 |
| `jitter_tolerant` | [1000,2000] | 96–100% | 1.0039 × 10⁻⁸ | 760,000,000,000 | 0.01259 |
| `jitter_scaled_separate` | [1000,2000] | 96–100% | 7.8768 × 10⁻⁹ | 1,400,000,000,000 | 0.00874 |

The last row is a specialisation in the companion. The physical
width stays fixed. At fraction u of full width take h = tu/320000 and
require |P₀−P₁| ≤ u/80000000, |P₁|, |P₂| ≤ 2 × 10⁻⁵ for the total
momentum. The shear limit 1.2 × 10⁻⁸ suffices throughout the tolerance
range. With a known u in [0.96,1], the time-independent tests need
n × u ≥ 729,500,000,000 for shared calibration and n × u ≥ 1,340,000,000,000
for separate calibration. The time may be fixed or drawn afresh from
any common law on [1000,2000] independently of the source and settings.

Use a distinguishable pair of unit masses, unit sphere and ℏ = 1.
Keep the common correlated relative input within 10⁻⁹ of the shell in L².
The analyser uses coherent local filters and full-ladder square pulses
without further interactions or emission. One fixed calibration per arm
serves phases 0 and π/2 or 3π/4 and 5π/4 respectively. The separate rows
allow a different fixed calibration for each setting. Detection is
independently 85% efficient and misses and rejections score +1. Choose
one count and test before sampling. Independent identically distributed
trials with independent fair settings under each hypothesis give each
error probability at most 5% against the local hidden-variable null.
The time result does not cover correlated drift.

## Proof map

1. [ContourShift](../../../PhyslibColdAtoms/Scattering/ContourShift.lean)
   and [ShellRays](../../../PhyslibColdAtoms/Scattering/ShellRays.lean)
   exploit the cubic zeros at both edges. [RapidDistance](../../../PhyslibColdAtoms/Scattering/RapidDistance.lean)
   and [RapidSettling](../../../PhyslibColdAtoms/Scattering/RapidSettling.lean)
   give squared error at most 1.28 × 10¹²/t⁷ for t > 0 and 8.32 × 10⁹/t⁷
   for t ≥ 1000. [RapidAllowance](../../../PhyslibColdAtoms/Scattering/RapidAllowance.lean)
   localises only the radial error, then adds the entire preparation
   uncertainty in norm. The default allowance of `Tuned` remains cubic.
2. [RapidPlanes](../../../PhyslibColdAtoms/Scattering/RapidPlanes.lean),
   [RapidPenalty](../../../PhyslibColdAtoms/Scattering/RapidPenalty.lean)
   and [RapidOptimum](../../../PhyslibColdAtoms/Scattering/RapidOptimum.lean)
   bound the full family. [RapidRun](../../../PhyslibColdAtoms/Scattering/RapidRun.lean)
   attains the least integer across four sufficient inequalities. The
   comparison covers positive times, h in (0,0.3], and centred symmetric
   turns of radius M with 2πM+h ≤ t/320000. The alternate excess floor
   lies within 1.2 × 10⁻²⁰ of the best under the new rule. These limits
   concern analytic certificates. Neither physical necessity nor a
   production rate follows.
3. [WidthTolerance](../../../PhyslibColdAtoms/Scattering/WidthTolerance.lean)
   preserves the physical selection while varying the time. [MeasuredTime](../../../PhyslibColdAtoms/Scattering/MeasuredTime.lean)
   proves continuity of every cell, [BellMixture](../../../PhyslibColdAtoms/Scattering/BellMixture.lean)
   averages all nine outcomes, and [TimeVariation](../../../PhyslibColdAtoms/Scattering/TimeVariation.lean)
   supplies a concrete uniform law for both the time and source.

## Verification

- `lake build` completed 9,379 jobs.
- `checked 9978 declarations; standard axioms only: true`
- Regenerated 430 reference pages and checked 12,195 links with zero faults.
- The downstream build used all three public libraries at compatible
  revisions. All 9,934 jobs completed. The audit found only standard
  axioms in 2,190 Quantum Mechanics, 831 Quantum Optics, 9,978 Cold Atoms
  and 69 consumer declarations.
- The independent rational enclosure gives a real threshold between
  724811744429.8573313481 and 724811744429.8573313491. A clean archive
  replay reproduced all tables and the figure byte for byte.
- The nominal twelve-rung calculation compares eight times and all 32
  observed tables. It is separate from the analytic bounds. At the
  count optimum it estimates a finite-time change of about −2.08 × 10⁻¹⁵
  in the excess.

## Next comparison

The next material gain may come from a tighter statistical test or a
larger admitted volume. Keep the source, calibrations, per-pair records
and error criteria fixed for an interpretable comparison. The flight
allowance is already small near the optimum.
