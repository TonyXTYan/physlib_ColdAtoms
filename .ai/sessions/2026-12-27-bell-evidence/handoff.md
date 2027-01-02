# Bell evidence from independent pairs · 27 December 2026

## Where to resume

[Issue #103](https://github.com/TonyXTYan/physlib_ColdAtoms/issues/103)
is implemented on `formalise/finite-trials` above
[PR #107](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/107).
See the [physical handoff](../2026-12-27-bragg-pairs/handoff.md)
for the preparation, detector, flight and pulse assumptions.

## What each test guarantees

[BraggEvidence](../../../PhyslibColdAtoms/Scattering/BraggEvidence.lean)
connects the optical settings and the two incident-pair laws to the
tests below. The two errors are each at most 5%. The false alarm is
under any local hidden-variable law with the settings independent of
the hidden variable. The miss is under the specified alternative. Both
use independent, identically distributed pairs. Choose a single test,
flight time and trial count in advance.

| Selection | Win rate | Product using the fourth correlation |
| --- | ---: | ---: |
| One strip at any fixed time from 10⁸ to 10⁹ | 2.4 × 10³¹ | 2.7 × 10¹⁸ |
| 901 strips at 10⁹ | 1.07 × 10²⁴ | 5 × 10¹⁴ |

These are sufficient incident-pair counts. They give neither a necessary
sample size nor a duration. The detection decision uses all records.

## Reuse

- [BellRecord](../../../PhyslibColdAtoms/Scattering/BellRecord.lean)
  defines the four settings and nine outcomes. Subtracting the win indicator
  of the all-positive strategy at those settings gives X with mean
  (S − 2)/8. Its second moment is at most the chance of at least one
  detection, uniformly bounded over settings.
- [BellWinRate](../../../PhyslibColdAtoms/Scattering/BellWinRate.lean)
  uses Hoeffding's inequality at the threshold 3/4 + δ/16.
- [BellProduct](../../../PhyslibColdAtoms/Scattering/BellProduct.lean)
  uses the product of 1 + b X. A final value of at least 20 rejects
  locality. When E[X²] ≤ v and S ≥ 2 + 16 b v, a budget n b² v ≥ 6
  controls the missed-detection probability. Use `BellLaw.product_power`
  for this case or `BellLaw.product_miss_le_twentieth` when a uniform
  lower bound of 1 − v on double misses is easier to prove.
- [BraggTrials](../../../PhyslibColdAtoms/Scattering/BraggTrials.lean)
  improves v from the admitted fraction f to 0.425 f whenever S ≥ 2.
  This uses the fourth correlation and independent detection. For 901
  strips this changes the sufficient count from 1.2 × 10¹⁵ to 5 × 10¹⁴
  with a different preselected b.

## Checks and next steps

The full build passed 9,249 jobs. The topic check found zero faults
across 11,029 links. Separate Lean examples checked the
three values of X and applied the extreme counts with the nominal input,
nominal pulses and the local source that always gives two misses.

`checked 9304 declarations; standard axioms only: true`

For [momentum spread #102](https://github.com/TonyXTYan/physlib_ColdAtoms/issues/102),
a one-sided admission can give unequal scores. Account for it in both
the mean and the second moment. A test allowing devices with memory or
optional stopping would require additional probability arguments.
