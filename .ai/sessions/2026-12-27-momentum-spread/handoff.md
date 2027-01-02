# A spread of total momenta · 27 December 2026

## Where to resume

[Issue #102](https://github.com/TonyXTYan/physlib_ColdAtoms/issues/102)
is implemented on `formalise/momentum-spread` above [PR #108](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/108).
[Proof and generated reference](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/24fa902c6af847d50d6f8623983d9934010aeb49).
Keep the existing pulse calibrations and stationary tables available.

## What changed

- [BoostedWindows](../../../PhyslibColdAtoms/Scattering/BoostedWindows.lean)
  and [StripOverlap](../../../PhyslibColdAtoms/Scattering/StripOverlap.lean)
  describe local tests in the laboratory. At total momentum P = 2s the
  accepted labels satisfy the original filter at k+s and k−s respectively.
  Opposite filters can disagree. Each local filter passes or rejects both
  input rungs together. Neither station is told P.
- [BoostWeight](../../../PhyslibColdAtoms/Scattering/BoostWeight.lean)
  bounds joint mass T, squared amplitude difference D and total one-sided
  mass R. The lower bound on the conditional excess is .0698 − 2.555 D/T.
  One-sided events cost at most 3.4 R/T in the same units.
  [BoostReadout](../../../PhyslibColdAtoms/Scattering/BoostReadout.lean)
  uses the two shifted frequencies. [BoostBell](../../../PhyslibColdAtoms/Scattering/BoostBell.lean)
  proves the score bound after detector loss.
- [BoostTable](../../../PhyslibColdAtoms/Scattering/BoostTable.lean),
  [BoostAverage](../../../PhyslibColdAtoms/Scattering/BoostAverage.lean)
  and [MixedBell](../../../PhyslibColdAtoms/Scattering/MixedBell.lean)
  keep all nine cells. Average over momentum before making the Bell
  comparison. At zero spread every cell agrees with the earlier table.
- [MomentumSource](../../../PhyslibColdAtoms/Scattering/MomentumSource.lean)
  supplies a uniform source of zero mean and strictly positive variance
  in every direction. The half widths of the **total** momentum box in
  (P₀−P₁,P₁,P₂) are (4 × 10⁻¹⁴, 2 × 10⁻⁵, 2 × 10⁻⁵). These are sufficient
  tolerances in model units. In particular, the first is very small.

## Results on all incident pairs

| Selection | Joint probability at least | R/T at most | S−2 strictly above | Sufficient pairs |
| --- | ---: | ---: | ---: | ---: |
| One strip at a fixed time in [10⁸,10⁹] | 3.03 × 10⁻¹³ | .01225 | 7.4 × 10⁻¹⁵ | 3.6 × 10¹⁸ |
| 901 strips at 10⁹ | 2.76 × 10⁻¹⁰ | .0112 | 8.5 × 10⁻¹² | 2.5 × 10¹⁵ |

The one-strip improvement over the earlier lower bound at rest comes
from tighter arithmetic on the accepted weight. It says nothing about
a physical benefit from motion.

As before, one distinguishable pair of unit masses, unit sphere, ℏ = 1,
the common correlated shell within 10⁻⁹ in absolute L² norm, calibrated
square pulses and two independent 85% detectors. This is an incoherent
mixture over total momentum, independent of settings. No source rate or
coherence between sectors is modelled.

[BoostEvidence](../../../PhyslibColdAtoms/Scattering/BoostEvidence.lean)
uses the [fixed-count tests](../2026-12-27-bell-evidence/handoff.md) with
the mixed law. The settings are independent and uniform. Preselect a
single test and count, with independent identically distributed trials
under each hypothesis. False alarms under the local null and misses
under the stated source law each have probability at most 5%.

## Checks and data

- Build completed successfully (9269 jobs).
- `checked 9448 declarations; standard axioms only: true`
- Regenerated the reference. The topic check found 11,245 links and zero
  faults. Smoke checks used the public import, a point mass at zero, the
  uniform box and two equally likely opposite corners.
- The detached [momentum companion](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/0613dd22a4515580cc65d3129fb911dd62f1412f/scattering/momentum-spread)
  includes exact arithmetic and a nominal 12-rung reference calculation.
  The [fixed-count comparison](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/05c68f775e01db1ca89f5e87b6e45af6effe194b/scattering/bell-evidence)
  covers the earlier stationary tests. Both archives were reproduced
  from clean extractions. Their files stay on `assets-only`.

## Next integration

Use the [shared-calibration fringe](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/32)
to average the complex coefficient over incident labels and source
sectors before selecting a single phase shift. Keep the bounds here for
drives or calibration offsets that vary across settings.
