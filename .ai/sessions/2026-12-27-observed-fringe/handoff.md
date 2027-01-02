# One phase choice for the whole source · 27 December 2026

## Review order

`formalise/observed-fringe` follows [ColdAtoms #109](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/109).
[Proof and reference](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/d8381ed4dd87f5218aa237c818f0483cce596233).
It pins the proof commit [35dffc6](https://github.com/TonyXTYan/physlib_QuantumMechanics/commit/35dffc6d6bfd665c467e63b83715efdda2dd5e3e)
of [QuantumMechanics #32](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/32),
which follows #28 there. Review the quantum mechanics dependency first.
The common Physlib, Mathlib and Lean versions are unchanged.

The ColdAtoms order after [#107](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/107)
is [#108](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/108) for
[finite records](../2026-12-27-bell-evidence/handoff.md), #109 for the
[moving source](../2026-12-27-momentum-spread/handoff.md), then this
integration. Bring each branch up to date in turn and regenerate the
reference before merging. If the pinned quantum mechanics proof is
squashed, update the dependency to a retained commit and rerun the
combined import. No merge decision has been recorded here.

[QuantumOptics #18](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/18)
follows #16 in its own repository. It controls clock jitter with the
digital reference evaluated at nominal times. It is independent of the
two-atom model and introduces no dependency here.

## Results

All rows count every incident pair. The columns give a strict lower
bound on S−2, a sufficient number N and the product parameter b.
The four phases are 0, π/2 on one arm and 3π/4, 5π/4 on the other.

| Strips | Source | Calibration | S−2 above | N | b |
| ---: | --- | --- | ---: | ---: | ---: |
| 1 | Moving | Separate | 1.35 × 10⁻¹⁴ | 1.07 × 10¹⁸ | .00667 |
| 1 | Moving | Shared | 1.73 × 10⁻¹⁴ | 5.9 × 10¹⁷ | .00945 |
| 1 | At rest | Shared | 2.39 × 10⁻¹⁴ | 3.1 × 10¹⁷ | .0131 |
| 901 | Moving | Separate | 1.36 × 10⁻¹¹ | 9.6 × 10¹⁴ | .00738 |
| 901 | Moving | Shared | 1.78 × 10⁻¹¹ | 5 × 10¹⁴ | .01085 |
| 901 | At rest | Shared | 2.34 × 10⁻¹¹ | 2.9 × 10¹⁴ | .0143 |

Use one preselected time in [10⁸,10⁹] on the central strip or 10⁹
on 901 strips. The moving source is a classical mixture with total
momentum |P₀−P₁| ≤ 4 × 10⁻¹⁴ and |P₁|, |P₂| ≤ 2 × 10⁻⁵, independent of
the settings. At rest P = 0. One distinguishable pair of unit masses,
unit hard sphere, ℏ = 1, common correlated relative shell within 10⁻⁹
in absolute L² norm, coherent filters and independent 85% detectors.
The square pulses have no further interaction or spontaneous emission.

Shared calibration fixes drive and phase error per arm throughout the
scan. Separate calibration permits a different fixed error at each of
the four settings. Preselect one test, phase convention and count.
For independent identically distributed trials with uniform independent
settings, each error is at most 5% under its respective hypothesis.
Under the null, the hidden variable is independent of the settings.
Each response can depend on that variable and its own local setting.
A joint guarantee for multiple tests, adaptive
phase selection, optional stopping and a laboratory rate are outside
the result.

## Proof map

1. [LadderFringe](../../../PhyslibColdAtoms/Scattering/LadderFringe.lean)
   adds independent detector loss to the infinite-ladder score. The
   single-arm calibration gives at most .4335 negative clicks per
   one-sided admission, so the CHSH penalty is at most 1.734.
2. [SectorFringe](../../../PhyslibColdAtoms/Scattering/SectorFringe.lean)
   integrates the raw coefficients over labels.
   [ObservedFringe](../../../PhyslibColdAtoms/Scattering/ObservedFringe.lean)
   averages over the source before optimising. The signed maximum is
   2B + 2√2 ‖K‖. The original three distinct phase sums recover B and K.
   [DetectorFringe](../../../PhyslibColdAtoms/Scattering/DetectorFringe.lean)
   reconstructs all cells from those population correlations and a
   single reference table. Five cells containing misses remain constant.
3. [ScanContrast](../../../PhyslibColdAtoms/Scattering/ScanContrast.lean)
   and [ScanBell](../../../PhyslibColdAtoms/Scattering/ScanBell.lean)
   prove the fixed-phase bounds. [ScanDisagreement](../../../PhyslibColdAtoms/Scattering/ScanDisagreement.lean)
   bounds the fourth correlation from both quadratures. For the
   901-strip mixture the second moment of the change in wins is at most
   .371425 times the probability of admission on at least one arm.
4. [ScanEvidence](../../../PhyslibColdAtoms/Scattering/ScanEvidence.lean)
   and [SeparateCalibration](../../../PhyslibColdAtoms/Scattering/SeparateCalibration.lean)
   apply the product test to these same nine-cell laws.

## Validation and reproduction

- Build completed successfully (9295 jobs).
- `checked 9519 declarations; standard axioms only: true`
- Regenerated the reference and checked 11,418 links with zero faults.
  The three public libraries imported together. Examples exercised
  opposite extreme shifts, the continuous source, two different drives
  on the calibration boundary, the local null, both flight endpoints
  and the jitter and noise limits.
- [Observed-fringe companion](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/330e05932635655f5da3c6679c96d5bdc9420337/scattering/observed-fringe) with the arithmetic,
  a reconstruction from the [moving-source tables](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/0613dd22a4515580cc65d3129fb911dd62f1412f/scattering/momentum-spread)
  and a chart. A clean extraction reproduced each output byte for byte.
  The nominal curves use a finite ladder. The bounds use the infinite ladder.
- The companion archives include the [stationary tests](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/05c68f775e01db1ca89f5e87b6e45af6effe194b/scattering/bell-evidence),
  [quantum mechanics scan](https://github.com/TonyXTYan/physlib_QuantumMechanics/tree/ea65a6f92a5792430776dab746209c3a36532df4/nonlocality/bragg-fringe) and [clock comparison](https://github.com/TonyXTYan/physlib_QuantumOptics/tree/7d2a010437ac6c6e27f4f9ee50e5f4051c6c7422/frequency-comb/clock-jitter).
  Link to the pinned commits and keep the asset histories separate.

## Next research question

The very narrow allowance along the kick and the low admitted fraction
still dominate practicality. A useful next comparison would vary the
flight time, shear width and strip count together, keeping the bound on
both Doppler shifts and the one-sided weight. Compare the resulting
all-pair excess and sufficient trial count under the same physical
assumptions. A source-rate estimate needs a separate preparation model.
