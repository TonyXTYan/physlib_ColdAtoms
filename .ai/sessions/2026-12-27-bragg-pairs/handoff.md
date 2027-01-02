# All-pair Bragg test · 27 December 2026

## Where to resume

The four stages of [#100](https://github.com/TonyXTYan/physlib_ColdAtoms/issues/100)
are complete on the topic branches and the separate `assets-only` branch.
Review [PR #107](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/107)
on `formalise/strip-bell` and its parents before integration.
[PR #96](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/96) on
`formalise/bragg-pairs` contains the proof at [9361333](https://github.com/TonyXTYan/physlib_ColdAtoms/commit/936133351aa37994993f10fd8ccf3e6bfe4e1c7f).
The parent PRs in order are
[#88](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/88) →
[#90](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/90) →
[#91](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/91) →
[#93](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/93) → #96 →
[#104](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/104) →
[#105](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/105).
Check the current base before branching. The [Lake pin](../../../lakefile.toml)
is the proof commit `e6a3d0a` from [QuantumMechanics #28](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/28).

## What passed

[everyBraggPair](../../../PhyslibColdAtoms/Scattering/EveryBraggPair.lean#L124)
proves **S > 2 + 4 × 10⁻¹⁵** for 10⁸ ≤ t ≤ 10⁹ and absolute L² input
error at most 10⁻⁹ from the correlated shell. Each trial starts with one
distinguishable pair at zero total momentum. The two masses, sphere radius
and ℏ are one. Coherent filters precede the settings. After the flight the
atoms evolve independently under calibrated square pulses.

[KickTable](../../../PhyslibColdAtoms/Scattering/KickTable.lean) gives nine
normalised outcomes and local marginals independent of the remote pulse.
Independent detectors have 85% efficiency. Rung one scores −1 when detected.
Leakage, misses and rejection score +1 locally. The guarantee concerns the
expectation. It gives no event rate or finite-trial significance.

The larger bound S > 2.00002347 from time 88 in
[EveryPair](../../../PhyslibColdAtoms/Scattering/EveryPair.lean) assumes
ideal splitters that mix reflected modes. The fixed kicks in #96 translate
momenta, so the kinetic phase now varies across the window.

The build passed 9,197 jobs. The topic check found zero faults across 10,809
links. Both GitHub checks passed on the proof commit.

`checked 9141 declarations; standard axioms only: true`

The [window chart, data and reproduction archive](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/4bf768d279a3b025d4708fca71ab8a73f9ff0808/scattering/bragg-pairs)
live on the separate `assets-only` branch.

## Stage 1 of #100

[PhaseStrips](../../../PhyslibColdAtoms/Scattering/PhaseStrips.lean) proves
that the 901 strips at t = 10⁹ have disjoint labels, 901 times the original
volume and scaled detuning below 0.000091 in magnitude. The first input has
incident shell weight at least 9.01 × 10⁻¹². The central strip recovers the
original window. The original Bell result above still uses that strip alone.

The 9,199-job build passed. The audit reported

`checked 9167 declarations; standard axioms only: true`

## Stage 2 of #100

[PhaseStripWeight](../../../PhyslibColdAtoms/Scattering/PhaseStripWeight.lean)
applies to the post-collision state at t = 10⁹ with the original absolute
L² preparation tolerance of 10⁻⁹. Each strip supplies its own integer
turn to `translated_reference_mod`. This leaves a reference amplitude
difference at most 0.0101, including the hard-sphere phase and profile.
The two disjoint inputs share one global squared error allowance.

- `phaseWindow_pair` proves T ≥ 1.93 × 10⁻¹¹ and D ≤ 0.0001 T for the
  combined unnormalised weight and integrated squared mismatch.
- `phaseWindow_admission` proves positive full weight and an admitted
  fraction greater than 2.75 × 10⁻¹⁰ before detection.

The 9,201-job build passed. The audit reported

`checked 9179 declarations; standard axioms only: true`

## Stage 3 of #100

[everyPhaseStripPair](../../../PhyslibColdAtoms/Scattering/PhaseStripBell.lean#L88)
proves **S > 2 + 1.9 × 10⁻¹¹** at t = 10⁹ under the same preparation,
pulse and detection assumptions as #96. The nominal shell and pulses
give an explicit example. The certified excess at this time is 4,750
times the single-window guarantee. The interval theorem still holds
for the central strip alone.

- [KickReadout](../../../PhyslibColdAtoms/Scattering/KickReadout.lean)
  uses the kinetic frequencies on each selected ladder. A setting uses
  one drive and one phase. The pulse on the central strip is unchanged.
- [KickTable](../../../PhyslibColdAtoms/Scattering/KickTable.lean)
  integrates the nine weights before dividing by the full packet weight.
  Rejected pairs enter the double miss. Both local marginals are
  independent of the remote setting.
- [KickSelection.chsh_margin](../../../PhyslibColdAtoms/Scattering/EveryBraggPair.lean)
  gives an excess of at least (0.0698 − 2.555 δ) times the admitted
  fraction when D ≤ δ T. Stage 2 supplies δ = 0.0001.

The 9,203-job build passed. The topic check found zero faults across
10,912 links. The audit reported

`checked 9224 declarations; standard axioms only: true`

## Stage 4 of #100

The [figure, three data tables and reproduction archive](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/3af8106e0e166bf60789889c1be5c4266ae0103b/scattering/phase-strips)
use the [proof at 0f7c384](https://github.com/TonyXTYan/physlib_ColdAtoms/commit/0f7c384ed7b3d18416d618c4b66b1ba289737c8e).
Keep `assets-only` separate from the library. A clean extraction reproduced
all three CSV files and the PNG byte for byte.

The rational checks cover all 901 strips, the settling allowance, detector
coefficients and final rounding. The largest absolute scaled detuning is
about 9.04782 × 10⁻⁵. Independent quadrature with nominal pulses gives

| Selection | Admitted fraction | D/T | S − 2 |
| --- | ---: | ---: | ---: |
| Central strip | 4.642 × 10⁻¹³ | 1.667 × 10⁻⁵ | 4.108 × 10⁻¹⁴ |
| 901 strips | 4.182 × 10⁻¹⁰ | 1.667 × 10⁻⁵ | 3.700 × 10⁻¹¹ |

These estimates use the outgoing reference shell and a 12-rung ladder.
They omit finite-flight and calibration errors. The estimated gain is
about 901-fold. The factor of 4,750 compares the two proved lower bounds,
with more slack in the central-strip bound.

The script checks all nine outcomes and both local marginals, including
rejection. Separate changes in quadrature order and ladder size gave
relative changes below 1.4 × 10⁻¹² in the tested quantities. This is
a convergence check only.

## Further work

[QuantumMechanics #31](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/31)
and [QuantumOptics #17](https://github.com/TonyXTYan/physlib_QuantumOptics/issues/17)
are independent follow-ups. The remaining ColdAtoms tasks include
[momentum spread #102](https://github.com/TonyXTYan/physlib_ColdAtoms/issues/102)
and [finite-trial evidence #103](https://github.com/TonyXTYan/physlib_ColdAtoms/issues/103).
