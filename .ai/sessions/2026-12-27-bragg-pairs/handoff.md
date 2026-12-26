# All-pair Bragg test · 27 December 2026

## Where to resume

Resume [#100](https://github.com/TonyXTYan/physlib_ColdAtoms/issues/100)
at the detector calculation on top of `formalise/strip-weight`.
[PR #96](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/96) on
`formalise/bragg-pairs` contains the proof at [9361333](https://github.com/TonyXTYan/physlib_ColdAtoms/commit/936133351aa37994993f10fd8ccf3e6bfe4e1c7f).
The PR stack was open at handoff, in order
[#88](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/88) →
[#90](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/90) →
[#91](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/91) →
[#93](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/93) → #96 →
[#104](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/104).
Check the current base before branching. The [Lake pin](../../../lakefile.toml)
is the proof commit `e6a3d0a` from [QuantumMechanics #28](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/28).

## What passed

[everyBraggPair](../../../PhyslibColdAtoms/Scattering/EveryBraggPair.lean#L95)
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

## Next proof

1. Generalise [KickReadout](../../../PhyslibColdAtoms/Scattering/KickReadout.lean).
   In particular, `KickSetting.offset` currently vanishes outside the central
   window. Use the actual strip detuning on all of `phaseWindow` and verify
   measurability and the physical frequencies on each rung.
2. Generalise [KickTable](../../../PhyslibColdAtoms/Scattering/KickTable.lean)
   using `pairedRegion`, `pairedWeight_union` and `measurableSet_pairedRegion`
   from [TranslatedWeight](../../../PhyslibColdAtoms/Scattering/TranslatedWeight.lean).
   Keep double rejections, all misses, leakage and the local marginals.
3. Extend the score estimate in [EveryBraggPair](../../../PhyslibColdAtoms/Scattering/EveryBraggPair.lean).
   If the existing coefficients carry over, the new bounds would give
   (0.0698 − 2.555 × 0.0001) × 2.75 × 10⁻¹⁰ > 1.9 × 10⁻¹¹
   for the excess. This is a Stage 3 target, still open. Preserve the
   original single-window interval theorem.

[QuantumMechanics #31](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/31)
and [QuantumOptics #17](https://github.com/TonyXTYan/physlib_QuantumOptics/issues/17)
can proceed alongside #100. The other ColdAtoms tasks are
[momentum spread #102](https://github.com/TonyXTYan/physlib_ColdAtoms/issues/102)
and [finite-trial evidence #103](https://github.com/TonyXTYan/physlib_ColdAtoms/issues/103).
