# Identical-particle CHSH tests · 29 December 2026

[Roadmap #51](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
· [Batch 4 prerequisites](../2026-12-29-chsh-continuous/handoff.md)
· [Readout and evidence guide](../../../interop/bell/README.md#identical-particles)

## Review and merge order

Finish batch 4 first. After approval and passing checks, merge each
review separately. Verify the next base and regenerate affected docs
if its branch changes.

1. [QuantumMechanics #59](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/59)
   follows #58. Check number dephasing, the NOON example and the sharp
   bound for one nondegenerate local spectrum.
2. [QuantumMechanics #60](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/60)
   gives the pure-state criterion in a supplied number-resolved Schmidt
   basis and the two-copy swap witness.
3. [QuantumMechanics #61](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/61)
   derives the four-mode preparation for bosons and fermions. Check the
   exchange sign, its compensation and the two deterministic sectors.
4. [QuantumOptics #35](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/35)
   follows #34 and pins #61. Check both singleton boundaries, the
   separable reference supply and the phase averaging controls.
5. [QuantumOptics #36](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/36)
   distinguishes phase offsets from loss of the first circular moment.
   The existence criterion covers arbitrary allowed POVMs. The maximum
   applies to the calibrated family.
6. [ColdAtoms integration](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/formalise/chsh-identical)
   follows #136. Check all five readout examples and the two distinct
   statistical hypotheses in the nested Bell project.

Both consumers pin QuantumMechanics `15a04f5d`. The Bell project pins
QuantumOptics `d24f8b9d`. Preserve those commits or refresh the parent
and nested pins and manifests together. Repeat the parent build, axiom
audit and documentation checks and the separate Bell build and audit
after any base or pin changes.

## Verification and limits

Local full audits checked 4,514 QuantumMechanics, 2,294 QuantumOptics
and 11,982 ColdAtoms declarations. The nested audit checked 586 Bell
declarations and the imported physics. Only standard axioms occurred.
The generated references and topic pages were checked.

The reported trials include outer sectors, unusable measurements and
one-sided records. At half retention all five assigned laws are local.
The power statement needs the stated conditional calibration and enough
pre-choice heralds. The locality assumptions remain experimental inputs.

Batch 6 concerns collective spin, condensates and fluctuating particle
numbers. Specify the spatial partition, the allowed local measurements
and which particle-count information is available before choosing settings.
