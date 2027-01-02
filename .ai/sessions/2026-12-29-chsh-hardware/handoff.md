# CHSH hardware and calibration drift · 29 December 2026

[Roadmap #51](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
· [Batch 1 prerequisites](../2026-12-29-chsh-platforms/handoff.md)
· [Calibration guide](../../../interop/bell/README.md#additional-hardware-and-calibration-drift)

## Review and merge order

Finish the batch 1 stack first. After approval and passing checks,
merge one review at a time, confirming the next base after each merge.

1. [QuantumMechanics #55](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/55)
   follows #54. Check the relaxation contribution to T₂, the plane switch
   and the two different locality controls.
2. [QuantumMechanics #56](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/56)
   follows #55. Trace out both phonon sectors before scoring the ions.
3. [QuantumOptics #27](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/27)
   follows #26 and pins #56. The active frequency analyser reverses Bob's
   phase. The passive coincidence example is a selection control.
4. [ColdAtoms hardware integration](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/formalise/chsh-blockade)
   follows #133 and the three reviews above. Check the population in the
   doubly excited state and the loss assignment. Run the parent build
   and the separate Bell project.

Both consumers use QuantumMechanics `abcac2cb`. The Bell project pins
QuantumOptics `4553cc2c`. Preserve those revisions. If a merge replaces
a pinned commit, move the consumers together, regenerate the nested
manifest and repeat the docs and axiom checks.

## Verification

The parent audit checked 11,982 declarations. The Bell audit checked
407 local declarations plus the imported physics. Both found only
standard axioms. See the guide for the exact commands. The generated
reference and topic pages were checked locally.

Choose one test in advance. At 1,137 heralds the conditional model must
fit the noisy calibration family. At 6,939 heralds the allowed distance
is 7/200 in total variation on the joint settings and outputs. Both
bounds require enough live trials and a separate causal local null for
false-alarm control. The example laws use specified model parameters.

Batch 3 remains open for interfaces between atoms and photons, remote
heralding and repeaters. Keep the herald decision before the settings.
