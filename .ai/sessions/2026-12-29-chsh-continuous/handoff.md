# Continuous-variable CHSH tests · 29 December 2026

[Roadmap #51](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
· [Batch 3 prerequisites](../2026-12-29-chsh-hybrid/handoff.md)
· [Measurement and statistical assumptions](../../../interop/bell/README.md#continuous-variables)

## Review and merge order

Finish batch 3 first. After approval and passing checks, merge one
review at a time and verify the base of each remaining review.

1. [QuantumOptics #30](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/30)
   follows #29. Check the Hermite expansion and the vacuum units.
2. [QuantumOptics #31](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/31)
   derives the real displaced projectors, every cell and the parity
   readout. Compare the assigned and doubly retained tables.
3. [QuantumOptics #32](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/32)
   links the Weyl spectrum to a common Gaussian law. Check the
   correlated sign example and the homodyne loss convention.
4. [QuantumOptics #33](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/33)
   proves the sharp real-displacement supremum and a small-displacement
   violation window at every nonzero squeeze. The noisy example has a
   separate 78.1% win floor.
5. [QuantumOptics #34](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/34)
   extends the projector calculations and the sharp bound to the full
   phase plane, including both position and momentum displacements.
6. [ColdAtoms integration](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/formalise/chsh-continuous)
   follows #135 and the five reviews above. Run both the parent checks
   and the independent Bell build in `interop/bell`.

The Bell project pins QuantumOptics `e0df09af`. Both consumers retain
QuantumMechanics `4b63ca2f`. Preserve these commits or refresh affected
pins and Lake manifests together. Repeat the documentation and axiom
checks if a base or pin changes.

## Verification and scope

Local audits checked 2,190 optics declarations, 11,982 ColdAtoms
declarations and 493 Bell declarations plus the imported physics.
Only standard axioms occurred. The generated references and topic
pages were also checked. See the [guide](../../../interop/bell/README.md)
for the nested build and audit commands.

A missing whole parity record counts as even. A missing homodyne value
in the orthogonal control counts as −1. Selecting on joint detection
is excluded. The calibration allowance of 3/500 concerns the conditional
joint law including settings. The 6,939 count refers to live trials.

Batch 5 asks when identical-particle mode entanglement is accessible
under local particle-number superselection, with and without phase
references. Keep the permitted operations explicit.
