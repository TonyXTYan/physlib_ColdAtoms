# Physical CHSH implementations · 29 December 2026

[Roadmap #51](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
· [Assumptions and commands](../../../interop/bell/README.md#comparing-physical-implementations)
· [Prerequisite reviews](../2026-12-29-bell-tests/handoff.md)

## Review and merge order

These branches follow the Bell-test reviews in #43. Finish the
prerequisites in the linked order first. Merge one review at a time
after approval and passing checks. Check the next base and regenerate
the reference when bringing it up to date.

1. [QuantumMechanics #52](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/52)
   after #50. Check the four Born probabilities, Horodecki maximum,
   pure-state criterion and Werner threshold.
2. [QuantumMechanics #53](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/53)
   then [#54](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/54).
   The spin probabilities agree with the density calculation. The
   circuit review supplies a record law for any valid binary table.
3. [QuantumOptics #26](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/26)
   after #25 and QuantumMechanics #54. Review polarisation angles,
   phase conventions and the recorded detector channels.
4. [ColdAtoms integration](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/formalise/platform-bell-tests)
   after #132 and the reviews above. Check both the parent build and the
   dedicated Bell test. The nested project alone imports optics and
   relativity.

Both consumers pin QuantumMechanics `f1c7276b`. The nested project
pins QuantumOptics `2839372b`. Keep these revisions reachable. If a
commit is replaced, move the consumers together and regenerate the
nested manifest.

## Verification and limits

The four design counts are 349, 1,129, 1,137 and 6,939 live trials.
Read the calibration assumptions before comparing them. The last two
counts are sharp for the sufficient reciprocal criterion at the stated
win floors. The first two use the circuit laws. All four assume one
prespecified test. Even a perfect score on a common processor cannot
provide evidence of spacelike separation by itself.

The ColdAtoms root audit checked 11,909 declarations. The nested audit
checked 373 project declarations and the imported physics declarations.
Both reported standard axioms only. Run the three commands in the
integration guide from `interop/bell` to repeat the project check.

Later batches remain in the roadmap. Batch 2 starts with time and
frequency bins, trapped ions, neutral atoms and superconducting qubits.
