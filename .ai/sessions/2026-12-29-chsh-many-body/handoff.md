# Many-body Bell tests · 29 December 2026

[Roadmap #51](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
· [Batch 5 prerequisites](../2026-12-29-chsh-identical/handoff.md)
· [Models and evidence](../../../interop/bell/README.md#many-body-tests)

## Review and merge order

Finish batch 5 first. After approval and passing checks, merge one
review at a time. Verify the next base after each merge. Regenerate
the affected documentation if the base changes.

1. [QuantumMechanics #62](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/62)
   follows #61. Check the distinct-pair sum, the particle-local bound
   for fluctuating counts and the station-local counterexample.
2. [QuantumMechanics #63](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/63)
   derives every two-spin marginal and the collective threshold for
   the explicit ten-spin preparation.
3. [QuantumOptics #37](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/37)
   follows #36 and pins #63. Check the parity response for independent
   resolved gates, including background.
4. [ColdAtoms #138](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/138)
   follows #137. Check the symmetric cat, pulse law and parity angles.
5. [ColdAtoms #139](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/139)
   compares local population calibration, advance announcement and
   fixed angles. Check vacuum and the false count herald.
6. [ColdAtoms #140](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/140)
   gives the sharp bound over all local binary count rules at fixed
   positive populations, including setting-dependent stochastic rules.
7. [ColdAtoms integration](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/formalise/chsh-many-body)
   follows #140. Review the six new modules in the nested Bell project,
   then the parent and nested manifests together.

Both consumers pin QuantumMechanics `acdcdc25`. The Bell project pins
QuantumOptics `0cc67af6`. Preserve those commits or refresh all affected
pins and manifests together. After a change, rerun the builds and
axiom audits in both the root and `interop/bell`, the parent reference
generator and the topic checks. Keep the review archive on the separate
`assets-only` branch.

## Verification and limits

The full audits checked 4,620 QuantumMechanics, 2,316 QuantumOptics
and 12,193 ColdAtoms declarations. The nested audit checked 692
Bell declarations and the imported physics. All used only standard
axioms. The 34 topic pages passed with zero broken links.

For the spin witness, one common law must reproduce all aggregated
moments. Each pair can still be CHSH-local. One preparation supplies
one sampled pair. At most 5% miss probability by 158,760,000 trials
requires the conditional score bound on every trial. Keep +1 for
blanks and ambiguous results. A nonnegative score is inconclusive.

For the spatial test the parties are whole clouds. Count information
must be available locally before settings without spoiling the state.
Keep vacuum and all failure records. The 6,939 live-trial bound assumes
the stated conditional calibration and enough arrivals. The separate
false-alarm bounds each apply to one prespecified monitor.

Batch 7 concerns orbital angular momentum, cross-talk and qudits.
Compare binary coarse graining with genuine multi-outcome CGLMP tests.
Batch 8 concerns moving detectors, Wigner rotations and local field
observables. Keep #51 open for both.
