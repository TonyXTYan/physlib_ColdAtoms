# Hybrid CHSH tests · 29 December 2026

[Roadmap #51](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
· [Batch 2 prerequisites](../2026-12-29-chsh-hardware/handoff.md)
· [Hybrid protocols and waiting time](../../../interop/bell/README.md#hybrid-systems-and-waiting-time)

## Review and merge order

After batch 2, merge only with approval and passing checks. Confirm the
base of each remaining stacked review after its predecessor lands.

1. [QuantumMechanics #57](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/57)
   follows #56. Check the finite hidden spaces and the partial locking
   construction at fixed source marginals.
2. [QuantumMechanics #58](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/58)
   follows #57. Check all Bell branches and the independence condition
   for composing corrected links.
3. [QuantumOptics #28](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/28)
   follows #27 and pins #58. Distinguish the ideal tilted spin axes
   from the noisy equatorial experiment.
4. [QuantumOptics #29](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/29)
   follows #28. Verify the herald denominator, packet mismatch and
   accidental flags, including fluorescence misses.
5. [ColdAtoms integration](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/formalise/chsh-hybrid)
   follows #134 and the four reviews above. Verify the effect of each
   idle slot, the pre-choice announcement and the two different clocks
   for the repeaters.

Both consumers pin QuantumMechanics `4b63ca2f`. The nested Bell project
pins QuantumOptics `f1aefffc`. Preserve the commits when merging. If
the pins change, update both consumers together, regenerate the nested
manifest and repeat the parent and Bell checks.

## Verification and scope

The ColdAtoms root audit checked 11,982 declarations. The nested Bell
audit checked 475 local declarations plus the four imported libraries.
Only standard axioms were used. The generated reference and topic pages
were checked locally. The [guide](../../../interop/bell/README.md)
gives the separate build and audit commands.

The four waiting budgets assume independent attempts. Perfect storage
and zero swap and reset time apply to the tick comparison. The
1,137-live-trial result allows drift under a conditional score floor.
Neither model certifies the timing, setting independence or isolation
of an actual experiment. The full three-party source test keeps the
middle result, unlike the two-party game after correction.

Batch 4 covers continuous variables, starting with squeezed states,
homodyne binning and displaced parity. Keep the measurement class
explicit when comparing achievable violations.
