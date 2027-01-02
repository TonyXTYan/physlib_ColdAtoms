# Bell tests in Lean · 29 December 2026

[Roadmap and proof links](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/43)
· [Integrated test and reproduction commands](../../../interop/bell/README.md)
· [Previous physics handoff](../2026-12-29-photon-records/handoff.md)

## Recommended merge order

The reviews are stacked. Leave each merge for Tony's agreement and the
checks on that review. Keep the ancestor commits reachable, especially
the revisions pinned by Lake. After each merge, check the next base,
retarget to main when appropriate, regenerate any affected reference
files and wait for the new checks. The branches inside a row run from
left to right.

| Order | Reviews | What to check |
| --- | --- | --- |
| 1 | [QuantumMechanics #41](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/41) → [#42](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/42) | Existing consolidated backend and Zeeman work. The optics and cold-atom stacks both use these ancestors. |
| 2 | [QuantumMechanics #44](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/44) → [#45](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/45) → [#46](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/46) → [#47](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/47) | Conditional setting floor, sequential test and power, local isometries, Fine's theorem. Both consumers pin #47. |
| 3a | [QuantumMechanics #48](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/48) → [#49](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/49) → [#50](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/50) | Bilocal networks, GHZ and hybrid models, setting weights and measurement dependence. These extend the pinned revision independently of the consumer builds. |
| 3b | [Relativity #8](https://github.com/TonyXTYan/physlib_Relativity/pull/8) → [#9](https://github.com/TonyXTYan/physlib_Relativity/pull/9) | This row can start immediately. Check timing budgets, frame invariance and the causal assumption. |
| 3c | [QuantumOptics #22](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/22) → [#23](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/23) → [#24](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/24) → [#25](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/25) | The last two reviews prove the postselection counterexamples, detector bounds and optical evidence. |
| 3d | [ColdAtoms #126](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/126) → [#128](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/128) → [#129](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/129) | Check all 36 shot outcomes and exact prefix agreement with the fixed product. [#127](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/127) covers the older backend handoff and can land independently. |
| 4 | [ColdAtoms #130](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/130) → [#131](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/131) → [conditional power](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/formalise/conditional-bell-power) | After 3b, 3c and 3d. Run the separate `bell` check as well as the main library build. The last review includes this handoff. |

The integration under `interop/bell` is a separate Lake project. It uses
the surrounding ColdAtoms checkout, QuantumOptics `b6ade521` and
Relativity `c38c6158`. Optics and ColdAtoms both pin QuantumMechanics
`ba2c8b8c`. All share Lean 4.36.0, Mathlib `fc4f59e5` and Physlib
`9e41c325`. If an upstream commit is rewritten, update both consumers
together and regenerate the nested manifest. The parent library retains its
existing dependency structure.

## What the results mean

* The setting floor is conditional on hidden information and history,
  including a successful herald. No local-null restriction applies to
  unused placeholder records. A missed detection on a real trial is
  always recorded. Check `Experiment.evidence_entries` first.
* The probability of **ever** crossing 20 under the causal null is at most
  5% for either prespecified test. Use 40 for each if reporting the first
  of both crossings under the uniform conditional null. The counts below
  apply to threshold 20 only.
* The certified live counts for 5% misses are 21,745 optical pairs and
  724,811,744,430 Bragg pairs. These are different alternative models.
  The [fixed sign test](../2026-12-27-sharp-evidence/handoff.md) still
  requires a prespecified horizon. No calendar rate follows from a live count.
* Check the physical assumptions in the [integration guide](../../../interop/bell/README.md).
  Independent active records suffice. The last review replaces independence
  with explicit conditional inequalities and accounts for too few heralds
  at a fixed deadline.
* The local-isometry errors concern the tested state and measured images.
  They require a population score. A rejection of locality by itself gives
  no such score estimate. The network conclusion requires independent
  sources. The hybrid three-party model allows the isolated site to vary.

## Verification

Run `lake build`, `lake env lean scripts/CheckAxioms.lean` and
`lake env lean --run scripts/AgentDocs.lean` in each changed parent library.
The generated references must remain clean. In `interop/bell`, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The nested audit counts only imported declarations of the four libraries
and all public declarations of the integration. The parent audits cover
their full roots. The roadmap records counts by revision. The family
check also covered the six library roots, 15 compatible Git pins, 15
interoperability tests and the 43 imported and five local bridge theorems.
The tip of the QuantumMechanics review stack is ahead of the shared
consumer pin. The pins agree with each other.
