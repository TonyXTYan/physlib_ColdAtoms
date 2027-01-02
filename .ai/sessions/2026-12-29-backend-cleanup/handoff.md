# Physlib backend integration · 29 December 2026

**Ready for review.** Tony asked to leave the integrated pull requests open. All six reviews below passed their build checks at the listed revisions. No merge, branch deletion or deployment was authorised. The cleanup preserved the existing proofs and left the UI unchanged.

## Recommended merge order

Recheck the head, base and required checks immediately before each approved merge. Use **Create a merge commit** to retain the original review histories and the exact commits pinned by downstream libraries. The order below is one safe sequence.

| Step | Review | Tested head | Reason |
| --- | --- | --- | --- |
| 1 | [QuantumMechanics #41](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/41) | `e0db03bc` | Consolidates 18 reviews. Both optics and cold atoms pin this commit. |
| 2 | [Relativity #8](https://github.com/TonyXTYan/physlib_Relativity/pull/8) | `b8e82860` | Independent of step 1. The combined consumer imports its plane-wave results. |
| 3 | [QuantumOptics #22](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/22) | `05b5c389` | Consolidates eight reviews. Keep Lean4EM before Mathlib in the Lake requirements to preserve the 4.36 dependency resolution. |
| 4 | [ColdAtoms #126](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/126) | `16f4ac2f` | Consolidates 35 reviews. Depends on step 1 and [StatisticalMechanics](https://github.com/TonyXTYan/physlib_StatisticalMechanics/tree/d0f7cf2c0a31cdfcfb4b7f4eb96056b70dd62385) at `d0f7cf2c`. Steps 3 and 4 can be reviewed in parallel. |
| 5 | [Electromagnetism #12](https://github.com/TonyXTYan/physlib_Electromagnetism/pull/12) | `19bd9743` | Recheck the six roots, catalogue links and combined lockfile against the accepted revisions. |
| 6 | [Extensions #1](https://github.com/TonyXTYan/physlib_Extensions/pull/1) | `ebcc746d` | The map records all six library revisions. Verify them before accepting the data. Pages deployment is a separate manual action. |

StatisticalMechanics needs no merge. This documentation can land independently. After each consolidation, fetch the updated main branch and check each original head with `git merge-base --is-ancestor <head> origin/main`. Reconcile any still-open reviews only after confirming inclusion. Inspect newer commits separately. Avoid replaying the original stacks.

If a revision is rewritten, check downstream Lake requirements and manifests, the combined source index and the map pins in that order. Rebuild affected roots and regenerate their manuals. A merge commit can have a different SHA from the tested head while preserving it as an ancestor.

## Reproduce the checks

Use sibling checkouts at the tested revisions with Lean 4.36.0, Physlib `9e41c325` and Mathlib `fc4f59e5`. From the Electromagnetism root run the [combined checks](https://github.com/TonyXTYan/physlib_Electromagnetism/blob/19bd9743afbf35c6cfb1938dfaba5873a09b28c2/interop/README.md#reproduce-the-combined-build).

```sh
python3 -B -m unittest discover -s interop
python3 -B interop/family.py ..
cd interop/combined
lake exe cache get
lake build
lake env python3 -B ../catalogue.py combined
```

The integration matched all 15 Git pins, passed 15 tests and checked 43 imported and five local theorems together. The six root audits reported the following results.

```text
QuantumMechanics       checked 2724 declarations; standard axioms only: true
Relativity             checked 194 declarations; standard axioms only: true
QuantumOptics          checked 1214 declarations; standard axioms only: true
ColdAtoms              checked 11811 declarations; standard axioms only: true
StatisticalMechanics   checked 1701 declarations; standard axioms only: true
Electromagnetism       checked 467 declarations; standard axioms only: true
```

The [map refresh](https://github.com/TonyXTYan/physlib_Extensions/blob/ebcc746dc8c73d051026de48e356b3af884a24d9/README.md#refreshing-the-six-library-data) matched all 13,133 documented declarations, including 10,301 theorems. It recovered the 879 StatisticalMechanics and 164 Electromagnetism theorem names missing from the previous snapshot. All six map tests passed. The historical count of 8,607 in the flow help remains in the UI.

## Proposed next batch

Resume from the [two-gate experiment](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/16f4ac2f4868f4811c19c515d33295c61b10c761/.ai/sessions/2026-12-27-quiet-windows/handoff.md). First agree on the transition rates, recoil law and detector state passed between gates. Then split the work across four tracks.

1. **QuantumMechanics · AtomicPhysics.** Derive polarisation-dependent branching fractions for a small hyperfine or Zeeman manifold. Check normalisation and recover the existing shelving model under explicit assumptions.
2. **ColdAtoms · Trap.** Extend moving recoil to the shelving state and its return. Bound the error from replacing continuous emission angles with three directions.
3. **QuantumOptics · Sources.** Carry detector dead time across gates. Recover the current joint count law at zero dead time and identify where independent thinning fails.
4. **Joint experiment.** Compare empty-pair and full-record decisions under the same calibration bounds. Reproduce the existing three-of-60 test first. Its error guarantee needs a fresh proof under any changed model.

Keep the numerical replay and figures on the separate `assets-only` history. These are planning notes. No new physics was started.
