# Handoff for tracking zeros from noisy field readings

On 26 December 2026, [#101](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/101) was a draft on `formalise/tracking-budget`, based on [#87](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/87). Start from the remote head of #101. Once #87 lands, check the PR base, bring the branch up to date with `main` and regenerate the reference. Check the shared README and import list for intervening work.

## Follow the proof

1. [FieldSampling](../../../PhyslibColdAtoms/Simulation/FieldSampling.lean) bounds the error of trilinear interpolation by the reading error plus the three terms `Mᵢhᵢ²/8`. The second derivative bounds apply to both components along the interpolation lines.
2. [NoisyTracking](../../../PhyslibColdAtoms/Simulation/NoisyTracking.lean) turns that allowance into uncertainty `u` by multiplying by the correction norm bound and dividing by `1 − q`. The measured centre must leave room for two perturbations. After `k` corrections the position bound is `e = u + qᵏ(r − 2u)`. The example `persistent_bias` explains why more iterations can stop helping.
3. [TrackingBudget](../../../PhyslibColdAtoms/Simulation/TrackingBudget.lean) requires one certified moving square per persistent identity. For speed bound `v` and gap `d`, measured same-sign spacing must exceed `2(vd + 2e)` at the start of each step. Straight-line interpolation has error at most `e + vd/2`. The minimum in `count_iff` counts intervals, so include the initial picture when counting frames. Both tests are strict, even at an integer threshold.

The result uses real arithmetic and a complete population. Missing detections, births and deaths need separate arguments. For periodic matching, test the measured separation across the seam. The planar maximum-norm upper bound gains a factor of √2 in Euclidean distance.

## Recheck after integration

At `0f633b6`, [the full build](https://github.com/TonyXTYan/physlib_ColdAtoms/actions/runs/52004805014) reported `checked 9446 declarations; standard axioms only: true`. The topic check covered 343 files and 10,785 links with zero faults. From the repository root run these commands after changing statements, imports or docstrings.

```sh
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean --run scripts/AgentDocs.lean
git status --short -- docs
git diff -- docs
```

An earlier check of just the affected modules missed two Condensate entries under Correlations in the combined index. Full regeneration caught them. Use the generated output for the whole library when resolving `docs/` conflicts.

[QMKit #201](https://github.com/TonyXTYan/QMKit/pull/201) contains the streaming matcher and allocation planner. The [session notes and rerun commands](https://github.com/TonyXTYan/QMKit/blob/f83b91bf09d3016c4286b31ec8274aac8b7748e5/.ai/sessions/2026-12-26-codex-tracking-budget/notes.md) accompany a standalone Lean check of both libraries. Rerun it if the field representation, sign, metric, indexing or schedule changes. Neither library imports the other in its normal build.
