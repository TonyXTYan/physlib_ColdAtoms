# Dissipative time stepping

Branch `formalise/dissipative-continuity` starts from `e744c66`. The module is
`PhyslibColdAtoms.Simulation.DissipativeStep`. Start at `two_sites` for a repulsive
nonlinear solution with nonzero work and at `mode_error` for fixed-time refinement.

The response can depend on all sites. For a filter with nonnegative channel strengths,
`filtered_work` gives the loss as a sum of squares. `energy_account_error` converts
componentwise equation defects into a cumulative energy tolerance for varying steps.
This gives a stopping diagnostic for a nonlinear solver. It does not control the error
against a particular orbit or guarantee that the implicit equations can be solved.

The scalar midpoint multiplier is contractive on the closed left half-plane. Large
negative real exponents still give a multiplier near minus one. Use the error bound to
choose a step.

## Reproduction

```sh
lake build
lake env lean -DwarningAsError=true PhyslibColdAtoms/Simulation/DissipativeStep.lean
lake env lean scripts/CheckAxioms.lean
lake env lean --run scripts/AgentDocs.lean
git diff -- docs
python3 scripts/topic_pages.py build/topics
python3 scripts/topic_pages.py --check build/topics
```

## Verification on 27 December 2026

Both the target build and the full build passed with Lean 4.36.0 and the pinned
dependencies. The full build reused the compiled artefacts of 318 unchanged modules
and completed 9,083 jobs. The added module passed with warnings treated as errors.
The axiom check reported `checked 8826 declarations; standard axioms only: true`.

The generated reference adds 19 theorems and 15 definitions, including structures.
The topic check found zero faults across 28 pages and 10,097 links. Separate Lean
examples checked the midpoint multipliers for exponents 0, −2 and −6, conservation
for zero feedback, and a two-site rate with zero work in the sum channel and positive
work in the difference channel.
