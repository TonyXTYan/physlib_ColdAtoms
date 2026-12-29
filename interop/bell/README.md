# Event-ready Bell tests

This Lean project connects the [spacetime schedule](https://github.com/TonyXTYan/physlib_Relativity/pull/9),
[detector gates](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/24)
and [sequential CHSH test](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/45).
It uses this checkout of ColdAtoms. The extra Lake dependencies belong
only to this directory.

From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks every public declaration from this project and the
parts of the physics libraries imported here. It rejects a missing group
or any dependence on axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

## What a record means

1. Set the common clock, the candidate slots and both local gates before
   the experiment. In [`nominal`](PhyslibBellTests/Layout.lean) each slot
   lasts 1,000 units with c = 1. Station positions are −200 and 200.
   A herald at time 0 reaches the stations at 200. Settings are chosen
   at 250. Both gates cover [270, 300]. Readout is final at 300.
   `Layout.unambiguous` proves that even across stations no timestamp
   belongs to two different slot labels.
2. Before either setting is chosen, decide whether this slot starts a
   trial. The filtration at slot i includes this decision and previous
   observations. A common herald means both stations must record a result.
   [`Experiment.register`](PhyslibBellTests/Trial.lean) gives the label,
   both settings and both bits. A designated tag inside the gate scores
   true. Multiple such tags give the same bit. All other cases, including
   no detection, score false. Neither station uses a remote coincidence
   or an opposite-port veto.
3. Choose a stake b between zero and one from the history. Start with
   capital one and multiply by 1 + bX for every live record. For an idle
   slot the multiplier is one irrespective of any placeholder bits.
   [`Herald.evidence_product`](PhyslibBellTests/Herald.lean) proves the
   product is exactly over the live slots. A double miss on a live slot
   remains a record.

## What the bound assumes

For each slot with positive herald probability, condition on its herald.
Given the past and a larger body of hidden information, the potential
registered responses are fixed and each setting pair has probability at
least ℓ. The potential tag lists must agree with the actual lists at the
settings used. Assume that changing a distant setting can affect an
output only along a causal path. [`Capture.CausalAt.localAt`](PhyslibBellTests/Causality.lean)
then uses the two spacelike separations to obtain local response tables.
The null allows arbitrary dependence across trials. It imposes no setting
law at idle slots.

For 0 ≤ ℓ ≤ 1/4 use the win indicator minus (1 − ℓ).
[`Experiment.anytime`](PhyslibBellTests/Trial.lean) bounds the chance
of **ever reaching** a positive threshold c by 1/c. This includes a
decision to stop on the first crossing. Under conditional uniformity,
`Experiment.anytime_change` gives the same guarantee for the win
indicator minus the win indicator for two false outputs on the same
settings. In this second test all agreements have multiplier one.
Choosing between monitors after seeing the data requires a preallocated
error budget, as in `PhyslibQuantumMechanics.ville_family`.

[`memoryExperiment`](PhyslibBellTests/Example.lean) realises the
hypotheses. The first slot fires. Each later herald uses Bob's previous
setting and both outputs repeat Alice's previous setting. After slot zero,
a herald with two misses and a herald with two double tags each have
probability 1/4. The conditional win probability is exactly 3/4.
`memory_false_alarm` checks the 5% guarantee at threshold 20.

An experiment still needs evidence for clock calibration, the physical
site and timing budgets, complete tag capture, the herald protocol and the
setting generator. Spacelike separation alone cannot establish the
potential-response or conditional setting assumptions. The numerical
schedule is a consistency example in common units.
