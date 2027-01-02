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

## Two complete tests

[`Applications.lean`](PhyslibBellTests/Applications.lean) puts the false-alarm
and miss statements side by side. For either **prespecified** monitor the
chance of ever reaching 20 under the conditional local null is at most
5%. Under its own calibrated alternative, the chance of no crossing by
the live count in the table is at most 5%.

| Alternative | Score and stake | Live trials | Calendar slots in the paired example |
| --- | --- | ---: | ---: |
| Optical | Win minus 3/4, stake 1/26 | 21,745 | 43,490 |
| Bragg | Change from constant answers, stake 0.0126302284150598 | 724,811,744,430 | 1,449,623,488,860 |

* `optical_certificate` uses one pair per herald, amplitude ratio 1/3,
  detection efficiencies 95% and 90% and independent background
  probabilities 1/10,000 and 1/5,000. The count is minimal for the
  [given reciprocal-moment criterion](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/25)
  with a constant stake in [0,1), this score, source and threshold.
  It gives a sufficient count for the actual test.
* `bragg_certificate` uses [the single-strip product](../../PhyslibColdAtoms/Scattering/MonitoredBragg.lean)
  at flight time 1137.88 with one distinguishable pair per live trial,
  a uniform momentum box, the shell input, nominal pulses, full pulse
  ladders and independent 85% detection. Only the negative port scores
  true. Positive ports, misses and filter rejections still contribute
  to the record. [`BellLaw.monitored_eq`](../../PhyslibColdAtoms/Scattering/MonitoredBell.lean)
  identifies each prefix with the fixed-run product exactly. The
  333,885,285,084-pair sign test uses a different fixed-run decision rule.
  Repeated inspection of that sign test has no guarantee here.

The two alternatives use different sources and scores. Their counts
are not a comparison of statistical efficiency on the same data.
Reporting **either** crossing on one data stream changes the test.
`both_monitors` gives a 5% overall false-alarm bound with threshold 40
for each. The power figures in the table use threshold 20 only.

### Calendar time and herald order

[`Experiment.Repeats`](PhyslibBellTests/Active.lean) specifies independent
repetitions of the given source law on live trials and eventual arrival
of enough heralds. It permits delays dependent on the stream.
[`Herald.evidence_count`](PhyslibBellTests/Count.lean) equates every
prefix product to its value in live-trial order. `Experiment.miss_eq`
then transports the exact miss probability.

In [`Delay`](PhyslibBellTests/Delay.lean), a fresh fair coin announces
which slot of each pair is live. Exactly K records arrive in the first
2K slots on every path. `optical_example` and `bragg_example` instantiate
both laws on a nominal layout with this random delay under the alternative.
The slot counts above use that particular schedule. No physical repetition
rate or conversion of Bragg flight time into laboratory clock units follows.

### Timing and statistical checks

* [`Calibration.safe_iff`](PhyslibBellTests/Calibration.lean) allows a
  choice offset of up to five units, switching durations in [15,20],
  readout durations in [35,40] and an additional timestamp error of up to
  two. A stamp is safe for every such calibration exactly in [277,293]
  relative to its herald. Every physical tag in [279,291] is accepted.
  `extremes_null` supplies an example with opposite extreme delays.
* [`Crossing`](PhyslibBellTests/Crossing.lean) supplies a second local
  model where the products can increase or decrease. The earliest possible
  optical crossing is at 314 slots. A prefix with 314 consecutive
  (true, true) settings has probability (1/4)³¹⁴ and puts both products
  above 20. Both individual false-alarm probabilities lie in (0,5%].

## Power when the source changes

The alternative can also be specified one step at a time. Write M for
the next multiplier and N for the live count so far. Suppose that at each
herald the conditional mean of 1/M given the full history is at most r.
The stakes on live trials must stay below a common cap strictly less than
one. [`Herald.uniform_power`](PhyslibBellTests/HeraldPower.lean) applies
Ville's inequality to the reciprocal evidence divided by rᴺ. The chance
of the evidence ever falling to ε/rᴺ or below is at most ε.

For the two monitors at threshold 20, the following sufficient conditions
give **the same 5% miss bounds and live counts** as in the table.

| Monitor | Condition at every live trial given the past | Upper bound r |
| --- | --- | --- |
| [Optical](PhyslibBellTests/OpticalDrift.lean) | Win probability at least 2,445,551,059 / 3,200,000,000 | 151,458,262,319 / 151,500,000,000 |
| [Bragg](PhyslibBellTests/BraggDrift.lean) | Mean reciprocal multiplier at most that of an admissible single-strip law at time 1137.88 | 1 − 6 / 724,811,744,430 |

For optics, the reciprocal is affine in the binary win. For Bragg, the
comparison law may change with the history. `BraggDrift.one_step`
uses the two moments supplied by the same strip calibration. Its allowed
momentum distribution, incoming state and two pulse settings can vary
within those bounds. An observed average over the run alone establishes
neither conditional hypothesis.

Each module proves three consequences.

* `stopped` gives the miss bound by the target count, assuming enough
  heralds eventually arrive with probability one.
* `calendar` bounds the miss probability by any fixed slot deadline by
  adding the probability of too few heralds at that deadline.
* `lower_tail` bounds the probability of ever being at or below 20 once
  the target count has been reached. It includes paths that crossed
  earlier and then fell back. This event needs no arrival assumption.

`OpticalDrift.independent_floor` and `BraggDrift.independent_example`
check the two independent baseline laws. The conditional power hypotheses
concern the alternatives alone. They play no role in the 5% false-alarm
bound under the causal null.

In [`Dependent`](PhyslibBellTests/Dependent.lean), the first two
registered records are provably dependent. Both stations relabel their
bits using Alice's previous setting. This preserves the win indicator on
every path and the optical power guarantee still holds. The example uses
synthetic time tags for the new labels. Relabelling a miss makes no
assertion about the original detector firing.

## Comparing physical implementations

[Roadmap #51](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
uses this project to compare implementations on the same sixteen
conditional probabilities. In [Platforms](PhyslibBellTests/Platforms.lean),
`same_law` recovers the ideal circuit table from photon path and
polarisation, spin, internal-state Ramsey and Bragg momentum measurements.
A linear polariser angle corresponds to twice that angle on the spin
sphere. For singlets we exchange Bob's labels to use the positive score.
The path interferometer reverses Bob's phase convention. The Ramsey
and Bragg choices include the initial relative phase. Each comparison
holds for every output and every setting pair.

These equalities concern the specified ideal states and measurements.
The same readout errors can have different effects on different platforms.
`visibility` checks one exact noisy equivalence between white replacement
in the path experiment and a Werner mixture on the spin side.

### When to change the settings

[CircuitAxes](PhyslibBellTests/CircuitAxes.lean) gives an example where
testing only the textbook settings misses a violation. Suppose each
qubit has an independent phase flip of probability p and no other error.
Write v = (1 − 2p)². For the original angles the full table admits a
local model iff v ≤ √2 − 1. Keeping Alice's Z and X settings and using
Bob's angles ±arctan v attains the unrestricted optimum 2√(1 + v²).
At p = 1/4 the original table is local and the retuned one violates.
A circuit executed on one processor supplies no spacelike separation
argument. Choose the settings before using the data for the test.

### Recorded trials

[PlatformTest](PhyslibBellTests/PlatformTest.lean) and
[PlatformExamples](PhyslibBellTests/PlatformExamples.lean) apply one
statistical argument to four designs. Prespecify one row. With the same
conditional uniform local null and herald rules as above, the probability
of ever reaching 20 is at most 5%. Under the corresponding alternative,
if enough heralds arrive almost surely, the probability of no crossing
by the given live count is at most 5%.

| Design | Win floor given a live trial and the full past | Stake | Live count |
| --- | ---: | ---: | ---: |
| Ideal, all equivalent tables | cos²(π/8) | 3/10 | 349 |
| Noisy circuit example | 0.810214 | 1/6 | 1,129 |
| Φ⁺ photon path or polarisation | 0.81 | 1/6 | 1,137 |
| Ramsey fluorescence at score ≥ 2.2 | 31/40 | 17/250 | 6,939 |

Each floor follows from a model of the full table with uniform setting
pairs. The conditional theorem also permits changes with history if the
floor holds at every live step. An observed average by itself is
insufficient. For a calendar deadline add the chance of receiving too
few heralds. These counts concern the reciprocal-moment bound with one
fixed stake. They are not minimum experimental sample sizes.

* The [circuit calibration](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/54)
  uses 1.99% decay, 1% Z flips, 1% depolarisation and readout errors
  of 1% or 2% according to the true bit, independently on each wire.
* The [photon calibration](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/26)
  uses one pair, visibility 98%, routing errors 0.5% and 0.8%,
  efficiencies 97% and 95% and background probabilities 0.01% and
  0.02%. The two phase budgets are 20 and 30 milliradians for paths,
  or 10 and 15 milliradians for linear analyser angles. The source
  and detectors differ from the 21,745-pair Eberhard example above.
* [FluorescenceGates](PhyslibBellTests/FluorescenceGates.lean) and
  [FluorescenceBell](PhyslibBellTests/FluorescenceBell.lean) derive a
  binary readout from photon counts. One click in either of two
  20-lifetime gates separated by 10 suffices. The efficiency is 1/2,
  the background and shelf return rates are 1/2000 per lifetime, survival
  is 99% and transfer fails for 1% or 2% of surviving atoms. A failure
  leaves background alone. Assume state-selective transfer to the
  specified cycling or shelved input and independent local readouts
  given the ports. The bound allows a finite recoil model, cycling
  detuning within 1/30 of −1/2 and total phase error up to 0.2 radians.

The statistical bridge uses the registered bits. Gate calibration and
the mapping of physical events to complete, causally separated records
remain experimental assumptions. The example time units in the nominal
layout do not set the physical gate lengths.

[PhotonMinimum](PhyslibBellTests/PhotonMinimum.lean) and
[ScoreBudget](PhyslibBellTests/ScoreBudget.lean) check the minimum counts
at the photon and fluorescence **floor probabilities**. The two circuit
minima use their particular calibrated laws. Searching across several
monitors after looking at the data needs a separate error allocation.

## Additional hardware and calibration drift

[Hardware](PhyslibBellTests/Hardware.lean) links batch 2 of the
[roadmap](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51).
In `ideal_laws`, every input and output pair has the same probability
as in the ideal circuit. Use the bit conventions below before comparing
tables. The real instruments can have different marginal probabilities.

| Implementation | Preparation and analysis | Calibration used in `Hardware.Model` |
| --- | --- | --- |
| [Active time bins](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/27) | A coherent early–early and late–late pair. Delay the early arm by one bin and recombine both modes. | Use the path calibration above, including 20 and 30 mrad phase errors. Count a designated port click as true even on a double click. Every other outcome gives false. |
| [Frequency bins](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/27) | Opposite frequencies. Reverse Bob's conversion phase and its error to recover the same law. | Same errors and bit rule as active time bins. Both bin analysers assume lossless two-mode transformations before the specified noise. |
| [Trapped ions](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/56) | A blue sideband on Alice and a red sideband on Bob. Start in the motional ground state, isolate the resonant doublets and neglect heating. Use the same equatorial carrier rotation in both motional sectors. | Half-areas within 0.05 and 0.10 radians of π/4 and π/2. Survival 99% on each arm. Given survival, bright and dark trigger probabilities 98% and 1%. A trigger gives false, all else including loss gives true. |
| [Rydberg atoms](../../PhyslibColdAtoms/Measurement/RydbergLoss.lean) | Sequential π/2 and π square pulses, compensated phase, coherent transfer and equatorial analysis. A shared independent fair bit reverses both ports before the local loss rule. | Absolute interaction shift at least ten times the Rabi angular frequency. Independent port-independent survival at least 98% per arm. Only survival in logical port zero gives false. |
| [Superconducting qubits](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/55) | Prepare Φ⁺, wait, then measure along the original circuit axes. Independent two-level idles with zero-temperature relaxation and exponential dephasing. | Each wait is at most 2% of both T₁ and T₂, with T₂ ≤ 2T₁. Computational zero gives false before symmetric confusion of at most 1% per wire. Include every assignment. |

For the Rydberg preparation, the dimensionless shift B is measured
in units of the Rabi angular frequency. The ideal example uses a
coherent revival at B = √3. The noisy example uses B = √120, with
conditional double-excitation probability 1/121. In the coherent state
at B = 3/4, free projective axes permit a violation while every equatorial
phase scan falls short. See [RydbergBell](../../PhyslibColdAtoms/Measurement/RydbergBell.lean).
A similar choice matters for transmons. With T₂ = 2T₁ and perfect readout
at 72% excited-state survival, switching from the standard settings to
the equator gives 1.44√2 instead of a local table.

### Why keep all heralds

`Hardware.selection` compares two joint filters. With passive matched
Franson delays, the central half of the data gives 2√2 while all port
pairs give √2. Two local stations sharing three fair bits can reproduce
the entire three-peak histogram including both outputs. This concerns
relative delays only. With Rydberg survival 80% on each arm at B = √3,
the retained 64% of pairs also give the ideal table. The local model in
this case covers the complete **binary** record after assigning loss.
It makes no assertion about all nine loss-resolved outcome pairs.

### One monitor chosen in advance

[HardwareDrift](PhyslibBellTests/HardwareDrift.lean) compares the
conditional distribution of the sixteen joint setting and output records
at each live trial, given the past, with a calibrated model sampled
using uniform setting pairs. The reference can change with history.
The comparison must hold before seeing the current settings and outcomes.

| Additional total variation allowed | Conditional win floor | Stake | Live trials for at most 5% misses |
| --- | ---: | ---: | ---: |
| 0 | 81% | 1/6 | 1,137 |
| 7/200 | 77.5% | 17/250 | 6,939 |

Total variation is half the sum of absolute differences over all sixteen
joint probabilities. The second row allows changes to the setting law
as well as detector errors **under the alternative**. The
[sharp bound](PhyslibBellTests/RecordVariation.lean) uses only the 81%
floor. An individual design can have more margin. Each row assumes
enough heralds almost surely and uses threshold 20. These counts are
minimal for the fixed-stake reciprocal bound at the listed floors.

For either prespecified row, `PlatformTest.false_alarm` bounds the
probability of ever crossing 20 by 5% under its separate causal local
null with conditionally uniform settings. The two rows share no automatic
multiple-testing guarantee. Actual calibration, herald integrity,
unbiased settings under the null and causal separation need supporting
evidence. A shared bus or a common processor cannot establish separation.

## Hybrid systems and waiting time

[Three complete laws](PhyslibBellTests/Hybrid.lean) compare the same
sixteen conditional cells in local frames where equal output bits win
except at settings (1,1). The ideal laws equal the circuit law, with
score 2√2. Choose the experiment and monitor before taking data.

| Preparation and analysers | Worked example and control |
| --- | --- |
| [Atom and photon](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/28) with spin and polarisation analysers | A 45:55 branching ratio and 99% overlap amplitude give Bell fidelity above 99% after phase compensation. For coherence c the ideal spin and optical axes attain 2√(1+c²). Orthogonal residual states make all such tables local. The noisy test uses equatorial axes, 99% atom survival and 96% optical efficiency. |
| [Remote atoms](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/29) with a balanced splitter and equatorial spin analysis | Independent transmissions of 80% and 50%, squared overlap 99%, and a false flag on 1/600 of losses give 100 true flags and one false flag per 1,000 attempts in expectation. False flags contribute maximally mixed atoms. Corrected fidelity is 399/404 and transverse visibility is 99/101. Distinguishable packets give a local equatorial control. |
| [Corrected repeater](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/58) with Z and X versus their bisectors | Each ideal Bell measurement has four equiprobable results. Correct the announced Pauli frame before choices. Four independent 97% Werner links give visibility v = 0.97⁴ and fidelity (1+3v)/4. With ideal endpoint spin readout the optimum is 2√2 v. Eleven links still violate at this calibration. Twelve give a local table. |

The atom–photon experiment registers every preparation. A fluorescence
trigger or a click in optical port zero gives +1, including a double
click at the photon receiver. All other results give −1, including
silence. The remote atoms use the same fluorescence convention, with
bright and dark trigger probabilities (0.99, 0.01) and (0.98, 0.01).
Every remote or repeater flag is announced before settings. Keep every
such record. The repeater assumes lossless spin readout and that
successful heralds preserve the specified independent link errors.

### Attempts versus live trials

All three examples win at least 81% of uniform games conditional on a
live trial. [The monitor](PhyslibBellTests/HeraldRate.lean) stakes 1/6
on each live trial and leaves its capital unchanged otherwise. With
independent attempts and herald probability s, the chance of missing
20 throughout n attempts is at most 20 (1 − 23s/4375)ⁿ.

| Experiment | Herald probability per attempt | Attempts for a 5% bound | Link ticks |
| --- | ---: | ---: | ---: |
| Atom and photon | 1 | 1,137 | — |
| Remote atoms | 101/1000 | 11,281 | — |
| Repeater, simultaneous | (1/2)⁴ (4/5)³ | 35,613 | 35,613 |
| Repeater, perfect storage for four ticks | (15/16)⁴ (4/5)³ | 2,879 | 11,516 |

The [waiting model](PhyslibBellTests/RepeaterWait.lean) starts each
epoch empty. Each elementary link independently succeeds with probability
1/2 per tick. All three independent swap flags must succeed, each with
probability 4/5. The tick comparison excludes reset and swap time.
[Exact budgets](PhyslibBellTests/HeraldBudget.lean) give the first counts
satisfying this sufficient inequality. The actual crossing may come
sooner. [HybridCalendar](PhyslibBellTests/HybridCalendar.lean) applies
the bound and gives the separate anytime false-alarm guarantee under a
causal local null with conditionally uniform settings. If the source
drifts, `Hybrid.drift` uses 1,137 live trials, conditional calibration
and almost sure arrival of enough heralds. It gives no fixed deadline.

### Testing source independence

The [network test](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/57)
retains all four middle outcomes at a third station. For the symmetric
family of visibility v the minimum total variation between a finite
local source law and the product of its own marginals is max(0, v − 1/2).
This distance concerns hidden causes. The calibration distance above
concerns observed records.

In `Hybrid.separation` each network edge retains its bit with probability
4/5 and otherwise replaces it with a fair coin. Visibility is 16/25,
so the sources need at least 7/50 dependence. Sharing a mode bit with
probability 7/25 attains that cost. In a separate experiment two
independent Werner links of visibility 4/5 give a **local** corrected
endpoint table at that same visibility product. The tests have
different outputs, causal assumptions and locality criteria.

## Continuous variables

[The comparison](PhyslibBellTests/ContinuousVariables.lean) uses the same
two-mode squeezed vacuum for both measurements. There is one pair of
modes, a phase-zero pump and vacuum variance 1/2 in oscillator units.
[The position wavefunction](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/30)
is the Hermite sum of the number-state solution. Use uniform, independent
setting bits and report a decision at each station on every live trial.
Equal bits win except at settings (1,1).

| Measurement | Exact result | Example |
| --- | --- | --- |
| [Homodyne binning](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/32) | All measurable local binary kernels, including stochastic decisions, are local when the analogue laws have the calculated Weyl characteristic functions. Constant answers attain the maximum 2. | At squeeze log(1+√2)/2, phases 0 and π/2 versus −π/4 and π/4 give sign correlations 1/3, 1/3, 1/3 and −1/3. The score is 4/3 and the win probability is 2/3. |
| [Displaced parity](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/31) | Every nonzero squeeze admits a violation for ideal readout. The vacuum is local. The sharp supremum over finite squeezes and all centres is (8/3)·3^(−1/8), strictly between 2.32449 and 2.32450. | At r = log 2 let h = √(log(32/31)/2). Alice uses centres −h and 3h, Bob uses h and −3h. The ideal score is (31/32)⁴ + 2(31/32)⁵ − (31/32)³⁶, approximately 2.26829. |

The [real-centre construction](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/33)
approaches the supremum as squeezing grows. No finite experiment in
this family attains it, even allowing [position and momentum shifts](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/34).
The bound applies to this state and measurement family. It imposes no
restriction on other non-Gaussian measurements.

### Registering the two bits

Use false for +1 and true for −1. The optical models supply the two
**assigned** bits to the register. A local encoder sends a designated
tag precisely for a true bit. These tags carry the decision after
analysis. Raw photon counts are not tags in this encoding.

* The sign bin includes a zero reading in +1. In a separate control
  Alice always measures position and Bob momentum. With independent
  90% and 80% readout efficiencies and misses assigned −1, the score
  is 1/25. A missing reading therefore needs an explicit local −1
  decision if using the gate encoder.
* In the parity example even, including zero photons, gives +1.
  Odd gives −1. Independent loss of an entire parity record **after**
  analysis also gives +1. This assumption does not model absorption
  of individual photons before analysis. At two thirds retention on
  both arms, the assigned table is local. Selecting only double
  successes recovers the violating ideal table and changes the test.

### Evidence under drift

The finite parity example wins at least 78.1% of uniform games when
the two retention rates are at least 99% and 99.5% respectively. Its
joint distribution of settings and outcomes is at least 31/1000 in
total variation from every local table with uniform choices, including
any calibrated homodyne binning.

[QuadratureEvidence](PhyslibBellTests/QuadratureEvidence.lean) uses
one prespecified stake of 17/250 and threshold 20. The two hypotheses
are separate.

* **False alarm.** For conditionally uniform homodyne records, the
  chance of ever reaching 20 is at most 5%, even with history-dependent
  squeeze, phases and binning. The same guarantee holds under the
  causal local null of the registered experiment.
* **Power.** Compare the conditional law on each live trial, given
  the past, to a parity reference with the stated retention rates.
  A distance of at most 3/500 in total variation on the sixteen records
  leaves a win floor of 31/40. If enough heralds arrive almost surely,
  the chance of missing 20 through 6,939 live trials is at most 5%.
  The reference may change with the past.

A herald must precede the settings. A failed measurement on a live
slot cannot cancel it. These are model guarantees. An experiment must
still justify calibration, herald timing and causal separation.

## Identical particles

Each station controls its own modes. Its two binary measurements must
commute with the **total number at that station**, including any local
reference. The tensor factors label stations, not individual particles.
The score uses the same minus sign at setting pair 11 as the other tests.

### What makes the entanglement accessible

[IdenticalParticles](PhyslibBellTests/IdenticalParticles.lean) connects
the two routes to the same recorded trial.

* **One mode per side.** With no reference, the single delocalised
  particle and its incoherent mixture give the same probabilities.
  Every allowed table is local. In the general finite pure-state
  criterion the input is a Schmidt expansion in local number bases.
  A violation is possible exactly when two nonzero coefficients have
  the same pair of local numbers.
* **Two copies.** Supply two orthogonal pairs of modes, each carrying
  one excitation with probability r of being at Alice. At each station
  rotate the two one-particle states, correcting the fermionic exchange
  sign at Bob if needed. The sector with one excitation on each side
  has weight w = 2r(1 − r). Both outer sectors report (+1,+1).
  With equal phases and balanced splitting the full score is 1 + √2.
  The conditional one-per-side score alone would be 2√2.
* **One boson and local references.** Use a flat superposition from
  zero to N at Alice and zero to M at Bob. Average the product references
  over a common phase. The total state respects global number conservation.
  Both singleton boundaries of the local measurement use the probabilities
  of the corresponding input column. Here w = 1. Allow any finite
  relative-phase distribution. After a fixed phase
  contrast v is N/(N+1) times M/(M+1) times the magnitude
  of the mean relative phasor. A nonzero v is necessary and sufficient
  for some allowed binary measurement to violate. A hidden fair sign or
  independent uniform phase averages give local controls. A known phase
  error can be corrected.

The quantitative optima assume the indicated within-sector controls.
For the reference example, the superpositions of adjacent occupations
are bosonic. There is no assumption of a fermion parity reference.

### Counting every record

[ModeCopies](PhyslibBellTests/ModeCopies.lean) and
[IdenticalParticles](PhyslibBellTests/IdenticalParticles.lean) give the
five designs below. A π slip occurs before analysis, independently at
each copy or reference. Its probability ε multiplies the contrast for
the pair by (1 − 2ε)². No analyser sees the hidden error bits.

| Preparation | Split or cut-offs | ε | w | v |
| --- | --- | --- | --- | --- |
| Two copies | r = 1/2 | 0 | 1/2 | 1 |
| Two copies | r = 1/4 | 0 | 3/8 | 1 |
| Two copies | r = 1/2 | 1% | 1/2 | 2401/2500 |
| Shared reference | N = M = 9 | 0 | 1 | 81/100 |
| Shared reference | N = M = 9 | 1% | 1 | (81/100)(2401/2500) |

Alice measures Z and X. Bob uses angles ±arctan v from Z in the
same logical plane. Before readout loss S = 2(1 − w) + 2w√(1 + v²).
The retained bits have signs +1 for false and −1 for true. A missing
or ambiguous local report gives +1. In the calibration model these
failures are independent between stations and independent of settings
and ideal outcomes. They concern whole records after analysis.

[ModeReadout](PhyslibBellTests/ModeReadout.lean) sums all four patterns
of available bits. With retention probabilities p and q the tuned score
is 2 + 2w((1 + √(1 + v²))pq − p − q). A strict violation needs w > 0
and a positive bracket. Below or at the threshold, all permitted angles
in this family give a local table. At p = q = 1/2 every design above
looks violating on double successes alone, while every assigned law is
local. A live slot always contributes its two assigned bits.

### Sequential evidence

[ModeEvidence](PhyslibBellTests/ModeEvidence.lean) uses the single
prespecified stake 17/250 and threshold 20. Each design has S ≥ 2.3
before record failures. At p ≥ 99% and q ≥ 99.5%, the assigned table
wins at least 78.1% with uniform settings. The reference law may change
with the observed past.

* For power, allow conditional total variation of at most 3/500 on the
  **whole** setting and outcome record. The win floor remains 31/40.
  If 6,939 live trials arrive almost surely, the chance of missing the
  threshold through that count is at most 5%.
* Under the separate conditional null of uniform settings and a local
  table, the chance of ever crossing is at most 5%. The existing causal
  null gives the same guarantee. Independent streams realise both the
  calibrated example and local control laws.

Only a missing pre-choice herald skips a slot. Physical isolation,
setting independence, reference preparation, timing and calibration
still require experimental evidence. The five designs share one test
rule. The guarantee does not cover choosing the best of five runs.

## Many-body tests

The two experiments ask different questions. The first asks whether
one hidden assignment explains all ten spins at once. The second asks
whether two separated clouds admit a local model for their two binary
readouts. Both use a fresh, uniform pair of setting bits in the
reference experiment. Prespecify one test and its stopping rule.

### Collective spin

[The collective inequality](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/62)
uses a single distribution of particle counts and two answers per
particle, independent of the settings. A particle can use its own
setting. The sums include **ordered distinct pairs**. The particle count
can fluctuate across preparations in the hidden model, with mean N.

    W = −2 S₀ + S₀₀/2 − S₀₁ + S₁₁/2 + 2 N ≥ 0.

The null is stronger than locality between laboratories. If two spins
in one laboratory can use each other's settings, a three-spin model
can score −2 with no communication between laboratories.

For common axes cX ± sZ, write X and Z for the means of the Pauli sums
and ZZ for the second moment of the Z sum, including self terms. At
Z = 0 and 0 ≤ X ≤ N some unit axis pair in this family violates the
bound exactly when ZZ < (N − √(N² − X²))/2.

[The ten-spin preparation](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/63)
has amplitude 1, 3 or 1 divided by √2688 on each string with 4, 5 or 6
down spins respectively, and zero elsewhere. All 90 ordered reduced
states agree. The Pauli moments are X = 45/8, Z = 0 and ZZ = 5/8.
Mixing with white noise leaves signal fraction v. Each pair admits a
CHSH-local table for any two projective spin settings per side.
The collective minimum in the common-axis family is 20 − 327v/16,
attained at c = 3/10 and s = √91/10. It detects v > 320/327.

| Signal fraction | W at the calibrated axes | Interpretation |
| ---: | ---: | --- |
| 1 | −7/16 | No common particle-local assignment |
| 99/100 | −373/1600 | Still detected |
| 97/100 | 281/1600 | Inconclusive for particle locality |

[SpinReadout](PhyslibBellTests/SpinReadout.lean) assigns +1 at each
missing or ambiguous readout. For independent retention p at either
spin, independent of the settings and ideal outcomes, the score becomes
p(20 − v(54 + 273p)/16). At v = 99/100, retention 9999/10000 still
gives W ≤ −1/5. At 9/10 the witness no longer detects a violation.
Discarding blanks would change the question.

[CollectiveEvidence](PhyslibBellTests/CollectiveEvidence.lean) considers
one uniformly sampled ordered pair per ten-spin preparation. The two
recorded bits contribute the one-body and pair terms with factors 10
and 90. Counting 90 trials from one preparation would invalidate this
budget. The experiment must justify the sampling and the conditional
record law at every history. The null requires one particle-local model
for those scaled moments and mean count ten at each history. The mean
payoff is −W/420. With stake 1/4200 the probability under that null of
ever reaching 20 is at most 5%. If each conditional W is at most −1/5,
158,760,000 trials suffice for a miss probability of at most 5%. This
conservative budget also applies to independent noisy preparations.

### Two separated spinor condensates

The [cat state](../../PhyslibColdAtoms/Measurement/CondensateBorn.lean)
superposes all spins up at both stations and all spins down, with
relative amplitude ±exp(−iφ). The signs have weights (1 ± V)/2. For
positive local populations N, M and uniform equatorial pulses α, β,
the Born probability of counts k, l in the designated ports is

    choose(N,k) choose(M,l) 2^(−N−M)
      × (1 + (−1)^(k+l) V cos(Nα + Mβ + φ)).

Here the stations can control whole clouds. Each makes one local
choice and returns one bit. With a known common phase, Alice divides
her target angle by N and Bob compensates the phase and divides by M.
The ideal parity score has maximum magnitude 2√2 |V|. Conditional on
the two parities, each remaining count can be drawn locally without
the settings. Even [arbitrary binary count rules](../../PhyslibColdAtoms/Measurement/CondensateOptimum.lean)
depending on the local setting can only raise the maximum to
max(2, 2√2 |V|). A constant output attains 2.

Use a finite distribution of populations independent of the settings.
[Two and ten atoms per station](../../PhyslibColdAtoms/Measurement/PopulationFringe.lean)
with equal weights illustrate the cost of ignoring fluctuations. At
unit visibility and zero phase, the two-atom angles give independent
fair bits on average. No fixed angles attain 2√2. Local pre-choice
counts restore every ideal cell if obtaining them leaves the state
intact. A [setting-dependent count filter](../../PhyslibColdAtoms/Measurement/PopulationControl.lean)
can fake CHSH 4 at half retention for every setting pair. A genuine
herald must be fixed before the choices.

[CloudReadout](PhyslibBellTests/CloudReadout.lean) uses one independent
[gate per atom](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/37).
A missing or ambiguous bit is assigned no click. With effective
background probability d and efficiency η, dark and bright gates click
with probabilities d and d + (1−d)η. Each station reports click parity.
An empty station has no gates and gives +1. A lone occupied cloud is
polarised. Set g = (1−d)η and b = 1−2d−g separately at each station.
The two local means are bA^N and bB^M. The correlation is their product
plus gA^N gB^M V cos(Nα + Mβ + φ), omitting the latter term when either
cloud is empty.

[CloudThreshold](PhyslibBellTests/CloudThreshold.lean) proves the sharp
score for this readout with nonnegative biases and visibilities. Average
2 bA^N bB^M + 2√2 gA^N gB^M V over all trials, setting V to zero in
empty sectors. Sharing both counts before the choices cannot improve
on local calibration. The locality criterion applies to the binary
table **after averaging**. Individual count sectors may still violate.

[CloudDesign](PhyslibBellTests/CloudDesign.lean) uses weights 1/10,
9/20 and 9/20 for zero, two and ten atoms per station, V = 99/100
in both occupied sectors, equal efficiencies and zero background.

| Efficiency | Tuned CHSH | Uniform win probability | All trials |
| ---: | ---: | ---: | --- |
| 199/200 | 2.574919 | 0.821865 | Violation |
| 9/10 | 1.180013 | 0.647502 | Local for every choice of parity angles |

[CloudEvidence](PhyslibBellTests/CloudEvidence.lean) allows conditional
total variation 23/500 on the whole setting and outcome record around
the higher-efficiency design. This keeps the win probability at least
31/40. With stake 17/250 and threshold 20, 6,939 live trials suffice
for at most 5% miss probability if they arrive almost surely. Under
the separate null of fresh uniform choices and a conditional local
table, the probability of ever crossing is at most 5%.

Both guarantees are for their specified models. The preparation,
availability of local counts, independence of the gates, isolation
during the choice and readout windows and conditional calibration all
need experimental support. Neither budget is a minimum sample size.
