# Cold atom figures and data

`assets-only` stores figures, data and downloadable files for [physlib_ColdAtoms](https://github.com/TonyXTYan/physlib_ColdAtoms). It has its own root commit and no build workflows. Keep its history separate from the library. Add new commits, never merge or rewrite this branch, and link to a specific commit so that earlier results remain reproducible.

## Many-body Bell tests

[Download the pinned Lean project](scattering/chsh-many-body/physlib-chsh-many-body.zip)
· [226 theorem links](scattering/chsh-many-body/declarations.tsv)
· [Exact replay](scattering/chsh-many-body/replay.py)
· [Checksums](scattering/chsh-many-body/SHA256SUMS)

[Batch 6](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
compares a collective witness on ten spins with CHSH between two
separated condensates. The replay checks all 90 ordered pair states,
independent erasures, the effects of fluctuating atom counts and
resolved detector gates, and both sequential evidence budgets.

Run `python3 -B verify.py --exact-only` inside the extracted
`physlib-chsh-many-body` folder for the offline examples. To build
the proofs, run `lake exe cache get` followed by `python3 -B verify.py`.
The examples use model inputs.

## Identical-particle CHSH tests

[Download the pinned Lean project](scattering/chsh-identical/physlib-chsh-identical.zip)
· [185 theorem links](scattering/chsh-identical/declarations.tsv)
· [Exact replay](scattering/chsh-identical/replay.py)
· [Checksums](scattering/chsh-identical/SHA256SUMS)

[Batch 5](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
compares a single particle without a reference, two coherent copies
and a shared bosonic phase reference. The replay checks number-sector
weights, phase slips, assigned failures and the fixed-stake bound for
6,939 live trials. The guide gives the assumptions for all five designs.

Run `python3 -B verify.py --exact-only` inside the extracted
`physlib-chsh-identical` directory for the offline arithmetic.
For the Lean audits run `lake exe cache get` followed by
`python3 -B verify.py`. The examples use model inputs.

## Continuous-variable CHSH tests

[Download the pinned Lean project](scattering/chsh-continuous/physlib-chsh-continuous.zip)
· [153 theorem links](scattering/chsh-continuous/declarations.tsv)
· [Exact replay](scattering/chsh-continuous/replay.py)
· [Checksums](scattering/chsh-continuous/SHA256SUMS)

[Batch 4](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
compares homodyne binning and displaced parity on the same squeezed
source. The replay checks the sign-bin ranks, the parity cells, phase
rotations, missing records and the sharp supremum. The guide gives
the readout conventions and the conditional calibration allowance
for a 6,939-live-trial test.

Run `python3 -B verify.py --exact-only` inside the extracted
`physlib-chsh-continuous` directory for the offline arithmetic.
For the Lean audits run `lake exe cache get` followed by
`python3 -B verify.py`. The examples use model inputs.

## Hybrid CHSH tests and waiting time

[Download the pinned Lean project](scattering/chsh-hybrid/physlib-chsh-hybrid.zip)
· [158 theorem links](scattering/chsh-hybrid/declarations.tsv)
· [Exact replay](scattering/chsh-hybrid/replay.py)
· [Checksums](scattering/chsh-hybrid/SHA256SUMS)

[Batch 3](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
compares an atom and a photon, remotely heralded atoms and quantum
repeaters. The examples check the full recorded laws, Bell fidelity,
unequal readouts and source dependence. The repeater calculation
compares simultaneous links with four ticks of perfect storage.
The guide distinguishes the three-party network from the corrected
two-party tests and states the assumptions for the waiting budgets.

Run `python3 -B verify.py --exact-only` inside the extracted
`physlib-chsh-hybrid` directory for offline arithmetic. For the Lean
audit run `lake exe cache get` followed by `python3 -B verify.py`.
The detector and source inputs are model parameters.

## CHSH hardware and calibration drift

[Download the pinned Lean project](scattering/chsh-hardware/physlib-chsh-hardware.zip)
· [128 theorem links](scattering/chsh-hardware/declarations.tsv)
· [Exact replay](scattering/chsh-hardware/replay.py)
· [Checksums](scattering/chsh-hardware/SHA256SUMS)

[Batch 2](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
compares active time and frequency bins, trapped ions, Rydberg atoms and
superconducting qubits. The replay checks the ideal cells, the local
simulation of the Franson peaks and the effect of selecting surviving
atoms. It also checks the change of measurement plane for relaxing
qubits and the total variation allowance on the complete record law.

Run `python3 -B verify.py --exact-only` inside the extracted
`physlib-chsh-hardware` directory for offline arithmetic. For the Lean
audit run `lake exe cache get` followed by `python3 -B verify.py`.
The examples use model inputs. The two trial budgets apply separately
to one prespecified monitor under the assumptions in the guide.

## Physical CHSH implementations

[Download the Lean project and offline checks](scattering/chsh-platforms/physlib-chsh-platforms.zip)
· [278 theorem links](scattering/chsh-platforms/declarations.tsv)
· [Exact replay](scattering/chsh-platforms/replay.py)
· [Checksums](scattering/chsh-platforms/SHA256SUMS)

The [platform roadmap](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
compares polarisation, path, spin, internal states, momentum and circuit
qubits. The replay checks all sixteen ideal probabilities after the
specified angle and label changes. It also checks a circuit example
where changing Bob's settings restores a violation, and four trial
counts for prespecified monitors. All examples use model parameters.

Extract the ZIP and run `python3 -B verify.py --exact-only` in
`physlib-chsh-platforms` for offline verification. To check the Lean
proofs, run `lake exe cache get` followed by `python3 -B verify.py`.
See the enclosed guide for the calibration, heralding and locality
assumptions needed to interpret the bounds.

## Event-ready Bell tests

[Download the Lean review and exact replay](scattering/event-ready-bell/physlib-event-ready-bell.zip)
· [64 Lean declarations](scattering/event-ready-bell/declarations.tsv)
· [Setting tables](scattering/event-ready-bell/data/settings.csv)
· [Time tags](scattering/event-ready-bell/data/slots.csv)
· [Checksums](scattering/event-ready-bell/SHA256SUMS)

The [Bell-test roadmap](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/43)
connects spacelike timing, detector gates, conditional setting probabilities
and monitoring with memory. The archive pins the four libraries and includes
the heralded optical and Bragg tests. All supplied CSV examples are synthetic.

Extract the ZIP and run `python3 -B verify.py --exact-only` inside
`physlib-event-ready-bell` for the offline checks. For the Lean audit run
`lake exe cache get` and `python3 -B verify.py`. The two prespecified rules
use threshold 20 individually. To allow either crossing at 5% overall
under the conditional local null, use `--strategy both` with threshold 40
for each. The README lists the power and timing assumptions.

## Ordered photon records, polarised recoil and detector dead time

[Download the Lean project and replay](laser-cooling/photon-records/physlib-photon-records.zip) · [Moving shelving atom](laser-cooling/photon-records/data/polarised.csv) · [Example calibration](laser-cooling/photon-records/data/recovery.csv) · [Checksums](laser-cooling/photon-records/SHA256SUMS)

Keep the 59 independent count pairs in acquisition order. When the two-empty probabilities are at most 0.0134 for two levels and at least 0.1026 for shelving, a prespecified rule keeps both errors below 4.95%. No deterministic decision on 58 complete pairs can guarantee both 5% caps with those bounds alone. A score using the whole count table reaches both caps at 22 pairs for the example stationary calibration.

Extract the ZIP, enter `physlib-photon-records` and run `python3 verify.py --exact-only`. Use `python3 records.py pairs.csv` for the ordered test. The README explains the timing and angular assumptions, full Lean checks and optional numerical replay. The earlier 60-pair benchmark remains available below.

## Identifying shelving from two empty photon gates

Two stationary emitters average exactly 2.7 registered counts per gate. One can stay dark throughout both gates. In the [combined Lean project and replay](laser-cooling/quiet-windows/physlib-quiet-windows.zip), the decision rule flags shelving when at least three of 60 independently prepared pairs have no counts in either gate. Each error is below 4.683% under the stated models. The two-level bound covers missed recoils and an unbounded momentum grid.

[Counting and memory](laser-cooling/quiet-windows/data/quiet-windows.png) · [Moving atoms](laser-cooling/quiet-windows/data/moving-recoil.png) · [Six tables](laser-cooling/quiet-windows/data) · [Checksums](laser-cooling/quiet-windows/SHA256SUMS)

Extract the ZIP and run `python3 verify.py --exact-only` in `physlib-quiet-windows`. The README gives the full Lean and QMKit checks and the input format for `python3 classify.py pairs.csv`. The four reviews cover [shelving](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/40), [joint counts](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/20), [detectors](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/21) and [recoil](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/125).

## A driven atom, photon counts and laser cooling

The [laser-cooling proof](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/122) uses the [driven atom](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/38) that also underlies [resonance fluorescence](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/19). The [combined Lean project and numerical replay](laser-cooling/driven-atom/physlib-driven-atom.zip) checks all three libraries together. Extract it and start with `physlib-driven-atom/README.md`. The archive includes the proof, a temperature-cap calculator and three independent numerical routes to the count variance.

Three ideal emitters give the same mean count of 25 in 100 lifetimes. Their variances are about 6.41, 18.66 and 26.13. For directed absorption that difference in fluctuations contributes to the recoil variance. For six balanced beams with conditionally uncorrelated kick directions, only the mean count enters.

![Three fluorescence curves start at zero delay with zero coincidence. Count distributions have equal means and different widths.](laser-cooling/driven-atom/data/photon-statistics.png)

[Probabilities](laser-cooling/driven-atom/data/photon-counts.csv) · [Cooling settings](laser-cooling/driven-atom/data/cooling-frontier.png) · [Two-beam friction error](laser-cooling/driven-atom/data/two-beam-bias.png) · [Checksums](laser-cooling/driven-atom/SHA256SUMS)

Run `python3 verify.py --exact-only` in the extracted folder for the offline check. Use `python3 design.py --cap 3/4 --lifetimes 100` for the example with a temperature ceiling. The README gives the full Lean audit and identifies the QMKit revision for replaying the numerical checks.

## Hard-sphere scattering

For the radial shell beam in [pull request #91](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/91), numerical integration puts a crossing of the 1/8 relative error threshold near model time 45.977. The [Lean proof](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/ee20a7cd5af0aee77c3476a49499ee7b458ae660/PhyslibColdAtoms/Scattering/RadialSettling.lean) guarantees the error stays at or below 1/8 for every time from 88 onwards.

![The calculated relative error crosses 1/8 near time 46. The proved upper bound is below 1/8 from time 88 onwards.](scattering/radial-settling/settling-bound.png)

- [Chart](scattering/radial-settling/settling-bound.png)
- [Numerical estimates and upper bounds at 200 model times](scattering/radial-settling/comparison.csv)
- [Reproduction archive](scattering/radial-settling/physlib-radial-settling.zip) with the derivation, two numerical methods, convergence checks, tests and plotting script. Extract the archive and follow `physlib-collision/README.md`.

## All incident pairs in the transverse Bell test

At the minimum joint fraction of 1/2300 and a joint score above 2.054, a violation survives up to about 6.905 one-sided admissions per million incident pairs. With known total momentum the local filters agree exactly. With a spread the joint score needs a separate justification. See [pull request #93](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/93) for the proofs and assumptions.

![The lower bound on S decreases as one-sided admissions increase.](scattering/every-pair/margin.png)

[Chart](scattering/every-pair/margin.png) · [Data](scattering/every-pair/comparison.csv) · [Reproduction archive](scattering/every-pair/every-pair.zip)

Extract the archive and follow `every-pair/README.md` to regenerate the chart and data.

## A fixed Bragg kick in two narrow windows

The [Lean proof](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/936133351aa37994993f10fd8ccf3e6bfe4e1c7f/PhyslibColdAtoms/Scattering/EveryBraggPair.lean#L86-L109) gives **S > 2 + 4 × 10⁻¹⁵** for all incident pairs at model flight times from 10⁸ to 10⁹. The [narrow windows](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/936133351aa37994993f10fd8ccf3e6bfe4e1c7f/PhyslibColdAtoms/Scattering/KickWindow.lean) limit the free phase difference from a fixed kick to 0.01 radians over this interval. With opposite momenta the two local filters agree. Pairs outside the windows score +1 on each side and contribute exactly two to the CHSH expectation. The admitted fraction scales the excess above two, so even a tiny positive fraction can preserve a violation.

The model assumes a correlated input, coherent filters and independent square pulses after the collision. The expectation alone gives no experimental event rate or finite-sample guarantee.

![Comparison of the two momentum pairings, a magnified view of the window and the free phase bound from model time 10⁸ to 10⁹.](scattering/bragg-pairs/kick.png)

[Chart](scattering/bragg-pairs/kick.png) · [Data](scattering/bragg-pairs/comparison.csv) · [Reproduction archive](scattering/bragg-pairs/bragg-pairs.zip)

Extract the archive and follow `bragg-pairs/README.md` to regenerate the chart and data.

## One Bragg kick across 901 phase strips

At model time 10⁹, [the 901-strip proof](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/0f7c384ed7b3d18416d618c4b66b1ba289737c8e/PhyslibColdAtoms/Scattering/PhaseStripBell.lean#L88) gives **S > 2 + 1.9 × 10⁻¹¹**. The certified excess is 4,750 times the [central strip guarantee](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/0f7c384ed7b3d18416d618c4b66b1ba289737c8e/PhyslibColdAtoms/Scattering/EveryBraggPair.lean#L124) at that time. The outermost strips reach 90.48% of the detuning limit. All incident pairs count, including rejections and detector misses.

Independent integration of the outgoing reference shell with nominal pulses on 12 rungs gives **S − 2 ≈ 3.70 × 10⁻¹¹** across the 901 strips and **4.11 × 10⁻¹⁴** on the central strip. This ratio is about 901. The proved bounds allow preparation and calibration errors and leave more slack for the single strip. The numerical model omits finite-flight corrections.

![Signed detuning fits inside the calibrated range. The proved lower bound and nominal estimate of the CHSH excess are shown separately for one and 901 strips.](scattering/phase-strips/phase-strips.png)

[Chart](scattering/phase-strips/phase-strips.png) · [Comparison](scattering/phase-strips/comparison.csv) · [All 901 strips](scattering/phase-strips/strips.csv) · [Detector outcomes](scattering/phase-strips/outcomes.csv) · [Reproduction archive](scattering/phase-strips/phase-strips.zip)

Extract the archive and follow `phase-strips/README.md` to check the bound arithmetic, repeat the quadrature and pulse calculation, run the convergence tests and regenerate the files.

## Fixed-count evidence from rare disagreements

At flight time 10⁹, the [901-strip product test](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/cdbf0c6fee6407151718e89dd84e5dece212b1f8/PhyslibColdAtoms/Scattering/BraggEvidence.lean#L132) controls false alarms and misses separately at 5% with **5 × 10¹⁴ incident pairs**. The win-rate guarantee uses 1.07 × 10²⁴. A pair with equal scores leaves the product unchanged. Every trial counts, including rejections.

Choose one test and the sample size before observing the data. Both hypotheses use independent, identically distributed trials with uniform independent settings. The alternative uses the correlated shell, calibrated pulses and independent 85% detection above. These counts are sufficient examples. No minimum count or experimental duration follows.

![Sufficient incident-pair counts for five fixed tests. The product uses fewer pairs in both the one-strip and 901-strip comparisons.](scattering/bell-evidence/evidence.png)

[Chart](scattering/bell-evidence/evidence.png) · [Parameters and error bounds](scattering/bell-evidence/comparison.csv) · [Reproduction archive](scattering/bell-evidence/bell-evidence.zip)

Extract the archive and follow `bell-evidence/README.md` to check the constants, reproduce the error bounds and redraw the chart.

## When only one atom passes its filter

For any source within the [momentum tolerances](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/24fa902c6af847d50d6f8623983d9934010aeb49/PhyslibColdAtoms/Scattering/MomentumSource.lean), [the 901-strip guarantee](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/24fa902c6af847d50d6f8623983d9934010aeb49/PhyslibColdAtoms/Scattering/MixedBell.lean#L124) at time 10⁹ is **S > 2 + 8.5 × 10⁻¹²**. Both detectors are 85% efficient. Neither station needs to know the pair momentum. The bound includes every incident pair.

For the uniform source, a separate calculation with nominal pulses, the outgoing reference shell and 12 rungs estimates **S − 2 ≈ 3.48 × 10⁻¹¹**. The change from the stationary estimate is about 5.86%. Most of the change comes from one-sided admissions. The calculation omits finite-flight corrections and calibration errors.

![Joint gain and the cost of one-sided admissions. The proof uses joint weight as its denominator. The simulation gives the excess on all incident pairs.](scattering/momentum-spread/momentum-spread.png)

[Chart](scattering/momentum-spread/momentum-spread.png) · [Inequalities](scattering/momentum-spread/bounds.csv) · [Nominal model](scattering/momentum-spread/model.csv) · [Detector outcomes](scattering/momentum-spread/outcomes.csv) · [Reproduction archive](scattering/momentum-spread/momentum-spread.zip)

Extract the archive and follow `momentum-spread/README.md` to repeat the arithmetic, source average, convergence tests and plot.

## One phase scan for the whole source

The [observed correlation](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/d8381ed4dd87f5218aa237c818f0483cce596233/PhyslibColdAtoms/Scattering/ObservedFringe.lean#L77) is a single harmonic when the drive and phase error stay fixed on each arm. Three of the four preset correlations and one full detector table [determine all nine cells](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/d8381ed4dd87f5218aa237c818f0483cce596233/PhyslibColdAtoms/Scattering/DetectorFringe.lean) throughout the scan. No sector-dependent phase choice is needed.

For 901 strips at time 10⁹ with the momentum spread above, [the shared-calibration bound](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/d8381ed4dd87f5218aa237c818f0483cce596233/PhyslibColdAtoms/Scattering/ScanBell.lean#L149) is **S > 2 + 1.78 × 10⁻¹¹**. A fixed [product test](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/d8381ed4dd87f5218aa237c818f0483cce596233/PhyslibColdAtoms/Scattering/ScanEvidence.lean#L65) needs at most **5 × 10¹⁴ incident pairs**. With [separate calibrations](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/d8381ed4dd87f5218aa237c818f0483cce596233/PhyslibColdAtoms/Scattering/SeparateCalibration.lean#L78) the guarantee is **S > 2 + 1.36 × 10⁻¹¹** and **9.6 × 10¹⁴** pairs suffice. The two error probabilities are each at most 5% under the respective hypotheses. Preselect a single test and count. Both hypotheses use independent identically distributed trials with independent uniform settings.

![The nominal fringe for the two example sources and proved sufficient sample sizes at the original phase settings](scattering/observed-fringe/observed-fringe.png)

[Chart](scattering/observed-fringe/observed-fringe.png) · [Sufficient counts](scattering/observed-fringe/tests.csv) · [Nominal coefficients](scattering/observed-fringe/contrast.csv) · [Phase scan](scattering/observed-fringe/scan.csv) · [Reproduction archive](scattering/observed-fringe/observed-fringe.zip)

Extract the archive and follow `observed-fringe/README.md` to recheck the proof arithmetic and recover the nominal curves from the earlier nine-cell tables. The plotted phase response uses a truncated 12-rung calculation. The proved counts include the infinite ladders and the stated errors.

## Choosing strip count, flight time and phase width together

For flights from 10⁸ onwards, [101 strips give the greatest coverage at each width](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/36e898b3b07351d3c0a450a3c2ebd09406826d24/PhyslibColdAtoms/Scattering/StripPacking.lean). The [shortest test and the largest guaranteed excess](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/36e898b3b07351d3c0a450a3c2ebd09406826d24/PhyslibColdAtoms/Scattering/OptimalStrips.lean) use different phase half-widths. These are optima for specified sufficient inequalities under shared calibration.

At time 100,580,316 with phase half-width 0.154221775, [26,623,955,333,661 pairs suffice](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/36e898b3b07351d3c0a450a3c2ebd09406826d24/PhyslibColdAtoms/Scattering/StripBenchmarks.lean). This rounded choice allows more than 153 times the original shear in total momentum. Each testing error is at most 5% under the respective hypothesis, with independent trials and uniform independent settings. The baseline row uses the same sharper estimates.

![Flight-time transitions and two distinct optimum widths in the long-flight regime](scattering/strip-optimisation/strip-optimisation.png)

[Chart](scattering/strip-optimisation/strip-optimisation.png) · [Six designs](scattering/strip-optimisation/designs.csv) · [Optima](scattering/strip-optimisation/optima.csv) · [Nominal model](scattering/strip-optimisation/model.csv) · [Reproduction archive](scattering/strip-optimisation/strip-optimisation.zip)

The archive contains a Lean check plus independent rational and numerical calculations. The nominal simulation uses a finite ladder. Only the analytic estimates enter the infinite-ladder proof.

## Joint design at shorter flight times

The [proof](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/a36ae02312c5c29dc0cdfb9861d8468b7f96e4ad/PhyslibColdAtoms/Scattering/TunedRun.lean) uses one strip at time 8208.8. Its residual phase half-width is 0.0256525 radians. The least sufficient count across the three analytic rules is 782,312,311,036 incident pairs. Time 8616.8931632 gives a slightly higher excess floor with the same physical filter. A single count of 800 billion works for every fixed time between 7500 and 10000.

![Trial threshold and all-pair CHSH excess for a full strip](scattering/short-flight/short-flight.png)

[Chart](scattering/short-flight/short-flight.png) · [Five tests](scattering/short-flight/tests.csv) · [Tuning](scattering/short-flight/tuning.csv) · [Geometries](scattering/short-flight/designs.csv) · [Rounded estimates](scattering/short-flight/bounds.csv) · [Nominal model](scattering/short-flight/model.csv) · [Detector outcomes](scattering/short-flight/outcomes.csv) · [Convergence](scattering/short-flight/convergence.csv) · [Finite flight](scattering/short-flight/flight.csv) · [Numerical checks](scattering/short-flight/flight-checks.csv) · [Reproduce](scattering/short-flight/short-flight.zip)

The archive includes an independent rational interval calculation, Lean examples and numerical checks of the finite-time hard-sphere solution. The full-ladder guarantees include every miss and rejection. Truncated ladders and numerical integration enter the illustrative calculation only.

## Earlier flight and tolerances for one strip

[The joint optimum](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/2542c64a4f705ad89534282f4b3388453a714c30/PhyslibColdAtoms/Scattering/RapidRun.lean) is attained at time 1137.88 with phase half-width 0.003555875 radians and a physical shear width of 1/80000. The inverse seventh power estimate puts the least sufficient count across four analytic rules at **724,811,744,430** pairs. With a fresh, unobserved time from any common distribution on [1000,2000], [the same filter](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/2542c64a4f705ad89534282f4b3388453a714c30/PhyslibColdAtoms/Scattering/TimeVariation.lean) permits a fixed count of 730 billion. Allowing a fixed width up to 4% narrower raises this to 760 billion and requires a correspondingly smaller source shear.

![Trial counts for fixed and random times](scattering/fast-settling/fast-settling.png)

[Six tests](scattering/fast-settling/tests.csv) · [Exact bounds](scattering/fast-settling/earlier.csv) · [Nominal model](scattering/fast-settling/earlier-model/model.csv) · [Detector outcomes](scattering/fast-settling/earlier-model/outcomes.csv) · [Finite flight](scattering/fast-settling/earlier-model/flight.csv) · [Reproduce](scattering/fast-settling/fast-settling.zip)

Choose one test before collecting independent identically distributed trials with independent fair settings. Every pair contributes. The archive includes Lean checks, rational interval calculations and a finite-ladder illustration with direct and contour integration. Only the analytic bounds enter the full-ladder proof.

## Checking a custom flight time, strip width and count

The [calculator archive](scattering/strip-calculator/strip-calculator.zip) takes exact decimal or fractional inputs, chooses rational parameters for a fixed-time test, and can write a Lean proof for the specified geometry. The [comparison table](scattering/strip-calculator/comparison.csv) contains fourteen examples. Run the checks against the [Cold Atoms proof revision](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/2542c64a4f705ad89534282f4b3388453a714c30).

![Effect of strip count, width and flight time under the same analytic rule](scattering/strip-calculator/comparison.png)

Under the same seventh-power bound, the original 901-strip geometry gives a sufficient count of 254,530,467,318,328. The one-strip optimum needs 724,811,744,430. Both tests allow the same source, calibration and relative input. The counts compare these sufficient inequalities and include every incident pair.

## Integrated Bragg examples for the three libraries

[Download the Lake project](scattering/bragg-integration/physlib-bragg-flight.zip) · [SHA-256](scattering/bragg-integration/SHA256SUMS) · [Proof map](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/64bbc8feca4933f72426d0d4eb54aabc31acf898/.ai/sessions/2026-12-27-fast-settling/handoff.md)

The project imports Cold Atoms, Quantum Mechanics and Quantum Optics at compatible public revisions. It contains all nine numerical companions, a calculator that writes Lean proofs, 69 downstream declarations and a verification script. The Quantum Optics clock check is independent of the two-atom experiment.

Extract the archive and run `python3 verify.py --exact-only` in the project directory for the offline arithmetic checks. With Git and Lean via elan, use `lake exe cache get` followed by `python3 verify.py` for the full build, revision checks and axiom audit. The first full build needs network access. See the included README for the physical and statistical hypotheses.

## Sharper evidence from the same incident pairs

The [sign test](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/8fff1f9a61107a94c13689cda73ebb12750127d3/PhyslibColdAtoms/Scattering/BellSigns.lean) compares the two possible signs of a change in score. A [calculation on the 36 tallies](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/8fff1f9a61107a94c13689cda73ebb12750127d3/PhyslibColdAtoms/Scattering/SignTable.lean) gives the same decision as processing the ordered records. Prespecify the test and count. Use independent, identically distributed trials and independent fair settings. A missed detection or rejected input scores +1. Every incident pair counts.

![Comparison of sign and product tests in six timing and calibration scenarios](scattering/sharp-evidence/signs.png)

The [minimum across four sign-test estimates](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/8fff1f9a61107a94c13689cda73ebb12750127d3/PhyslibColdAtoms/Scattering/SignRun.lean) is **333,885,285,084 incident pairs**, a reduction of **53.93%** at the same flight time of 1137.88. The phase half-width is 0.003555875 radians. Under the stated source and pulse assumptions with independent 85% detection, the two error probabilities are each at most 5%. With one calibration per arm and an [unknown time on the full interval](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/8fff1f9a61107a94c13689cda73ebb12750127d3/PhyslibColdAtoms/Scattering/SignTiming.lean) the full strip needs 335,713,353,881 pairs.

[Six budgets](scattering/sharp-evidence/signs.csv) · [Individual error intervals](scattering/sharp-evidence/errors.csv) · [Lower comparison](scattering/sharp-evidence/risk.csv) · [Example CSV](scattering/sharp-evidence/example.csv) · [Decision and replay archive](scattering/sharp-evidence/sharp-evidence.zip)

The lower comparison at 1137.88 gives 326,771,369,871 pairs for decisions using the disagreement and positive counts under two matched abstract laws. The numerical crossing uses outward-rounded integer intervals. These tables need not arise from the physical source. The lower comparison does not apply to tests using the full setting and outcome records.

![Two tests across the same strip geometries](scattering/sharp-evidence/comparison.png)

[Fourteen designs](scattering/sharp-evidence/comparison.csv) · [Updated calculator and Lean witnesses](scattering/sharp-evidence/strip-calculator.zip) · [Archive checksums](scattering/sharp-evidence/SHA256SUMS)

The calculator generates proofs for both decisions at a chosen geometry. It retains the product count and multiplier and adds a sign-test count. For a reproduction, use the [pinned proof revision](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/8fff1f9a61107a94c13689cda73ebb12750127d3) and follow the README in each archive.

## Integrated sign-test project

[Download the three-library project](scattering/bragg-integration/physlib-bragg-evidence.zip) · [SHA-256](scattering/bragg-integration/SHA256SUMS) · [Proof revision](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/8fff1f9a61107a94c13689cda73ebb12750127d3)

The updated project contains ten numerical companions, all fourteen strip geometries, the tally reader and 91 downstream declarations for Cold Atoms, Quantum Mechanics and Quantum Optics. After extraction, `python3 verify.py --exact-only` checks the files and reproduces the rational calculations offline. With Lean via elan and Git available, use `lake exe cache get` and `python3 verify.py` for the full build, pin checks and axiom audit. A first build needs network access.

Use `python3 companions/sharp-evidence/tally.py --pairs 40 companions/sharp-evidence/example.csv` for a synthetic threshold tie. The example tests the software. See the included README for the actual prespecified counts and physical assumptions.

These files use the library’s [Apache 2.0 licence](LICENSE).
