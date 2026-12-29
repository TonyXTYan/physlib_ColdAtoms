# PhyslibColdAtoms: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
5831 theorems and 1459 definitions (with structures and instances) in
448 files.
5409 theorems and 1285 definitions (with structures and instances) in
379 files.
5235 theorems and 1269 definitions (with structures and instances) in
337 files.
5359 theorems and 1322 definitions (with structures and instances) in
343 files.
5081 theorems and 1213 definitions (with structures and instances) in
319 files.
5110 theorems and 1230 definitions (with structures and instances) in
321 files.
5096 theorems and 1216 definitions (with structures and instances) in
5097 theorems and 1226 definitions (with structures and instances) in
319 files.

**How to find something**

- By name or keyword: search `docs/declarations.tsv`, one line per declaration with the columns `name`,
  `kind`, `page`, `source` and `summary`. For example `grep -i boost docs/declarations.tsv`.
- By topic: use the list of files below. Each page follows its Lean file from top to bottom.
- By formula: search all pages, for example `grep -rn "Real.sqrt" docs/`.

**How to read an entry**

- The statement in the first code block is printed by Lean from the compiled library, with every variable
  and every hypothesis, also those that the source file declares once with `variable`. It is what is proved.
- `⋯` in a statement stands for a proof that Lean leaves out when it prints, never for a missing hypothesis.
- *Hypotheses* repeats the arguments that are propositions. A structure among the other arguments can carry
  more assumptions: they are the fields shown in its own entry.
- The text above the statement is the docstring from the source, a summary for readers. Where the two
  seem to differ, the statement counts.
- Definitions, structures and instances also show the text that defines them.
- A hypothesis is assumed, not proved. What the library as a whole assumes is in the
  [README](../README.md).

`lake env lean scripts/CheckAxioms.lean` checks that no declaration uses `sorry` or an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

These files are generated: do not edit them. After a change to a statement or a docstring run
`lake build` and then `lake env lean --run scripts/AgentDocs.lean`, and commit the result. CI fails if
they are out of date.

**Files**

`BoseGas/`

- [Bosons in one level as independent clusters](PhyslibColdAtoms/BoseGas/Clusters.md): `PhyslibColdAtoms.BoseGas.Clusters`, 8 theorems, 1 definition
- [Critical temperature and condensed fraction in a harmonic trap](PhyslibColdAtoms/BoseGas/CriticalTemperature.md): `PhyslibColdAtoms.BoseGas.CriticalTemperature`, 11 theorems, 3 definitions
- [The critical temperature of a finite number of atoms](PhyslibColdAtoms/BoseGas/FiniteNumberShift.md): `PhyslibColdAtoms.BoseGas.FiniteNumberShift`, 24 theorems, 2 definitions
- [The grand canonical weights of an ideal Bose gas](PhyslibColdAtoms/BoseGas/GrandCanonical.md): `PhyslibColdAtoms.BoseGas.GrandCanonical`, 15 theorems, 4 definitions
- [Occupation numbers label the states of identical bosons](PhyslibColdAtoms/BoseGas/ManyBosons.md): `PhyslibColdAtoms.BoseGas.ManyBosons`, 10 theorems, 6 definitions
- [Occupation of one level by bosons](PhyslibColdAtoms/BoseGas/Occupation.md): `PhyslibColdAtoms.BoseGas.Occupation`, 18 theorems, 1 definition
- [The sum over states of an ideal Bose gas is a product over its levels](PhyslibColdAtoms/BoseGas/OccupationStates.md): `PhyslibColdAtoms.BoseGas.OccupationStates`, 22 theorems, 2 definitions
- [The saturated number of excited atoms beyond the leading term](PhyslibColdAtoms/BoseGas/SaturatedNumber.md): `PhyslibColdAtoms.BoseGas.SaturatedNumber`, 12 theorems, 1 definition
- [Bose-Einstein condensation of an ideal gas in a harmonic trap](PhyslibColdAtoms/BoseGas/TrapCondensation.md): `PhyslibColdAtoms.BoseGas.TrapCondensation`, 24 theorems, 7 definitions
- [The numbers `ζ(d)` that set the critical temperature](PhyslibColdAtoms/BoseGas/ZetaSum.md): `PhyslibColdAtoms.BoseGas.ZetaSum`, 6 theorems, 1 definition

`ClassicalField/`

- [One atom joins or leaves a mode of a classical field](PhyslibColdAtoms/ClassicalField/AtomExchange.md): `PhyslibColdAtoms.ClassicalField.AtomExchange`, 34 theorems, 6 definitions
- [How averages change in time](PhyslibColdAtoms/ClassicalField/Averages.md): `PhyslibColdAtoms.ClassicalField.Averages`, 4 theorems, 0 definitions
- [Which modes may be treated as a classical field](PhyslibColdAtoms/ClassicalField/ClassicalLimit.md): `PhyslibColdAtoms.ClassicalField.ClassicalLimit`, 8 theorems, 0 definitions
- [Motion without divergence keeps volumes (Liouville's theorem)](PhyslibColdAtoms/ClassicalField/Flow.md): `PhyslibColdAtoms.ClassicalField.Flow`, 17 theorems, 1 definition
- [Noise, damping and the thermal state](PhyslibColdAtoms/ClassicalField/FokkerPlanck.md): `PhyslibColdAtoms.ClassicalField.FokkerPlanck`, 17 theorems, 7 definitions
- [The free energy never rises](PhyslibColdAtoms/ClassicalField/FreeEnergy.md): `PhyslibColdAtoms.ClassicalField.FreeEnergy`, 24 theorems, 4 definitions
- [The thermal state is reached exponentially fast](PhyslibColdAtoms/ClassicalField/Gap.md): `PhyslibColdAtoms.ClassicalField.Gap`, 15 theorems, 3 definitions
- [Pairs and triples of modes in an ideal classical field](PhyslibColdAtoms/ClassicalField/GaussianPairs.md): `PhyslibColdAtoms.ClassicalField.GaussianPairs`, 18 theorems, 5 definitions
- [The classical field without interactions, solved](PhyslibColdAtoms/ClassicalField/IdealModes.md): `PhyslibColdAtoms.ClassicalField.IdealModes`, 22 theorems, 5 definitions
- [Hamilton's equations for the amplitudes of finitely many modes](PhyslibColdAtoms/ClassicalField/ModeSpace.md): `PhyslibColdAtoms.ClassicalField.ModeSpace`, 30 theorems, 8 definitions
- [Integration by parts against a Gibbs weight](PhyslibColdAtoms/ClassicalField/PhaseSpace.md): `PhyslibColdAtoms.ClassicalField.PhaseSpace`, 43 theorems, 5 definitions
- [The projected Gross-Pitaevskii field and its thermal state](PhyslibColdAtoms/ClassicalField/ThermalField.md): `PhyslibColdAtoms.ClassicalField.ThermalField`, 31 theorems, 7 definitions
- [The thermal state under the projected equation, and noise that keeps the number of atoms](PhyslibColdAtoms/ClassicalField/ThermalFlow.md): `PhyslibColdAtoms.ClassicalField.ThermalFlow`, 11 theorems, 3 definitions

`Condensate/`

- [The balance of forces in a trapped condensate, axis by axis](PhyslibColdAtoms/Condensate/AxisVirial.md): `PhyslibColdAtoms.Condensate.AxisVirial`, 14 theorems, 3 definitions
- [Bogoliubov excitations of a uniform condensate](PhyslibColdAtoms/Condensate/Bogoliubov.md): `PhyslibColdAtoms.Condensate.Bogoliubov`, 19 theorems, 6 definitions
- [From a sum over the momenta of a box to an integral](PhyslibColdAtoms/Condensate/BoxSum.md): `PhyslibColdAtoms.Condensate.BoxSum`, 24 theorems, 5 definitions
- [Weakly interacting atoms are in one state](PhyslibColdAtoms/Condensate/Condensation.md): `PhyslibColdAtoms.Condensate.Condensation`, 26 theorems, 4 definitions
- [Sound in a condensate with phenomenological damping](PhyslibColdAtoms/Condensate/DampedSound.md): `PhyslibColdAtoms.Condensate.DampedSound`, 6 theorems, 3 definitions
- [Quantum depletion: density, fraction and momentum tail](PhyslibColdAtoms/Condensate/DepletedDensity.md): `PhyslibColdAtoms.Condensate.DepletedDensity`, 50 theorems, 11 definitions
- [Quantum depletion: atoms outside the condensate at zero temperature](PhyslibColdAtoms/Condensate/Depletion.md): `PhyslibColdAtoms.Condensate.Depletion`, 18 theorems, 6 definitions
- [The Gross-Pitaevskii equation, from the energy](PhyslibColdAtoms/Condensate/GrossPitaevskii.md): `PhyslibColdAtoms.Condensate.GrossPitaevskii`, 37 theorems, 8 definitions
- [Energy of a uniform condensate beyond the mean field](PhyslibColdAtoms/Condensate/GroundEnergy.md): `PhyslibColdAtoms.Condensate.GroundEnergy`, 19 theorems, 5 definitions
- [Small disturbances of a uniform condensate](PhyslibColdAtoms/Condensate/Linearised.md): `PhyslibColdAtoms.Condensate.Linearised`, 15 theorems, 5 definitions
- [The Gross-Pitaevskii energy, from many atoms in one state](PhyslibColdAtoms/Condensate/ManyAtoms.md): `PhyslibColdAtoms.Condensate.ManyAtoms`, 26 theorems, 15 definitions
- [The mean-field limit: no correlated state does better](PhyslibColdAtoms/Condensate/MeanField.md): `PhyslibColdAtoms.Condensate.MeanField`, 53 theorems, 8 definitions
- [One state does at least as well as a mixture](PhyslibColdAtoms/Condensate/MixedStates.md): `PhyslibColdAtoms.Condensate.MixedStates`, 27 theorems, 4 definitions
- [Waves of permanent form: the identity of Jones and Roberts](PhyslibColdAtoms/Condensate/MovingWave.md): `PhyslibColdAtoms.Condensate.MovingWave`, 9 theorems, 4 definitions
- [A pair of zeros at contact](PhyslibColdAtoms/Condensate/PairFold.md): `PhyslibColdAtoms.Condensate.PairFold`, 14 theorems, 5 definitions
- [The pair Hamiltonian of a condensate, from the many-atom Hamiltonian](PhyslibColdAtoms/Condensate/PairHamiltonian.md): `PhyslibColdAtoms.Condensate.PairHamiltonian`, 37 theorems, 14 definitions
- [The ground state of the pair Hamiltonian exists](PhyslibColdAtoms/Condensate/PairedState.md): `PhyslibColdAtoms.Condensate.PairedState`, 36 theorems, 13 definitions
- [Interactions of positive type](PhyslibColdAtoms/Condensate/PositiveType.md): `PhyslibColdAtoms.Condensate.PositiveType`, 21 theorems, 2 definitions
- [A smooth stand-in for the square root at its edge](PhyslibColdAtoms/Condensate/SmoothedProfile.md): `PhyslibColdAtoms.Condensate.SmoothedProfile`, 8 theorems, 2 definitions
- [Static structure factor of a uniform condensate at zero temperature](PhyslibColdAtoms/Condensate/StaticStructureFactor.md): `PhyslibColdAtoms.Condensate.StaticStructureFactor`, 8 theorems, 2 definitions
- [Thomas-Fermi profile of a trapped condensate](PhyslibColdAtoms/Condensate/ThomasFermi.md): `PhyslibColdAtoms.Condensate.ThomasFermi`, 22 theorems, 6 definitions
- [How good the Thomas-Fermi energy is](PhyslibColdAtoms/Condensate/ThomasFermiError.md): `PhyslibColdAtoms.Condensate.ThomasFermiError`, 29 theorems, 8 definitions
- [Weakly interacting atoms in a harmonic trap are in one state](PhyslibColdAtoms/Condensate/TrapGap.md): `PhyslibColdAtoms.Condensate.TrapGap`, 24 theorems, 4 definitions
- [The core of a vortex](PhyslibColdAtoms/Condensate/VortexCore.md): `PhyslibColdAtoms.Condensate.VortexCore`, 9 theorems, 2 definitions
- [Translation of a point vortex dipole](PhyslibColdAtoms/Condensate/VortexDipole.md): `PhyslibColdAtoms.Condensate.VortexDipole`, 6 theorems, 2 definitions
- [A condensate at a hard wall](PhyslibColdAtoms/Condensate/WallProfile.md): `PhyslibColdAtoms.Condensate.WallProfile`, 7 theorems, 2 definitions
- [Following a zero through a finite chain of intervals](PhyslibColdAtoms/Condensate/ZeroChain.md): `PhyslibColdAtoms.Condensate.ZeroChain`, 4 theorems, 0 definitions
- [Local continuation of a simple zero](PhyslibColdAtoms/Condensate/ZeroContinuation.md): `PhyslibColdAtoms.Condensate.ZeroContinuation`, 6 theorems, 0 definitions
- [Counting zeros in a covered region](PhyslibColdAtoms/Condensate/ZeroCoverage.md): `PhyslibColdAtoms.Condensate.ZeroCoverage`, 17 theorems, 1 definition
- [Density curvature at a moving zero](PhyslibColdAtoms/Condensate/ZeroDensity.md): `PhyslibColdAtoms.Condensate.ZeroDensity`, 15 theorems, 5 definitions
- [A unique zero inside a prescribed square](PhyslibColdAtoms/Condensate/ZeroEnclosure.md): `PhyslibColdAtoms.Condensate.ZeroEnclosure`, 13 theorems, 2 definitions
- [Exchanging two simple zeros between identical observations](PhyslibColdAtoms/Condensate/ZeroExchange.md): `PhyslibColdAtoms.Condensate.ZeroExchange`, 12 theorems, 3 definitions
- [A simple zero throughout a time interval](PhyslibColdAtoms/Condensate/ZeroInterval.md): `PhyslibColdAtoms.Condensate.ZeroInterval`, 9 theorems, 1 definition
- [Motion of a simple zero in the plane](PhyslibColdAtoms/Condensate/ZeroMotion.md): `PhyslibColdAtoms.Condensate.ZeroMotion`, 11 theorems, 7 definitions
- [Observing the orientation of a simple zero](PhyslibColdAtoms/Condensate/ZeroObservation.md): `PhyslibColdAtoms.Condensate.ZeroObservation`, 11 theorems, 2 definitions
- [Winding around a simple zero](PhyslibColdAtoms/Condensate/ZeroOrientation.md): `PhyslibColdAtoms.Condensate.ZeroOrientation`, 18 theorems, 6 definitions

`Correlations/`

- [Hanbury Brown and Twiss correlations with finite detector bins](PhyslibColdAtoms/Correlations/DetectorBins.md): `PhyslibColdAtoms.Correlations.DetectorBins`, 11 theorems, 9 definitions
- [Gaussian position resolution in a Hanbury Brown and Twiss measurement](PhyslibColdAtoms/Correlations/GaussianResolution.md): `PhyslibColdAtoms.Correlations.GaussianResolution`, 8 theorems, 1 definition
- [Counting pairs with finite position resolution](PhyslibColdAtoms/Correlations/HBTResolution.md): `PhyslibColdAtoms.Correlations.HBTResolution`, 12 theorems, 9 definitions
- [The back-to-back and collinear peaks of a collision halo](PhyslibColdAtoms/Correlations/HaloPeaks.md): `PhyslibColdAtoms.Correlations.HaloPeaks`, 35 theorems, 11 definitions
- [Hanbury Brown and Twiss correlations of a gas released from a trap](PhyslibColdAtoms/Correlations/TrappedGas.md): `PhyslibColdAtoms.Correlations.TrappedGas`, 35 theorems, 10 definitions

`DiluteGas/`

- [`N` atoms in a box: the energy is at least that of the coupling `4πħ²a/m`](PhyslibColdAtoms/DiluteGas/BoxEnergy.md): `PhyslibColdAtoms.DiluteGas.BoxEnergy`, 18 theorems, 4 definitions
- [The kinetic energy of atoms in a box keeps their wave nearly constant](PhyslibColdAtoms/DiluteGas/BoxGap.md): `PhyslibColdAtoms.DiluteGas.BoxGap`, 25 theorems, 4 definitions
- [`N` atoms in a large box have the coupling `4πħ²a/m`](PhyslibColdAtoms/DiluteGas/BoxLimit.md): `PhyslibColdAtoms.DiluteGas.BoxLimit`, 9 theorems, 2 definitions
- [`N` atoms in a box: a wave that reaches the coupling `4πħ²a/m`](PhyslibColdAtoms/DiluteGas/BoxUpper.md): `PhyslibColdAtoms.DiluteGas.BoxUpper`, 19 theorems, 4 definitions
- [The atoms of a dilute gas in a trap condense](PhyslibColdAtoms/DiluteGas/Condensation.md): `PhyslibColdAtoms.DiluteGas.Condensation`, 14 theorems, 0 definitions
- [Dyson's lemma for many atoms](PhyslibColdAtoms/DiluteGas/DysonLemma.md): `PhyslibColdAtoms.DiluteGas.DysonLemma`, 35 theorems, 13 definitions
- [Dyson's lemma along one ray](PhyslibColdAtoms/DiluteGas/DysonRay.md): `PhyslibColdAtoms.DiluteGas.DysonRay`, 6 theorems, 0 definitions
- [A gas divided into cells](PhyslibColdAtoms/DiluteGas/GasCells.md): `PhyslibColdAtoms.DiluteGas.GasCells`, 14 theorems, 3 definitions
- [A dilute gas has at least the energy of the coupling `4πħ²a/m`](PhyslibColdAtoms/DiluteGas/GasEnergy.md): `PhyslibColdAtoms.DiluteGas.GasEnergy`, 4 theorems, 0 definitions
- [The energy of a dilute gas is that of the coupling `4πħ²a/m`](PhyslibColdAtoms/DiluteGas/GasLimit.md): `PhyslibColdAtoms.DiluteGas.GasLimit`, 14 theorems, 4 definitions
- [A wave of a whole gas with the energy of the coupling `4πħ²a/m`](PhyslibColdAtoms/DiluteGas/GasTrial.md): `PhyslibColdAtoms.DiluteGas.GasTrial`, 23 theorems, 6 definitions
- [The condensate state is bounded and goes to zero far away](PhyslibColdAtoms/DiluteGas/GroundBound.md): `PhyslibColdAtoms.DiluteGas.GroundBound`, 13 theorems, 2 definitions
- [Waves of bounded energy in a trap have a limit](PhyslibColdAtoms/DiluteGas/GroundCompact.md): `PhyslibColdAtoms.DiluteGas.GroundCompact`, 22 theorems, 1 definition
- [The energy of a gas in any trap that grows at infinity](PhyslibColdAtoms/DiluteGas/GroundLimit.md): `PhyslibColdAtoms.DiluteGas.GroundLimit`, 12 theorems, 3 definitions
- [A ground state has no zero](PhyslibColdAtoms/DiluteGas/GroundPositive.md): `PhyslibColdAtoms.DiluteGas.GroundPositive`, 11 theorems, 0 definitions
- [The condensate state exists](PhyslibColdAtoms/DiluteGas/GroundState.md): `PhyslibColdAtoms.DiluteGas.GroundState`, 12 theorems, 1 definition
- [The limit of waves of lowest energy](PhyslibColdAtoms/DiluteGas/GroundWeak.md): `PhyslibColdAtoms.DiluteGas.GroundWeak`, 39 theorems, 5 definitions
- [The number of atoms in a state](PhyslibColdAtoms/DiluteGas/Occupation.md): `PhyslibColdAtoms.DiluteGas.Occupation`, 16 theorems, 2 definitions
- [A wave in a cube with a hole](PhyslibColdAtoms/DiluteGas/OneAtom.md): `PhyslibColdAtoms.DiluteGas.OneAtom`, 8 theorems, 0 definitions
- [How far one atom is from the condensate state](PhyslibColdAtoms/DiluteGas/OneAtomTrap.md): `PhyslibColdAtoms.DiluteGas.OneAtomTrap`, 10 theorems, 0 definitions
- [A wave of two atoms that is exactly one far away](PhyslibColdAtoms/DiluteGas/PairTrial.md): `PhyslibColdAtoms.DiluteGas.PairTrial`, 56 theorems, 7 definitions
- [The wave of a point source, rounded off at the source and cut off far away](PhyslibColdAtoms/DiluteGas/PointSource.md): `PhyslibColdAtoms.DiluteGas.PointSource`, 62 theorems, 18 definitions
- [The average of the soft potential over a cube](PhyslibColdAtoms/DiluteGas/SoftAverage.md): `PhyslibColdAtoms.DiluteGas.SoftAverage`, 18 theorems, 1 definition
- [The field of many point sources is smooth](PhyslibColdAtoms/DiluteGas/SourceField.md): `PhyslibColdAtoms.DiluteGas.SourceField`, 22 theorems, 2 definitions
- [A trapped gas in small cells](PhyslibColdAtoms/DiluteGas/TrapCells.md): `PhyslibColdAtoms.DiluteGas.TrapCells`, 6 theorems, 0 definitions
- [A trap for which the condensate is known](PhyslibColdAtoms/DiluteGas/TrapExample.md): `PhyslibColdAtoms.DiluteGas.TrapExample`, 17 theorems, 3 definitions
- [The energy of a gas in a trap is the Gross-Pitaevskii energy](PhyslibColdAtoms/DiluteGas/TrapLimit.md): `PhyslibColdAtoms.DiluteGas.TrapLimit`, 12 theorems, 4 definitions
- [The energy of a trapped gas from below](PhyslibColdAtoms/DiluteGas/TrapLower.md): `PhyslibColdAtoms.DiluteGas.TrapLower`, 18 theorems, 1 definition
- [A wave of a trapped gas](PhyslibColdAtoms/DiluteGas/TrapTrial.md): `PhyslibColdAtoms.DiluteGas.TrapTrial`, 9 theorems, 2 definitions
- [The energy of a trapped gas from above](PhyslibColdAtoms/DiluteGas/TrapUpper.md): `PhyslibColdAtoms.DiluteGas.TrapUpper`, 10 theorems, 3 definitions
- [Atoms in a trap: taking the condensate out of the wave](PhyslibColdAtoms/DiluteGas/TrapWave.md): `PhyslibColdAtoms.DiluteGas.TrapWave`, 20 theorems, 4 definitions

`Measurement/`

- [Feedback cooling of one oscillator with a noisy detector](PhyslibColdAtoms/Measurement/ColdDamping.md): `PhyslibColdAtoms.Measurement.ColdDamping`, 17 theorems, 2 definitions
- [Damping that comes too late](PhyslibColdAtoms/Measurement/DelayedDamping.md): `PhyslibColdAtoms.Measurement.DelayedDamping`, 6 theorems, 1 definition
- [Following a fluctuating quantity through noisy pictures](PhyslibColdAtoms/Measurement/KalmanFilter.md): `PhyslibColdAtoms.Measurement.KalmanFilter`, 19 theorems, 10 definitions

`Mixtures/`

- [Choosing a cut-off after the coupling and time](PhyslibColdAtoms/Mixtures/AdaptiveCutoff.md): `PhyslibColdAtoms.Mixtures.AdaptiveCutoff`, 3 theorems, 1 definition
- [Growth of the coherent sum in periodic boxes](PhyslibColdAtoms/Mixtures/CoherentBounds.md): `PhyslibColdAtoms.Mixtures.CoherentBounds`, 2 theorems, 0 definitions
- [The joint collision limit with interference](PhyslibColdAtoms/Mixtures/CoherentLimit.md): `PhyslibColdAtoms.Mixtures.CoherentLimit`, 6 theorems, 0 definitions
- [The contribution of large transfers to the coherent phase sum](PhyslibColdAtoms/Mixtures/CoherentLower.md): `PhyslibColdAtoms.Mixtures.CoherentLower`, 2 theorems, 0 definitions
- [Choosing the time, box and cut-off for prescribed velocities](PhyslibColdAtoms/Mixtures/CoherentPowers.md): `PhyslibColdAtoms.Mixtures.CoherentPowers`, 3 theorems, 0 definitions
- [A coherent error estimate for a contact pair](PhyslibColdAtoms/Mixtures/CoherentRemainder.md): `PhyslibColdAtoms.Mixtures.CoherentRemainder`, 8 theorems, 1 definition
- [Scaling of the cost of the coherent sum](PhyslibColdAtoms/Mixtures/CoherentScaling.md): `PhyslibColdAtoms.Mixtures.CoherentScaling`, 5 theorems, 0 definitions
- [Interference in a sum over momentum transfers](PhyslibColdAtoms/Mixtures/CoherentWeight.md): `PhyslibColdAtoms.Mixtures.CoherentWeight`, 4 theorems, 1 definition
- [One-body motion and two-body collisions in a Bose–Fermi mixture](PhyslibColdAtoms/Mixtures/Collisions.md): `PhyslibColdAtoms.Mixtures.Collisions`, 8 theorems, 6 definitions
- [Contact scattering between a boson and a fermion in a periodic box](PhyslibColdAtoms/Mixtures/Contact.md): `PhyslibColdAtoms.Mixtures.Contact`, 10 theorems, 2 definitions
- [Free energy modes excited by a contact interaction](PhyslibColdAtoms/Mixtures/ContactModes.md): `PhyslibColdAtoms.Mixtures.ContactModes`, 5 theorems, 1 definition
- [Exact momentum conservation for contact scattering](PhyslibColdAtoms/Mixtures/ContactMomentum.md): `PhyslibColdAtoms.Mixtures.ContactMomentum`, 2 theorems, 1 definition
- [Norm of the contact interaction for a distinguishable pair](PhyslibColdAtoms/Mixtures/ContactNorm.md): `PhyslibColdAtoms.Mixtures.ContactNorm`, 6 theorems, 2 definitions
- [From the periodic contact Hamiltonian to the collision rate](PhyslibColdAtoms/Mixtures/ContactRate.md): `PhyslibColdAtoms.Mixtures.ContactRate`, 4 theorems, 3 definitions
- [Finite-time scattering in a Bose–Fermi mixture](PhyslibColdAtoms/Mixtures/ContactTransition.md): `PhyslibColdAtoms.Mixtures.ContactTransition`, 6 theorems, 4 definitions
- [Growth of the interaction norm and the perturbation bound](PhyslibColdAtoms/Mixtures/CubeRemainder.md): `PhyslibColdAtoms.Mixtures.CubeRemainder`, 6 theorems, 1 definition
- [The rate coefficient from finite contact Hamiltonians](PhyslibColdAtoms/Mixtures/FiniteRates.md): `PhyslibColdAtoms.Mixtures.FiniteRates`, 11 theorems, 4 definitions
- [Unitary evolution of a mixture at fixed particle numbers](PhyslibColdAtoms/Mixtures/FixedPopulations.md): `PhyslibColdAtoms.Mixtures.FixedPopulations`, 13 theorems, 4 definitions
- [Counting transfers in an energy interval](PhyslibColdAtoms/Mixtures/GapCount.md): `PhyslibColdAtoms.Mixtures.GapCount`, 1 theorem, 0 definitions
- [Collision rates along a sequence of growing periodic boxes](PhyslibColdAtoms/Mixtures/GrowingBoxes.md): `PhyslibColdAtoms.Mixtures.GrowingBoxes`, 19 theorems, 1 definition
- [Cost of the remainder for one incident pair](PhyslibColdAtoms/Mixtures/IncomingCost.md): `PhyslibColdAtoms.Mixtures.IncomingCost`, 7 theorems, 1 definition
- [The golden rule for a single incoming plane wave](PhyslibColdAtoms/Mixtures/IncomingLimit.md): `PhyslibColdAtoms.Mixtures.IncomingLimit`, 3 theorems, 0 definitions
- [A joint limit for the collision coefficient](PhyslibColdAtoms/Mixtures/JointLimit.md): `PhyslibColdAtoms.Mixtures.JointLimit`, 3 theorems, 0 definitions
- [Occupation sectors of a Bose–Fermi mixture](PhyslibColdAtoms/Mixtures/Occupations.md): `PhyslibColdAtoms.Mixtures.Occupations`, 8 theorems, 7 definitions
- [Cost of the phase estimate for a growing box](PhyslibColdAtoms/Mixtures/PhaseBudget.md): `PhyslibColdAtoms.Mixtures.PhaseBudget`, 3 theorems, 2 definitions
- [Bounding the sum of phase weights](PhyslibColdAtoms/Mixtures/PhaseEstimate.md): `PhyslibColdAtoms.Mixtures.PhaseEstimate`, 4 theorems, 0 definitions
- [Joint collision limit with the free phases retained](PhyslibColdAtoms/Mixtures/PhaseLimit.md): `PhyslibColdAtoms.Mixtures.PhaseLimit`, 3 theorems, 0 definitions
- [The phase sum for bounded momentum transfers](PhyslibColdAtoms/Mixtures/PhaseRate.md): `PhyslibColdAtoms.Mixtures.PhaseRate`, 3 theorems, 0 definitions
- [Energy gaps in the contact remainder](PhyslibColdAtoms/Mixtures/PhaseRemainder.md): `PhyslibColdAtoms.Mixtures.PhaseRemainder`, 9 theorems, 2 definitions
- [Four sources of error in the collision coefficient](PhyslibColdAtoms/Mixtures/RateBudget.md): `PhyslibColdAtoms.Mixtures.RateBudget`, 6 theorems, 1 definition
- [Error in the collision rate at finite coupling and time](PhyslibColdAtoms/Mixtures/RateError.md): `PhyslibColdAtoms.Mixtures.RateError`, 16 theorems, 3 definitions
- [Controlling the weak-coupling error as the system grows](PhyslibColdAtoms/Mixtures/ScaledRemainder.md): `PhyslibColdAtoms.Mixtures.ScaledRemainder`, 10 theorems, 1 definition
- [Summing phase bounds about a variable energy](PhyslibColdAtoms/Mixtures/ShiftedPhase.md): `PhyslibColdAtoms.Mixtures.ShiftedPhase`, 3 theorems, 0 definitions
- [Phase sums on a fixed energy interval](PhyslibColdAtoms/Mixtures/SpectralBounds.md): `PhyslibColdAtoms.Mixtures.SpectralBounds`, 3 theorems, 0 definitions
- [The cost of the spectral remainder estimate](PhyslibColdAtoms/Mixtures/SpectralBudget.md): `PhyslibColdAtoms.Mixtures.SpectralBudget`, 3 theorems, 1 definition
- [Squared state error in the scaled collision rate](PhyslibColdAtoms/Mixtures/SpectralCost.md): `PhyslibColdAtoms.Mixtures.SpectralCost`, 4 theorems, 1 definition
- [A bound uniform in the energy gap](PhyslibColdAtoms/Mixtures/SpectralEnvelope.md): `PhyslibColdAtoms.Mixtures.SpectralEnvelope`, 1 theorem, 0 definitions
- [Choosing time and cut-off for an arbitrary weak coupling sequence](PhyslibColdAtoms/Mixtures/SpectralGrowth.md): `PhyslibColdAtoms.Mixtures.SpectralGrowth`, 3 theorems, 1 definition
- [The exact collision coefficient from a bounded energy interval](PhyslibColdAtoms/Mixtures/SpectralLimit.md): `PhyslibColdAtoms.Mixtures.SpectralLimit`, 4 theorems, 0 definitions
- [Spectral error estimates for a contact pair](PhyslibColdAtoms/Mixtures/SpectralPair.md): `PhyslibColdAtoms.Mixtures.SpectralPair`, 1 theorem, 0 definitions
- [Weaker coupling conditions for rounded incident velocities](PhyslibColdAtoms/Mixtures/SpectralPowers.md): `PhyslibColdAtoms.Mixtures.SpectralPowers`, 4 theorems, 0 definitions
- [A uniform error bound for the exact collision coefficient](PhyslibColdAtoms/Mixtures/SpectralRate.md): `PhyslibColdAtoms.Mixtures.SpectralRate`, 3 theorems, 0 definitions
- [Coupling and cut-off scales for the spectral estimate](PhyslibColdAtoms/Mixtures/SpectralScaling.md): `PhyslibColdAtoms.Mixtures.SpectralScaling`, 7 theorems, 0 definitions
- [Uniform convergence of the exact collision rate](PhyslibColdAtoms/Mixtures/SpectralUniform.md): `PhyslibColdAtoms.Mixtures.SpectralUniform`, 1 theorem, 0 definitions
- [The sum of squared phase bounds for a free pair](PhyslibColdAtoms/Mixtures/SquaredPhase.md): `PhyslibColdAtoms.Mixtures.SquaredPhase`, 5 theorems, 0 definitions
- [Energy gaps in a range of momentum transfers](PhyslibColdAtoms/Mixtures/TransferWindow.md): `PhyslibColdAtoms.Mixtures.TransferWindow`, 4 theorems, 0 definitions
- [Uniform convergence of the leading collision rate over a time interval](PhyslibColdAtoms/Mixtures/UniformRate.md): `PhyslibColdAtoms.Mixtures.UniformRate`, 2 theorems, 0 definitions
- [The collision coefficient from exact finite evolutions](PhyslibColdAtoms/Mixtures/WeakContact.md): `PhyslibColdAtoms.Mixtures.WeakContact`, 6 theorems, 2 definitions

`Scattering/`

- [Collisions of every square-integrable packet](PhyslibColdAtoms/Scattering/AllPackets.md): `PhyslibColdAtoms.Scattering.AllPackets`, 20 theorems, 4 definitions
- [How often one atom alone has a selected momentum](PhyslibColdAtoms/Scattering/AloneCount.md): `PhyslibColdAtoms.Scattering.AloneCount`, 18 theorems, 7 definitions
- [How the amplitude of a partial wave changes along a tail](PhyslibColdAtoms/Scattering/AmplitudeFlow.md): `PhyslibColdAtoms.Scattering.AmplitudeFlow`, 27 theorems, 6 definitions
- [A collision keeps the angular momentum, so its wave is smooth across the angles](PhyslibColdAtoms/Scattering/AngularMomentum.md): `PhyslibColdAtoms.Scattering.AngularMomentum`, 9 theorems, 0 definitions
- [The three places of an atom, from its equation of motion](PhyslibColdAtoms/Scattering/AtomPlaces.md): `PhyslibColdAtoms.Scattering.AtomPlaces`, 31 theorems, 27 definitions
- [What is done to one atom of a pair commutes with what is done to the other](PhyslibColdAtoms/Scattering/AtomsApart.md): `PhyslibColdAtoms.Scattering.AtomsApart`, 4 theorems, 1 definition
- [No atoms are lost in the collision](PhyslibColdAtoms/Scattering/AtomsConserved.md): `PhyslibColdAtoms.Scattering.AtomsConserved`, 9 theorems, 0 definitions
- [A solution of the equation solves it on average](PhyslibColdAtoms/Scattering/AverageByParts.md): `PhyslibColdAtoms.Scattering.AverageByParts`, 2 theorems, 0 definitions
- [A collision run backwards](PhyslibColdAtoms/Scattering/Backwards.md): `PhyslibColdAtoms.Scattering.Backwards`, 15 theorems, 1 definition
- [Disjoint copies of a transverse momentum region](PhyslibColdAtoms/Scattering/BallPacking.md): `PhyslibColdAtoms.Scattering.BallPacking`, 1 theorem, 0 definitions
- [The share of the settling error in a transverse ball](PhyslibColdAtoms/Scattering/BallSymmetry.md): `PhyslibColdAtoms.Scattering.BallSymmetry`, 3 theorems, 0 definitions
- [The fraction of a packet in two transverse balls](PhyslibColdAtoms/Scattering/BallWeight.md): `PhyslibColdAtoms.Scattering.BallWeight`, 3 theorems, 0 definitions
- [The flight time from the beam alone](PhyslibColdAtoms/Scattering/BeamFlight.md): `PhyslibColdAtoms.Scattering.BeamFlight`, 2 theorems, 0 definitions
- [The equation of motion of an atom in a pulsed laser beam](PhyslibColdAtoms/Scattering/BeamMotion.md): `PhyslibColdAtoms.Scattering.BeamMotion`, 8 theorems, 5 definitions
- [Equal-cost benchmark for decisions based on two counts](PhyslibColdAtoms/Scattering/BellBenchmark.md): `PhyslibColdAtoms.Scattering.BellBenchmark`, 6 theorems, 4 definitions
- [Binomial averages for signed Bell records](PhyslibColdAtoms/Scattering/BellBinomial.md): `PhyslibColdAtoms.Scattering.BellBinomial`, 17 theorems, 2 definitions
- [Matched score tables for the count benchmark](PhyslibColdAtoms/Scattering/BellBoundary.md): `PhyslibColdAtoms.Scattering.BellBoundary`, 10 theorems, 2 definitions
- [Concentration for the number of changes and for small sign samples](PhyslibColdAtoms/Scattering/BellConcentration.md): `PhyslibColdAtoms.Scattering.BellConcentration`, 3 theorems, 0 definitions
- [Conditioning on the number of disagreements](PhyslibColdAtoms/Scattering/BellConditioning.md): `PhyslibColdAtoms.Scattering.BellConditioning`, 14 theorems, 4 definitions
- [A quadratic bound for conditional sign errors](PhyslibColdAtoms/Scattering/BellEnvelope.md): `PhyslibColdAtoms.Scattering.BellEnvelope`, 3 theorems, 1 definition
- [Averaging a conditional error over the disagreement count](PhyslibColdAtoms/Scattering/BellFluctuations.md): `PhyslibColdAtoms.Scattering.BellFluctuations`, 3 theorems, 0 definitions
- [Averaging Bell records over a common source of variation](PhyslibColdAtoms/Scattering/BellMixture.md): `PhyslibColdAtoms.Scattering.BellMixture`, 3 theorems, 1 definition
- [Evidence from rare disagreements in a Bell test](PhyslibColdAtoms/Scattering/BellProduct.md): `PhyslibColdAtoms.Scattering.BellProduct`, 6 theorems, 2 definitions
- [One recorded pair in a four-setting Bell test](PhyslibColdAtoms/Scattering/BellRecord.md): `PhyslibColdAtoms.Scattering.BellRecord`, 13 theorems, 17 definitions
- [Sign separation at moderate disagreement counts](PhyslibColdAtoms/Scattering/BellSeparation.md): `PhyslibColdAtoms.Scattering.BellSeparation`, 1 theorem, 0 definitions
- [A sufficient incident count from two score estimates](PhyslibColdAtoms/Scattering/BellSignBudget.md): `PhyslibColdAtoms.Scattering.BellSignBudget`, 3 theorems, 1 definition
- [Finite-sample error control for the sign test](PhyslibColdAtoms/Scattering/BellSignErrors.md): `PhyslibColdAtoms.Scattering.BellSignErrors`, 2 theorems, 0 definitions
- [A fixed-count sign test for Bell evidence](PhyslibColdAtoms/Scattering/BellSigns.md): `PhyslibColdAtoms.Scattering.BellSigns`, 2 theorems, 4 definitions
- [A fixed trial count for a CHSH win-rate test](PhyslibColdAtoms/Scattering/BellWinRate.md): `PhyslibColdAtoms.Scattering.BellWinRate`, 4 theorems, 2 definitions
- [A local upper bound for the binomial law](PhyslibColdAtoms/Scattering/BinomialMass.md): `PhyslibColdAtoms.Scattering.BinomialMass`, 2 theorems, 0 definitions
- [A finite Mills bound for the binomial upper tail](PhyslibColdAtoms/Scattering/BinomialMills.md): `PhyslibColdAtoms.Scattering.BinomialMills`, 3 theorems, 2 definitions
- [Finite one-sided binomial evidence bounds](PhyslibColdAtoms/Scattering/BinomialTails.md): `PhyslibColdAtoms.Scattering.BinomialTails`, 6 theorems, 0 definitions
- [Averaging the detector law over total momentum](PhyslibColdAtoms/Scattering/BoostAverage.md): `PhyslibColdAtoms.Scattering.BoostAverage`, 10 theorems, 2 definitions
- [How much Bell excess remains when the filters disagree?](PhyslibColdAtoms/Scattering/BoostBell.md): `PhyslibColdAtoms.Scattering.BoostBell`, 10 theorems, 2 definitions
- [Finite Bell evidence with a spread in total momentum](PhyslibColdAtoms/Scattering/BoostEvidence.md): `PhyslibColdAtoms.Scattering.BoostEvidence`, 7 theorems, 3 definitions
- [Independent Bragg pulses on the two shifted ladders](PhyslibColdAtoms/Scattering/BoostReadout.md): `PhyslibColdAtoms.Scattering.BoostReadout`, 12 theorems, 4 definitions
- [A detector table with two local filters](PhyslibColdAtoms/Scattering/BoostTable.md): `PhyslibColdAtoms.Scattering.BoostTable`, 9 theorems, 3 definitions
- [Joint and one-sided probabilities for moving pairs](PhyslibColdAtoms/Scattering/BoostWeight.md): `PhyslibColdAtoms.Scattering.BoostWeight`, 5 theorems, 2 definitions
- [Local momentum filters at nonzero total momentum](PhyslibColdAtoms/Scattering/BoostedWindows.md): `PhyslibColdAtoms.Scattering.BoostedWindows`, 9 theorems, 6 definitions
- [Bounds for many quantum fields at once](PhyslibColdAtoms/Scattering/BoundedField.md): `PhyslibColdAtoms.Scattering.BoundedField`, 6 theorems, 1 definition
- [Sufficient incident-pair counts for two Bragg Bell tests](PhyslibColdAtoms/Scattering/BraggEvidence.md): `PhyslibColdAtoms.Scattering.BraggEvidence`, 5 theorems, 2 definitions
- [How often do two recorded Bragg scores disagree?](PhyslibColdAtoms/Scattering/BraggTrials.md): `PhyslibColdAtoms.Scattering.BraggTrials`, 6 theorems, 1 definition
- [The leading collision rate in a finite periodic cube](PhyslibColdAtoms/Scattering/BoxError.md): `PhyslibColdAtoms.Scattering.BoxError`, 3 theorems, 2 definitions
- [Taking the large-box limit of the leading collision rate](PhyslibColdAtoms/Scattering/BoxRate.md): `PhyslibColdAtoms.Scattering.BoxRate`, 8 theorems, 2 definitions
- [Bell tests with waves that settle](PhyslibColdAtoms/Scattering/BranchLimits.md): `PhyslibColdAtoms.Scattering.BranchLimits`, 11 theorems, 0 definitions
- [How much `S` changes with the amplitudes of a pair](PhyslibColdAtoms/Scattering/CloseStates.md): `PhyslibColdAtoms.Scattering.CloseStates`, 10 theorems, 2 definitions
- [The collision of a wave packet](PhyslibColdAtoms/Scattering/CollidingPacket.md): `PhyslibColdAtoms.Scattering.CollidingPacket`, 6 theorems, 0 definitions
- [A Bell test on the atoms of a colliding wave packet](PhyslibColdAtoms/Scattering/CollisionBell.md): `PhyslibColdAtoms.Scattering.CollisionBell`, 16 theorems, 5 definitions
- [A Bell measurement during the settling of a collision](PhyslibColdAtoms/Scattering/CollisionClock.md): `PhyslibColdAtoms.Scattering.CollisionClock`, 4 theorems, 1 definition
- [Opposite momenta throughout a collision](PhyslibColdAtoms/Scattering/CollisionParity.md): `PhyslibColdAtoms.Scattering.CollisionParity`, 9 theorems, 0 definitions
- [Shifting a finite band into the lower half-plane](PhyslibColdAtoms/Scattering/ContourShift.md): `PhyslibColdAtoms.Scattering.ContourShift`, 1 theorem, 0 definitions
- [The collision rate of two distinguishable atoms](PhyslibColdAtoms/Scattering/CollisionRate.md): `PhyslibColdAtoms.Scattering.CollisionRate`, 16 theorems, 5 definitions
- [The number of atoms is the same at every time of a collision](PhyslibColdAtoms/Scattering/CountAtAllTimes.md): `PhyslibColdAtoms.Scattering.CountAtAllTimes`, 17 theorems, 2 definitions
- [The coupling `g = 4πħ²a/m` from two atoms](PhyslibColdAtoms/Scattering/Coupling.md): `PhyslibColdAtoms.Scattering.Coupling`, 10 theorems, 1 definition
- [The Bell test on a collision with every pair that the detectors see](PhyslibColdAtoms/Scattering/CrossedCollision.md): `PhyslibColdAtoms.Scattering.CrossedCollision`, 25 theorems, 11 definitions
- [The Bell test on two Gaussian atoms with every pair that the detectors see](PhyslibColdAtoms/Scattering/CrossedGaussianBell.md): `PhyslibColdAtoms.Scattering.CrossedGaussianBell`, 18 theorems, 0 definitions
- [Pairs in all four combinations of the selected momenta](PhyslibColdAtoms/Scattering/CrossedPairs.md): `PhyslibColdAtoms.Scattering.CrossedPairs`, 8 theorems, 2 definitions
- [How many crossed pairs two Gaussian atoms make](PhyslibColdAtoms/Scattering/CrossedShare.md): `PhyslibColdAtoms.Scattering.CrossedShare`, 11 theorems, 0 definitions
- [A free packet that is set to zero near the core](PhyslibColdAtoms/Scattering/CutPacket.md): `PhyslibColdAtoms.Scattering.CutPacket`, 14 theorems, 5 definitions
- [A free packet that is set to zero near the core](PhyslibColdAtoms/Scattering/CutPacket.md): `PhyslibColdAtoms.Scattering.CutPacket`, 10 theorems, 2 definitions
- [Density of relative states in three dimensions](PhyslibColdAtoms/Scattering/DensityOfStates.md): `PhyslibColdAtoms.Scattering.DensityOfStates`, 12 theorems, 2 definitions
- [`S` from the counts of the equation of motion](PhyslibColdAtoms/Scattering/DerivedBell.md): `PhyslibColdAtoms.Scattering.DerivedBell`, 23 theorems, 5 definitions
- [The wave of a colliding pair before its pulses](PhyslibColdAtoms/Scattering/DerivedCounts.md): `PhyslibColdAtoms.Scattering.DerivedCounts`, 20 theorems, 5 definitions
- [`S` near `2√2` from whole trials, with real pulses](PhyslibColdAtoms/Scattering/DerivedTrials.md): `PhyslibColdAtoms.Scattering.DerivedTrials`, 7 theorems, 4 definitions
- [From a strip design to a fixed-count Bell test](PhyslibColdAtoms/Scattering/DesignBell.md): `PhyslibColdAtoms.Scattering.DesignBell`, 6 theorems, 2 definitions
- [Weight and mismatch for a variable strip design](PhyslibColdAtoms/Scattering/DesignBudget.md): `PhyslibColdAtoms.Scattering.DesignBudget`, 3 theorems, 1 definition
- [Quantities to optimise in a moving-source Bell test](PhyslibColdAtoms/Scattering/DesignGains.md): `PhyslibColdAtoms.Scattering.DesignGains`, 9 theorems, 9 definitions
- [Opposite local shifts for a variable strip design](PhyslibColdAtoms/Scattering/DesignOverlap.md): `PhyslibColdAtoms.Scattering.DesignOverlap`, 6 theorems, 1 definition
- [A uniform moving source for every strip design](PhyslibColdAtoms/Scattering/DesignSource.md): `PhyslibColdAtoms.Scattering.DesignSource`, 9 theorems, 2 definitions
- [Phase dependence of all nine recorded outcomes](PhyslibColdAtoms/Scattering/DetectorFringe.md): `PhyslibColdAtoms.Scattering.DetectorFringe`, 4 theorems, 0 definitions
- [A flying atom with the whole electric dipole coupling](PhyslibColdAtoms/Scattering/DipoleAtom.md): `PhyslibColdAtoms.Scattering.DipoleAtom`, 12 theorems, 3 definitions
- [How the atoms spread over the halo](PhyslibColdAtoms/Scattering/Directions.md): `PhyslibColdAtoms.Scattering.Directions`, 24 theorems, 7 definitions
- [The partial waves of all axes leave nothing out](PhyslibColdAtoms/Scattering/DirectionsComplete.md): `PhyslibColdAtoms.Scattering.DirectionsComplete`, 6 theorems, 0 definitions
- [When the higher waves grow at the edge](PhyslibColdAtoms/Scattering/EdgeGrowth.md): `PhyslibColdAtoms.Scattering.EdgeGrowth`, 19 theorems, 1 definition
- [States far from resonance follow the others](PhyslibColdAtoms/Scattering/Elimination.md): `PhyslibColdAtoms.Scattering.Elimination`, 17 theorems, 7 definitions
- [Many energies at late times](PhyslibColdAtoms/Scattering/EnergyAverage.md): `PhyslibColdAtoms.Scattering.EnergyAverage`, 3 theorems, 1 definition
- [The partial waves as functions of the energy](PhyslibColdAtoms/Scattering/EnergyRange.md): `PhyslibColdAtoms.Scattering.EnergyRange`, 9 theorems, 0 definitions
- [Counting lattice sites in a kinetic energy interval](PhyslibColdAtoms/Scattering/EnergyShell.md): `PhyslibColdAtoms.Scattering.EnergyShell`, 4 theorems, 0 definitions
- [The partial waves at a fixed distance as smooth functions of the energy](PhyslibColdAtoms/Scattering/EnergySlopes.md): `PhyslibColdAtoms.Scattering.EnergySlopes`, 18 theorems, 4 definitions
- [The inverse of an energy that is at least one](PhyslibColdAtoms/Scattering/EnergySpace.md): `PhyslibColdAtoms.Scattering.EnergySpace`, 17 theorems, 14 definitions
- [A packet of finite width scattered by a hard sphere](PhyslibColdAtoms/Scattering/EvenPacket.md): `PhyslibColdAtoms.Scattering.EvenPacket`, 12 theorems, 1 definition
- [A finite flight followed by two fixed Bragg kicks](PhyslibColdAtoms/Scattering/EveryBraggPair.md): `PhyslibColdAtoms.Scattering.EveryBraggPair`, 6 theorems, 2 definitions
- [A hard-sphere Bell violation with every incident pair counted](PhyslibColdAtoms/Scattering/EveryPair.md): `PhyslibColdAtoms.Scattering.EveryPair`, 6 theorems, 3 definitions
- [Hard sphere, square well and square barrier](PhyslibColdAtoms/Scattering/Examples.md): `PhyslibColdAtoms.Scattering.Examples`, 22 theorems, 2 definitions
- [Couplings between states with very different energies do little](PhyslibColdAtoms/Scattering/FarCouplings.md): `PhyslibColdAtoms.Scattering.FarCouplings`, 4 theorems, 3 definitions
- [Lasers with a part that turns against the atom](PhyslibColdAtoms/Scattering/FarLasers.md): `PhyslibColdAtoms.Scattering.FarLasers`, 8 theorems, 2 definitions
- [The size of the radial weight in the settling estimate](PhyslibColdAtoms/Scattering/FarOutNorm.md): `PhyslibColdAtoms.Scattering.FarOutNorm`, 3 theorems, 0 definitions
- [The partial waves far away as smooth functions of the energy](PhyslibColdAtoms/Scattering/FarSlopes.md): `PhyslibColdAtoms.Scattering.FarSlopes`, 20 theorems, 9 definitions
- [Couplings that act on the flight between the pulses](PhyslibColdAtoms/Scattering/FieldFlight.md): `PhyslibColdAtoms.Scattering.FieldFlight`, 19 theorems, 4 definitions
- [`S` with couplings on the flight between the pulses](PhyslibColdAtoms/Scattering/FieldFlightBell.md): `PhyslibColdAtoms.Scattering.FieldFlightBell`, 3 theorems, 1 definition
- [The flight time for atoms in the quantum field at all times](PhyslibColdAtoms/Scattering/FieldFlightTime.md): `PhyslibColdAtoms.Scattering.FieldFlightTime`, 9 theorems, 1 definition
- [The quantum field on the flight between the pulses](PhyslibColdAtoms/Scattering/FieldWay.md): `PhyslibColdAtoms.Scattering.FieldWay`, 18 theorems, 2 definitions
- [One fixed filter and test for a range of flight times](PhyslibColdAtoms/Scattering/FlightInterval.md): `PhyslibColdAtoms.Scattering.FlightInterval`, 5 theorems, 2 definitions
- [A flight keeps all scalar products](PhyslibColdAtoms/Scattering/FlightSize.md): `PhyslibColdAtoms.Scattering.FlightSize`, 13 theorems, 1 definition
- [The counts of a pair after a flight of a given time](PhyslibColdAtoms/Scattering/FlightTime.md): `PhyslibColdAtoms.Scattering.FlightTime`, 17 theorems, 7 definitions
- [How long the flights must be](PhyslibColdAtoms/Scattering/FlightTimeBell.md): `PhyslibColdAtoms.Scattering.FlightTimeBell`, 14 theorems, 3 definitions
- [The solutions known point by point are part of the flow](PhyslibColdAtoms/Scattering/FlightsInFlow.md): `PhyslibColdAtoms.Scattering.FlightsInFlow`, 16 theorems, 3 definitions
- [`S > 2√2 - δ` with a force between the atoms at all times](PhyslibColdAtoms/Scattering/ForcedBell.md): `PhyslibColdAtoms.Scattering.ForcedBell`, 7 theorems, 1 definition
- [Several pairs in a trial, for any lasers that are near ideal and with a force between the atoms](PhyslibColdAtoms/Scattering/ForcedTrials.md): `PhyslibColdAtoms.Scattering.ForcedTrials`, 16 theorems, 3 definitions
- [How fast a free packet leaves a place](PhyslibColdAtoms/Scattering/FreeDecay.md): `PhyslibColdAtoms.Scattering.FreeDecay`, 9 theorems, 2 definitions
- [How large a free wave can be](PhyslibColdAtoms/Scattering/FreeEnvelope.md): `PhyslibColdAtoms.Scattering.FreeEnvelope`, 17 theorems, 3 definitions
- [The radial sine integral for a free packet](PhyslibColdAtoms/Scattering/FreeRadial.md): `PhyslibColdAtoms.Scattering.FreeRadial`, 3 theorems, 0 definitions
- [The slopes of a free packet](PhyslibColdAtoms/Scattering/FreeSlopes.md): `PhyslibColdAtoms.Scattering.FreeSlopes`, 10 theorems, 3 definitions
- [The free waves of every angular momentum](PhyslibColdAtoms/Scattering/FreeWaves.md): `PhyslibColdAtoms.Scattering.FreeWaves`, 35 theorems, 6 definitions
- [A Gaussian beam summed over all directions](PhyslibColdAtoms/Scattering/GaussianBeam.md): `PhyslibColdAtoms.Scattering.GaussianBeam`, 2 theorems, 0 definitions
- [The Bell test on a colliding Gaussian packet](PhyslibColdAtoms/Scattering/GaussianBell.md): `PhyslibColdAtoms.Scattering.GaussianBell`, 17 theorems, 0 definitions
- [A Gaussian packet in a collision](PhyslibColdAtoms/Scattering/GaussianPacket.md): `PhyslibColdAtoms.Scattering.GaussianPacket`, 4 theorems, 2 definitions
- [How many pairs a trial may hold, for two Gaussian atoms](PhyslibColdAtoms/Scattering/GaussianTrials.md): `PhyslibColdAtoms.Scattering.GaussianTrials`, 2 theorems, 0 definitions
- [Pulses that are gentle and short enough at once](PhyslibColdAtoms/Scattering/GentleBeams.md): `PhyslibColdAtoms.Scattering.GentleBeams`, 8 theorems, 0 definitions
- [The collision halo of two species](PhyslibColdAtoms/Scattering/Halo.md): `PhyslibColdAtoms.Scattering.Halo`, 19 theorems, 3 definitions
- [The contrast of a Bell test on a collision halo](PhyslibColdAtoms/Scattering/HaloContrast.md): `PhyslibColdAtoms.Scattering.HaloContrast`, 17 theorems, 3 definitions
- [How dense the momenta of two colliding Gaussian atoms are](PhyslibColdAtoms/Scattering/HaloDensity.md): `PhyslibColdAtoms.Scattering.HaloDensity`, 14 theorems, 1 definition
- [The entangled pair that a collision makes](PhyslibColdAtoms/Scattering/HaloPairs.md): `PhyslibColdAtoms.Scattering.HaloPairs`, 25 theorems, 8 definitions
- [A finite wave number and detector efficiencies for the hard sphere](PhyslibColdAtoms/Scattering/HardSphereBell.md): `PhyslibColdAtoms.Scattering.HardSphereBell`, 13 theorems, 3 definitions
- [A sufficient time for a hard-sphere packet](PhyslibColdAtoms/Scattering/HardSphereClock.md): `PhyslibColdAtoms.Scattering.HardSphereClock`, 4 theorems, 3 definitions
- [A numerical settling rate for the unit hard sphere](PhyslibColdAtoms/Scattering/HardSphereRate.md): `PhyslibColdAtoms.Scattering.HardSphereRate`, 2 theorems, 0 definitions
- [The slopes of all partial amplitudes of large angular momentum](PhyslibColdAtoms/Scattering/HighAmplitude.md): `PhyslibColdAtoms.Scattering.HighAmplitude`, 12 theorems, 3 definitions
- [The scattering amplitude at high energy](PhyslibColdAtoms/Scattering/HighEnergy.md): `PhyslibColdAtoms.Scattering.HighEnergy`, 12 theorems, 1 definition
- [What the potential does to a wave below the turning point](PhyslibColdAtoms/Scattering/HighGap.md): `PhyslibColdAtoms.Scattering.HighGap`, 10 theorems, 4 definitions
- [The partial waves of large angular momentum rise up to the turning point](PhyslibColdAtoms/Scattering/HighRising.md): `PhyslibColdAtoms.Scattering.HighRising`, 11 theorems, 2 definitions
- [Waves below the turning point as functions of the energy](PhyslibColdAtoms/Scattering/HighSlopes.md): `PhyslibColdAtoms.Scattering.HighSlopes`, 28 theorems, 7 definitions
- [Summable bounds for all partial waves](PhyslibColdAtoms/Scattering/HighWaveSeries.md): `PhyslibColdAtoms.Scattering.HighWaveSeries`, 15 theorems, 2 definitions
- [The size of a wave of large angular momentum](PhyslibColdAtoms/Scattering/HighWaveSizes.md): `PhyslibColdAtoms.Scattering.HighWaveSizes`, 18 theorems, 0 definitions
- [Waves of large angular momentum](PhyslibColdAtoms/Scattering/HighWaves.md): `PhyslibColdAtoms.Scattering.HighWaves`, 13 theorems, 1 definition
- [All partial waves together](PhyslibColdAtoms/Scattering/HigherWaves.md): `PhyslibColdAtoms.Scattering.HigherWaves`, 23 theorems, 3 definitions
- [An atom with further states](PhyslibColdAtoms/Scattering/JoinedAtom.md): `PhyslibColdAtoms.Scattering.JoinedAtom`, 11 theorems, 3 definitions
- [Detector outcomes for two Bragg pulses at one momentum offset](PhyslibColdAtoms/Scattering/KickDistribution.md): `PhyslibColdAtoms.Scattering.KickDistribution`, 3 theorems, 1 definition
- [The kinetic energies of the two Bragg ladders](PhyslibColdAtoms/Scattering/KickEnergy.md): `PhyslibColdAtoms.Scattering.KickEnergy`, 9 theorems, 1 definition
- [Measurability of a Bragg output across a momentum window](PhyslibColdAtoms/Scattering/KickLimit.md): `PhyslibColdAtoms.Scattering.KickLimit`, 2 theorems, 0 definitions
- [No signalling at a fixed momentum offset](PhyslibColdAtoms/Scattering/KickMarginals.md): `PhyslibColdAtoms.Scattering.KickMarginals`, 2 theorems, 0 definitions
- [A calibrated pulse over a continuum of momenta](PhyslibColdAtoms/Scattering/KickReadout.md): `PhyslibColdAtoms.Scattering.KickReadout`, 12 theorems, 10 definitions
- [Nine recorded outcomes for a pair of Bragg observations](PhyslibColdAtoms/Scattering/KickTable.md): `PhyslibColdAtoms.Scattering.KickTable`, 14 theorems, 6 definitions
- [Two narrow momentum windows joined by a fixed kick](PhyslibColdAtoms/Scattering/KickWindow.md): `PhyslibColdAtoms.Scattering.KickWindow`, 19 theorems, 4 definitions
- [An atom at a known place has a solution in any lasers](PhyslibColdAtoms/Scattering/KnownPlace.md): `PhyslibColdAtoms.Scattering.KnownPlace`, 23 theorems, 8 definitions
- [One atom on its ladder of momentum states](PhyslibColdAtoms/Scattering/LadderAtom.md): `PhyslibColdAtoms.Scattering.LadderAtom`, 21 theorems, 11 definitions
- [A laser beam that reaches a whole ladder of momentum states](PhyslibColdAtoms/Scattering/LadderBeam.md): `PhyslibColdAtoms.Scattering.LadderBeam`, 14 theorems, 8 definitions
- [`S > 2√2 - δ` with pulses that reach every rung of the ladder](PhyslibColdAtoms/Scattering/LadderBell.md): `PhyslibColdAtoms.Scattering.LadderBell`, 7 theorems, 0 definitions
- [What the other rungs cost a pair after both pulses](PhyslibColdAtoms/Scattering/LadderCounts.md): `PhyslibColdAtoms.Scattering.LadderCounts`, 24 theorems, 2 definitions
- [The flight of a pair through two pulses on the ladders](PhyslibColdAtoms/Scattering/LadderFlight.md): `PhyslibColdAtoms.Scattering.LadderFlight`, 4 theorems, 4 definitions
- [A phase scan with two inefficient detectors](PhyslibColdAtoms/Scattering/LadderFringe.md): `PhyslibColdAtoms.Scattering.LadderFringe`, 6 theorems, 3 definitions
- [Lasers keep the number of atoms, and a small push does little](PhyslibColdAtoms/Scattering/LadderMotion.md): `PhyslibColdAtoms.Scattering.LadderMotion`, 12 theorems, 2 definitions
- [Two atoms on their ladders during one pulse](PhyslibColdAtoms/Scattering/LadderPair.md): `PhyslibColdAtoms.Scattering.LadderPair`, 15 theorems, 3 definitions
- [The counts of a pair on its ladders](PhyslibColdAtoms/Scattering/LadderPairBell.md): `PhyslibColdAtoms.Scattering.LadderPairBell`, 2 theorems, 0 definitions
- [Four calibrated Bragg measurements on a coherent pair](PhyslibColdAtoms/Scattering/LadderScore.md): `PhyslibColdAtoms.Scattering.LadderScore`, 1 theorem, 1 definition
- [Laser beams with a profile](PhyslibColdAtoms/Scattering/LaserBeams.md): `PhyslibColdAtoms.Scattering.LaserBeams`, 29 theorems, 24 definitions
- [Legendre polynomials](PhyslibColdAtoms/Scattering/Legendre.md): `PhyslibColdAtoms.Scattering.Legendre`, 13 theorems, 4 definitions
- [The partial waves do not mix over the directions](PhyslibColdAtoms/Scattering/LegendreProjections.md): `PhyslibColdAtoms.Scattering.LegendreProjections`, 23 theorems, 3 definitions
- [The lasers between any levels of an atom](PhyslibColdAtoms/Scattering/LevelLasers.md): `PhyslibColdAtoms.Scattering.LevelLasers`, 20 theorems, 5 definitions
- [A flying atom with an excited state, in beams of light](PhyslibColdAtoms/Scattering/LightAtom.md): `PhyslibColdAtoms.Scattering.LightAtom`, 20 theorems, 6 definitions
- [Two light beams and an excited state](PhyslibColdAtoms/Scattering/LightBeams.md): `PhyslibColdAtoms.Scattering.LightBeams`, 23 theorems, 11 definitions
- [Beams of light that are good enough exist](PhyslibColdAtoms/Scattering/LightBeamsExist.md): `PhyslibColdAtoms.Scattering.LightBeamsExist`, 8 theorems, 2 definitions
- [`S > 2√2 - δ` for atoms with an excited state that emits photons, and a force between them](PhyslibColdAtoms/Scattering/LightBell.md): `PhyslibColdAtoms.Scattering.LightBell`, 1 theorem, 0 definitions
- [The part of the light that turns against the atom](PhyslibColdAtoms/Scattering/LightCounter.md): `PhyslibColdAtoms.Scattering.LightCounter`, 7 theorems, 6 definitions
- [An atom in beams of light and in the quantum field of all other light](PhyslibColdAtoms/Scattering/LightField.md): `PhyslibColdAtoms.Scattering.LightField`, 11 theorems, 15 definitions
- [The flight time for atoms with the whole electric dipole coupling](PhyslibColdAtoms/Scattering/LightFlightTime.md): `PhyslibColdAtoms.Scattering.LightFlightTime`, 16 theorems, 2 definitions
- [A pulse of light on an atom at a known place](PhyslibColdAtoms/Scattering/LightPulse.md): `PhyslibColdAtoms.Scattering.LightPulse`, 31 theorems, 9 definitions
- [Several pairs in a trial, for atoms with excited states in beams of light](PhyslibColdAtoms/Scattering/LightTrials.md): `PhyslibColdAtoms.Scattering.LightTrials`, 10 theorems, 1 definition
- [Local momentum windows and uncertainty in total momentum](PhyslibColdAtoms/Scattering/LocalAcceptance.md): `PhyslibColdAtoms.Scattering.LocalAcceptance`, 14 theorems, 4 definitions
- [Scattering by a potential with a long tail](PhyslibColdAtoms/Scattering/LongTail.md): `PhyslibColdAtoms.Scattering.LongTail`, 66 theorems, 18 definitions
- [Phase shift, amplitude and cross-section at low energy](PhyslibColdAtoms/Scattering/LowEnergy.md): `PhyslibColdAtoms.Scattering.LowEnergy`, 45 theorems, 8 definitions
- [One potential, different masses](PhyslibColdAtoms/Scattering/MassScaling.md): `PhyslibColdAtoms.Scattering.MassScaling`, 6 theorems, 1 definition
- [Every start of a collision has exactly one solution](PhyslibColdAtoms/Scattering/MeanFlight.md): `PhyslibColdAtoms.Scattering.MeanFlight`, 14 theorems, 3 definitions
- [The momentum amplitudes of the colliding packet](PhyslibColdAtoms/Scattering/MeasuredMomenta.md): `PhyslibColdAtoms.Scattering.MeasuredMomenta`, 7 theorems, 1 definition
- [Time continuity of the recorded cells](PhyslibColdAtoms/Scattering/MeasuredTime.md): `PhyslibColdAtoms.Scattering.MeasuredTime`, 3 theorems, 0 definitions
- [What a mirror pulse misses ends up apart from the rest](PhyslibColdAtoms/Scattering/MissedApart.md): `PhyslibColdAtoms.Scattering.MissedApart`, 13 theorems, 3 definitions
- [Two Gaussian atoms that miss each other](PhyslibColdAtoms/Scattering/MissedCollision.md): `PhyslibColdAtoms.Scattering.MissedCollision`, 11 theorems, 1 definition
- [Bell violation with a distribution of total momenta](PhyslibColdAtoms/Scattering/MixedBell.md): `PhyslibColdAtoms.Scattering.MixedBell`, 7 theorems, 1 definition
- [The final momenta of a smooth beam are smooth](PhyslibColdAtoms/Scattering/MomentaSlopes.md): `PhyslibColdAtoms.Scattering.MomentaSlopes`, 11 theorems, 2 definitions
- [An explicit three-dimensional source for the Bragg test](PhyslibColdAtoms/Scattering/MomentumSource.md): `PhyslibColdAtoms.Scattering.MomentumSource`, 12 theorems, 6 definitions
- [`S > 2√2 - δ` from the equation of motion in the laser beams](PhyslibColdAtoms/Scattering/MotionBell.md): `PhyslibColdAtoms.Scattering.MotionBell`, 7 theorems, 0 definitions
- [A partial wave is small near the core if the slopes are](PhyslibColdAtoms/Scattering/NearCore.md): `PhyslibColdAtoms.Scattering.NearCore`, 3 theorems, 0 definitions
- [The flight time for lasers that are near ideal, up to `S`](PhyslibColdAtoms/Scattering/NearFlightBell.md): `PhyslibColdAtoms.Scattering.NearFlightBell`, 7 theorems, 2 definitions
- [After a flight of a given time, for lasers that are near ideal](PhyslibColdAtoms/Scattering/NearFlightTime.md): `PhyslibColdAtoms.Scattering.NearFlightTime`, 20 theorems, 5 definitions
- [Amplitudes that are nearly the same in every direction](PhyslibColdAtoms/Scattering/NearlyIsotropic.md): `PhyslibColdAtoms.Scattering.NearlyIsotropic`, 13 theorems, 1 definition
- [No bound state without attraction](PhyslibColdAtoms/Scattering/NoBoundState.md): `PhyslibColdAtoms.Scattering.NoBoundState`, 1 theorem, 0 definitions
- [Nothing flows through the core or away to infinity](PhyslibColdAtoms/Scattering/NoFlow.md): `PhyslibColdAtoms.Scattering.NoFlow`, 8 theorems, 0 definitions
- [Waves with nodes: two energies decide about all in between](PhyslibColdAtoms/Scattering/NodeCount.md): `PhyslibColdAtoms.Scattering.NodeCount`, 12 theorems, 2 definitions
- [One phase shift for the whole source](PhyslibColdAtoms/Scattering/ObservedFringe.md): `PhyslibColdAtoms.Scattering.ObservedFringe`, 10 theorems, 3 definitions
- [The motion of a pair is the motion of its atoms, one after the other](PhyslibColdAtoms/Scattering/OneAtomFlow.md): `PhyslibColdAtoms.Scattering.OneAtomFlow`, 18 theorems, 3 definitions
- [Every start has exactly one motion](PhyslibColdAtoms/Scattering/OneMotion.md): `PhyslibColdAtoms.Scattering.OneMotion`, 11 theorems, 1 definition
- [The start fixes the whole flight, for every square-integrable packet](PhyslibColdAtoms/Scattering/OnlyFlight.md): `PhyslibColdAtoms.Scattering.OnlyFlight`, 17 theorems, 1 definition
- [The start of a collision fixes the whole flight](PhyslibColdAtoms/Scattering/OnlySolution.md): `PhyslibColdAtoms.Scattering.OnlySolution`, 21 theorems, 2 definitions
- [The sum of all partial waves is the only scattering wave](PhyslibColdAtoms/Scattering/OnlyWave.md): `PhyslibColdAtoms.Scattering.OnlyWave`, 9 theorems, 1 definition
- [A pair measurement on opposite momentum half-spaces](PhyslibColdAtoms/Scattering/OppositeMomenta.md): `PhyslibColdAtoms.Scattering.OppositeMomenta`, 6 theorems, 3 definitions
- [The optical theorem and the balance on a sphere of momenta](PhyslibColdAtoms/Scattering/OpticalTheorem.md): `PhyslibColdAtoms.Scattering.OpticalTheorem`, 19 theorems, 3 definitions
- [Optimal phase widths for two all-pair guarantees](PhyslibColdAtoms/Scattering/OptimalStrips.md): `PhyslibColdAtoms.Scattering.OptimalStrips`, 6 theorems, 4 definitions
- [Pairs in other states that the detectors count as well](PhyslibColdAtoms/Scattering/OtherStates.md): `PhyslibColdAtoms.Scattering.OtherStates`, 3 theorems, 1 definition
- [The momenta of two atoms after a collision](PhyslibColdAtoms/Scattering/OutMomenta.md): `PhyslibColdAtoms.Scattering.OutMomenta`, 19 theorems, 4 definitions
- [What one atom's outcome says, long after the collision](PhyslibColdAtoms/Scattering/OutcomeLimit.md): `PhyslibColdAtoms.Scattering.OutcomeLimit`, 23 theorems, 3 definitions
- [The outcomes of two atoms as operators on the pair before its pulses](PhyslibColdAtoms/Scattering/OutcomeOperators.md): `PhyslibColdAtoms.Scattering.OutcomeOperators`, 13 theorems, 4 definitions
- [How fast an outgoing wave takes its final form](PhyslibColdAtoms/Scattering/OutgoingRate.md): `PhyslibColdAtoms.Scattering.OutgoingRate`, 3 theorems, 0 definitions
- [Atoms outside the selected momenta stay outside](PhyslibColdAtoms/Scattering/OutsideStays.md): `PhyslibColdAtoms.Scattering.OutsideStays`, 11 theorems, 1 definition
- [The p-wave at low energy](PhyslibColdAtoms/Scattering/PWave.md): `PhyslibColdAtoms.Scattering.PWave`, 37 theorems, 14 definitions
- [The p-wave in space](PhyslibColdAtoms/Scattering/PWaveSpace.md): `PhyslibColdAtoms.Scattering.PWaveSpace`, 4 theorems, 1 definition
- [A Bell test with wave packets instead of sharp momenta](PhyslibColdAtoms/Scattering/PacketBell.md): `PhyslibColdAtoms.Scattering.PacketBell`, 45 theorems, 8 definitions
- [The colliding wave packet solves the equation of motion](PhyslibColdAtoms/Scattering/PacketEquation.md): `PhyslibColdAtoms.Scattering.PacketEquation`, 5 theorems, 0 definitions
- [Where a colliding wave packet goes](PhyslibColdAtoms/Scattering/PacketHalo.md): `PhyslibColdAtoms.Scattering.PacketHalo`, 10 theorems, 2 definitions
- [A colliding wave packet](PhyslibColdAtoms/Scattering/PacketParts.md): `PhyslibColdAtoms.Scattering.PacketParts`, 18 theorems, 6 definitions
- [Wave packets in a potential: how much is not an s-wave](PhyslibColdAtoms/Scattering/PacketScattering.md): `PhyslibColdAtoms.Scattering.PacketScattering`, 33 theorems, 6 definitions
- [How close the outgoing branches must be for a Bell test](PhyslibColdAtoms/Scattering/PacketTrialStability.md): `PhyslibColdAtoms.Scattering.PacketTrialStability`, 6 theorems, 0 definitions
- [The Bell test on a pair with correlated total and relative momentum](PhyslibColdAtoms/Scattering/PairBell.md): `PhyslibColdAtoms.Scattering.PairBell`, 11 theorems, 1 definition
- [A force between two atoms during and between their pulses](PhyslibColdAtoms/Scattering/PairForce.md): `PhyslibColdAtoms.Scattering.PairForce`, 24 theorems, 7 definitions
- [Two atoms in a large sphere: the energy that the contact term reproduces](PhyslibColdAtoms/Scattering/PairLevels.md): `PhyslibColdAtoms.Scattering.PairLevels`, 11 theorems, 2 definitions
- [A pair with a total momentum that nobody records](PhyslibColdAtoms/Scattering/PairMomentum.md): `PhyslibColdAtoms.Scattering.PairMomentum`, 23 theorems, 6 definitions
- [Two atoms in their laser beams](PhyslibColdAtoms/Scattering/PairMotion.md): `PhyslibColdAtoms.Scattering.PairMotion`, 5 theorems, 2 definitions
- [The outcome of one atom doesn't depend on the laser phase of the other](PhyslibColdAtoms/Scattering/PairSettings.md): `PhyslibColdAtoms.Scattering.PairSettings`, 37 theorems, 15 definitions
- [A central collision preserves the Bell value for opposite momenta](PhyslibColdAtoms/Scattering/ParityContrast.md): `PhyslibColdAtoms.Scattering.ParityContrast`, 3 theorems, 0 definitions
- [Every partial wave, and a bound without the height of the core](PhyslibColdAtoms/Scattering/PartialWaves.md): `PhyslibColdAtoms.Scattering.PartialWaves`, 17 theorems, 7 definitions
- [Two long flights compared place by place](PhyslibColdAtoms/Scattering/PathBounds.md): `PhyslibColdAtoms.Scattering.PathBounds`, 18 theorems, 2 definitions
- [An atom whose two paths see different laser strengths](PhyslibColdAtoms/Scattering/PathPulses.md): `PhyslibColdAtoms.Scattering.PathPulses`, 18 theorems, 8 definitions
- [A radial integral for the inverse phase gradient](PhyslibColdAtoms/Scattering/PhaseIntegral.md): `PhyslibColdAtoms.Scattering.PhaseIntegral`, 6 theorems, 1 definition
- [All-pair Bell score with 901 momentum strips](PhyslibColdAtoms/Scattering/PhaseStripBell.md): `PhyslibColdAtoms.Scattering.PhaseStripBell`, 5 theorems, 1 definition
- [Post-collision weight and mismatch across 901 phase strips](PhyslibColdAtoms/Scattering/PhaseStripWeight.md): `PhyslibColdAtoms.Scattering.PhaseStripWeight`, 3 theorems, 0 definitions
- [Momentum strips separated by full turns of the free phase](PhyslibColdAtoms/Scattering/PhaseStrips.md): `PhyslibColdAtoms.Scattering.PhaseStrips`, 15 theorems, 2 definitions
- [Photons with the frequency `ω = c k`](PhyslibColdAtoms/Scattering/PhotonDispersion.md): `PhyslibColdAtoms.Scattering.PhotonDispersion`, 6 theorems, 1 definition
- [After a long flight the place of an atom follows from its momentum](PhyslibColdAtoms/Scattering/PlaceOfMomentum.md): `PhyslibColdAtoms.Scattering.PlaceOfMomentum`, 39 theorems, 5 definitions
- [How fast the place of an atom follows from its momentum](PhyslibColdAtoms/Scattering/PlaceRate.md): `PhyslibColdAtoms.Scattering.PlaceRate`, 17 theorems, 7 definitions
- [The light as a sum of plane waves](PhyslibColdAtoms/Scattering/PlaneLight.md): `PhyslibColdAtoms.Scattering.PlaneLight`, 12 theorems, 1 definition
- [The plane wave in partial waves](PhyslibColdAtoms/Scattering/PlaneWave.md): `PhyslibColdAtoms.Scattering.PlaneWave`, 16 theorems, 3 definitions
- [Polar coordinates, first over the distance](PhyslibColdAtoms/Scattering/PolarFirst.md): `PhyslibColdAtoms.Scattering.PolarFirst`, 1 theorem, 0 definitions
- [What a laser pulse with a profile does to a flying atom](PhyslibColdAtoms/Scattering/PulseMotion.md): `PhyslibColdAtoms.Scattering.PulseMotion`, 16 theorems, 9 definitions
- [How fast a pulse changes with the momentum](PhyslibColdAtoms/Scattering/PulseSlope.md): `PhyslibColdAtoms.Scattering.PulseSlope`, 23 theorems, 7 definitions
- [The equation of motion in the beams has exactly one solution for each start](PhyslibColdAtoms/Scattering/PulseSolutions.md): `PhyslibColdAtoms.Scattering.PulseSolutions`, 15 theorems, 2 definitions
- [Two colliding atoms and Bragg pulses of any shape](PhyslibColdAtoms/Scattering/PulsedCollision.md): `PhyslibColdAtoms.Scattering.PulsedCollision`, 39 theorems, 22 definitions
- [The Bell test on two Gaussian atoms with Bragg pulses of any shape](PhyslibColdAtoms/Scattering/PulsedGaussianBell.md): `PhyslibColdAtoms.Scattering.PulsedGaussianBell`, 11 theorems, 2 definitions
- [The momenta of both atoms after the pulses](PhyslibColdAtoms/Scattering/PulsedLaw.md): `PhyslibColdAtoms.Scattering.PulsedLaw`, 29 theorems, 12 definitions
- [A Bell test in which every pulse is a real one](PhyslibColdAtoms/Scattering/PulsedPair.md): `PhyslibColdAtoms.Scattering.PulsedPair`, 23 theorems, 6 definitions
- [A squared bound for a quadratic phase without a stationary point](PhyslibColdAtoms/Scattering/QuadraticPhase.md): `PhyslibColdAtoms.Scattering.QuadraticPhase`, 1 theorem, 1 definition
- [One partial wave of a packet keeps its atoms at all times](PhyslibColdAtoms/Scattering/RadialCount.md): `PhyslibColdAtoms.Scattering.RadialCount`, 11 theorems, 1 definition
- [The distance from an outgoing packet in radial coordinates](PhyslibColdAtoms/Scattering/RadialDistance.md): `PhyslibColdAtoms.Scattering.RadialDistance`, 3 theorems, 0 definitions
- [A packet of outgoing waves after a long flight](PhyslibColdAtoms/Scattering/RadialFar.md): `PhyslibColdAtoms.Scattering.RadialFar`, 4 theorems, 2 definitions
- [One partial wave in time is fixed by its start](PhyslibColdAtoms/Scattering/RadialFlight.md): `PhyslibColdAtoms.Scattering.RadialFlight`, 8 theorems, 1 definition
- [A packet of outgoing waves](PhyslibColdAtoms/Scattering/RadialPacket.md): `PhyslibColdAtoms.Scattering.RadialPacket`, 5 theorems, 1 definition
- [The shell beam settles by time 88](PhyslibColdAtoms/Scattering/RadialSettling.md): `PhyslibColdAtoms.Scattering.RadialSettling`, 5 theorems, 0 definitions
- [A radial cutoff with explicit derivative bounds](PhyslibColdAtoms/Scattering/RadialSwitch.md): `PhyslibColdAtoms.Scattering.RadialSwitch`, 9 theorems, 1 definition
- [One radial wave that vanishes at the core](PhyslibColdAtoms/Scattering/RadialUnique.md): `PhyslibColdAtoms.Scattering.RadialUnique`, 6 theorems, 1 definition
- [The radial equation `u'' = W u`](PhyslibColdAtoms/Scattering/RadialWave.md): `PhyslibColdAtoms.Scattering.RadialWave`, 45 theorems, 6 definitions
- [Using the endpoint estimate on the moving strips](PhyslibColdAtoms/Scattering/RapidAllowance.md): `PhyslibColdAtoms.Scattering.RapidAllowance`, 2 theorems, 4 definitions
- [Radial distance from endpoint estimates on the shell band](PhyslibColdAtoms/Scattering/RapidDistance.md): `PhyslibColdAtoms.Scattering.RapidDistance`, 1 theorem, 0 definitions
- [Lower limit on sufficient trial counts with the endpoint estimate](PhyslibColdAtoms/Scattering/RapidOptimum.md): `PhyslibColdAtoms.Scattering.RapidOptimum`, 2 theorems, 0 definitions
- [Combined penalties for the inverse seventh power flight bound](PhyslibColdAtoms/Scattering/RapidPenalty.md): `PhyslibColdAtoms.Scattering.RapidPenalty`, 2 theorems, 0 definitions
- [Supporting planes for a faster approach to the outgoing shell](PhyslibColdAtoms/Scattering/RapidPlanes.md): `PhyslibColdAtoms.Scattering.RapidPlanes`, 2 theorems, 2 definitions
- [Joint design with the sharper finite-flight bound](PhyslibColdAtoms/Scattering/RapidRun.md): `PhyslibColdAtoms.Scattering.RapidRun`, 6 theorems, 4 definitions
- [The squared flight error decays as the inverse seventh power](PhyslibColdAtoms/Scattering/RapidSettling.md): `PhyslibColdAtoms.Scattering.RapidSettling`, 3 theorems, 0 definitions
- [A fixed physical filter for earlier flights](PhyslibColdAtoms/Scattering/RapidWindow.md): `PhyslibColdAtoms.Scattering.RapidWindow`, 5 theorems, 4 definitions
- [Two atoms of different mass](PhyslibColdAtoms/Scattering/ReducedMass.md): `PhyslibColdAtoms.Scattering.ReducedMass`, 39 theorems, 6 definitions
- [The wave of a short-range potential with any angular momentum](PhyslibColdAtoms/Scattering/RegularSolution.md): `PhyslibColdAtoms.Scattering.RegularSolution`, 14 theorems, 4 definitions
- [The radial equation with angular momentum](PhyslibColdAtoms/Scattering/RegularWave.md): `PhyslibColdAtoms.Scattering.RegularWave`, 22 theorems, 4 definitions
- [Four preset phases on a source with momentum spread](PhyslibColdAtoms/Scattering/ScanBell.md): `PhyslibColdAtoms.Scattering.ScanBell`, 11 theorems, 0 definitions
- [A stronger fixed-phase score with shared calibration](PhyslibColdAtoms/Scattering/ScanContrast.md): `PhyslibColdAtoms.Scattering.ScanContrast`, 4 theorems, 0 definitions
- [Disagreement at the fourth setting pair](PhyslibColdAtoms/Scattering/ScanDisagreement.md): `PhyslibColdAtoms.Scattering.ScanDisagreement`, 4 theorems, 0 definitions
- [Fixed-count evidence at the four preset scan phases](PhyslibColdAtoms/Scattering/ScanEvidence.md): `PhyslibColdAtoms.Scattering.ScanEvidence`, 4 theorems, 0 definitions
- [How fast each partial wave takes its final form](PhyslibColdAtoms/Scattering/ScatteredRate.md): `PhyslibColdAtoms.Scattering.ScatteredRate`, 9 theorems, 3 definitions
- [What a collision adds to a wave, to all orders in the interaction](PhyslibColdAtoms/Scattering/ScatteredWave.md): `PhyslibColdAtoms.Scattering.ScatteredWave`, 15 theorems, 2 definitions
- [The scattering length](PhyslibColdAtoms/Scattering/ScatteringLength.md): `PhyslibColdAtoms.Scattering.ScatteringLength`, 31 theorems, 6 definitions
- [Two supporting planes for the retuned score](PhyslibColdAtoms/Scattering/ScorePlanes.md): `PhyslibColdAtoms.Scattering.ScorePlanes`, 7 theorems, 4 definitions
- [Phase scan of the full packet at fixed total momentum](PhyslibColdAtoms/Scattering/SectorFringe.md): `PhyslibColdAtoms.Scattering.SectorFringe`, 4 theorems, 4 definitions
- [A Bell test on two selected regions of momentum space](PhyslibColdAtoms/Scattering/SelectedTrial.md): `PhyslibColdAtoms.Scattering.SelectedTrial`, 1 theorem, 1 definition
- [Few pairs are near the edge of a selection with an edge of finite area](PhyslibColdAtoms/Scattering/SelectionEdge.md): `PhyslibColdAtoms.Scattering.SelectionEdge`, 10 theorems, 2 definitions
- [Separate calibrations at the four phases](PhyslibColdAtoms/Scattering/SeparateCalibration.md): `PhyslibColdAtoms.Scattering.SeparateCalibration`, 3 theorems, 0 definitions
- [A series of partial waves in space](PhyslibColdAtoms/Scattering/SeriesInSpace.md): `PhyslibColdAtoms.Scattering.SeriesInSpace`, 19 theorems, 5 definitions
- [How long the flights must be, the collision included](PhyslibColdAtoms/Scattering/SettledBell.md): `PhyslibColdAtoms.Scattering.SettledBell`, 2 theorems, 1 definition
- [How fast the wave of a collision settles](PhyslibColdAtoms/Scattering/SettlingRate.md): `PhyslibColdAtoms.Scattering.SettlingRate`, 12 theorems, 3 definitions
- [Coincidences in a trial with several pairs](PhyslibColdAtoms/Scattering/SeveralPairs.md): `PhyslibColdAtoms.Scattering.SeveralPairs`, 5 theorems, 3 definitions
- [Several colliding pairs in each trial](PhyslibColdAtoms/Scattering/SeveralPairsBell.md): `PhyslibColdAtoms.Scattering.SeveralPairsBell`, 7 theorems, 0 definitions
- [Bragg pulses of any shape in a Bell test](PhyslibColdAtoms/Scattering/ShapedPulses.md): `PhyslibColdAtoms.Scattering.ShapedPulses`, 7 theorems, 1 definition
- [Sharp bounds on the combined phase and flight penalties](PhyslibColdAtoms/Scattering/SharpPenalty.md): `PhyslibColdAtoms.Scattering.SharpPenalty`, 2 theorems, 0 definitions
- [The curvature of the radial shell profile](PhyslibColdAtoms/Scattering/ShellCurvature.md): `PhyslibColdAtoms.Scattering.ShellCurvature`, 9 theorems, 3 definitions
- [Localising the finite-flight error in the momentum slab](PhyslibColdAtoms/Scattering/ShellLocalisation.md): `PhyslibColdAtoms.Scattering.ShellLocalisation`, 3 theorems, 0 definitions
- [The exact weight of the shell beam](PhyslibColdAtoms/Scattering/ShellMass.md): `PhyslibColdAtoms.Scattering.ShellMass`, 5 theorems, 0 definitions
- [A downward contour shift for the radial shell](PhyslibColdAtoms/Scattering/ShellRays.md): `PhyslibColdAtoms.Scattering.ShellRays`, 5 theorems, 1 definition
- [Joint admission, Bell excess and power without a lower time cut](PhyslibColdAtoms/Scattering/ShortBell.md): `PhyslibColdAtoms.Scattering.ShortBell`, 7 theorems, 4 definitions
- [Joint and one-sided weights from the local flight error](PhyslibColdAtoms/Scattering/ShortBudget.md): `PhyslibColdAtoms.Scattering.ShortBudget`, 5 theorems, 2 definitions
- [Joint optimum of the short-flight bounds](PhyslibColdAtoms/Scattering/ShortOptimum.md): `PhyslibColdAtoms.Scattering.ShortOptimum`, 8 theorems, 5 definitions
- [One full strip at time 8000](PhyslibColdAtoms/Scattering/ShortRun.md): `PhyslibColdAtoms.Scattering.ShortRun`, 8 theorems, 0 definitions
- [A common sign test for the strip designs](PhyslibColdAtoms/Scattering/SignDesign.md): `PhyslibColdAtoms.Scattering.SignDesign`, 2 theorems, 1 definition
- [Minimum certified run for the Bragg sign test](PhyslibColdAtoms/Scattering/SignRun.md): `PhyslibColdAtoms.Scattering.SignRun`, 6 theorems, 0 definitions
- [Computing the sign test from aggregated records](PhyslibColdAtoms/Scattering/SignTable.md): `PhyslibColdAtoms.Scattering.SignTable`, 5 theorems, 5 definitions
- [The sign test under uncertain flight times and widths](PhyslibColdAtoms/Scattering/SignTiming.md): `PhyslibColdAtoms.Scattering.SignTiming`, 9 theorems, 0 definitions
- [Curvature of the radial amplitude with a sine factor](PhyslibColdAtoms/Scattering/SineCurvature.md): `PhyslibColdAtoms.Scattering.SineCurvature`, 1 theorem, 0 definitions
- [How fast the matrix of a pulse changes with the momentum, for any number of states](PhyslibColdAtoms/Scattering/SlopesOfPulses.md): `PhyslibColdAtoms.Scattering.SlopesOfPulses`, 2 theorems, 0 definitions
- [The wave of a pair after the collision of a smooth beam](PhyslibColdAtoms/Scattering/SmoothPairs.md): `PhyslibColdAtoms.Scattering.SmoothPairs`, 11 theorems, 1 definition
- [A smooth switch with bounded slope and curvature](PhyslibColdAtoms/Scattering/SmoothSwitch.md): `PhyslibColdAtoms.Scattering.SmoothSwitch`, 13 theorems, 4 definitions
- [Smooth waves that reach far out](PhyslibColdAtoms/Scattering/SmoothWaves.md): `PhyslibColdAtoms.Scattering.SmoothWaves`, 15 theorems, 2 definitions
- [How far a motion is from a wave that nearly solves the equation](PhyslibColdAtoms/Scattering/SourcedMotion.md): `PhyslibColdAtoms.Scattering.SourcedMotion`, 4 theorems, 0 definitions
- [The energy of two atoms on test functions beyond the core](PhyslibColdAtoms/Scattering/SpaceEnergy.md): `PhyslibColdAtoms.Scattering.SpaceEnergy`, 23 theorems, 8 definitions
- [The radial packet outside a hard sphere](PhyslibColdAtoms/Scattering/SphereRadial.md): `PhyslibColdAtoms.Scattering.SphereRadial`, 4 theorems, 0 definitions
- [The difference between the hard-sphere packet and its outgoing approximation](PhyslibColdAtoms/Scattering/SphereRemainder.md): `PhyslibColdAtoms.Scattering.SphereRemainder`, 1 theorem, 0 definitions
- [A Bell score with errors on both splitters and detector loss](PhyslibColdAtoms/Scattering/SplitterStability.md): `PhyslibColdAtoms.Scattering.SplitterStability`, 2 theorems, 0 definitions
- [Two free atoms spread out, and a force between them fades](PhyslibColdAtoms/Scattering/SpreadOut.md): `PhyslibColdAtoms.Scattering.SpreadOut`, 32 theorems, 6 definitions
- [`S > 2√2 - δ` with pulse errors of the order `√δ`](PhyslibColdAtoms/Scattering/SquareBell.md): `PhyslibColdAtoms.Scattering.SquareBell`, 7 theorems, 0 definitions
- [`S` from mean counts and four vectors](PhyslibColdAtoms/Scattering/SquareCounts.md): `PhyslibColdAtoms.Scattering.SquareCounts`, 2 theorems, 0 definitions
- [Pulse errors cost `S` only their square](PhyslibColdAtoms/Scattering/SquareFlight.md): `PhyslibColdAtoms.Scattering.SquareFlight`, 25 theorems, 10 definitions
- [Packets come close to every square-integrable amplitude](PhyslibColdAtoms/Scattering/SquareIntegrable.md): `PhyslibColdAtoms.Scattering.SquareIntegrable`, 16 theorems, 6 definitions
- [Near its maximum, `S` loses only the square of an error](PhyslibColdAtoms/Scattering/SquareLoss.md): `PhyslibColdAtoms.Scattering.SquareLoss`, 4 theorems, 2 definitions
- [`S` of real pulses over many trials](PhyslibColdAtoms/Scattering/SquareTrials.md): `PhyslibColdAtoms.Scattering.SquareTrials`, 12 theorems, 3 definitions
- [Identical and different atoms](PhyslibColdAtoms/Scattering/Statistics.md): `PhyslibColdAtoms.Scattering.Statistics`, 10 theorems, 2 definitions
- [How many atoms a gentle pulse sends to the wrong rungs](PhyslibColdAtoms/Scattering/StrayAtoms.md): `PhyslibColdAtoms.Scattering.StrayAtoms`, 4 theorems, 2 definitions
- [Exact and rounded designs for the moving-source test](PhyslibColdAtoms/Scattering/StripBenchmarks.md): `PhyslibColdAtoms.Scattering.StripBenchmarks`, 9 theorems, 3 definitions
- [Momentum strips with variable flight time, width and count](PhyslibColdAtoms/Scattering/StripDesign.md): `PhyslibColdAtoms.Scattering.StripDesign`, 14 theorems, 5 definitions
- [Geometric limits without a lower bound on flight time](PhyslibColdAtoms/Scattering/StripLimits.md): `PhyslibColdAtoms.Scattering.StripLimits`, 9 theorems, 1 definition
- [Retained volume under opposite momentum shifts](PhyslibColdAtoms/Scattering/StripOverlap.md): `PhyslibColdAtoms.Scattering.StripOverlap`, 4 theorems, 1 definition
- [How many strips fit best at a fixed phase width?](PhyslibColdAtoms/Scattering/StripPacking.md): `PhyslibColdAtoms.Scattering.StripPacking`, 4 theorems, 4 definitions
- [Averaging the phase error across each strip](PhyslibColdAtoms/Scattering/StripResidual.md): `PhyslibColdAtoms.Scattering.StripResidual`, 3 theorems, 0 definitions
- [Disjoint images of a slab containing both momentum inputs](PhyslibColdAtoms/Scattering/StripRotations.md): `PhyslibColdAtoms.Scattering.StripRotations`, 2 theorems, 1 definition
- [Two limits after retuning the error estimates](PhyslibColdAtoms/Scattering/StripSensitivity.md): `PhyslibColdAtoms.Scattering.StripSensitivity`, 4 theorems, 0 definitions
- [A flight error bound per unit strip volume](PhyslibColdAtoms/Scattering/StripSettling.md): `PhyslibColdAtoms.Scattering.StripSettling`, 2 theorems, 3 definitions
- [`S > 2√2 - δ` with laser frequencies that change during a pulse](PhyslibColdAtoms/Scattering/SweptBell.md): `PhyslibColdAtoms.Scattering.SweptBell`, 1 theorem, 0 definitions
- [A pair in lasers whose phase wanders](PhyslibColdAtoms/Scattering/SweptFlight.md): `PhyslibColdAtoms.Scattering.SweptFlight`, 9 theorems, 7 definitions
- [Lasers with a phase that wanders during a pulse](PhyslibColdAtoms/Scattering/SweptLasers.md): `PhyslibColdAtoms.Scattering.SweptLasers`, 21 theorems, 3 definitions
- [All partial waves of a potential with a `1/r⁶` tail](PhyslibColdAtoms/Scattering/TailAllWaves.md): `PhyslibColdAtoms.Scattering.TailAllWaves`, 35 theorems, 4 definitions
- [The potential far out times a function of `kr`](PhyslibColdAtoms/Scattering/TailKernel.md): `PhyslibColdAtoms.Scattering.TailKernel`, 9 theorems, 2 definitions
- [The partial waves of a potential with a long tail](PhyslibColdAtoms/Scattering/TailWaves.md): `PhyslibColdAtoms.Scattering.TailWaves`, 16 theorems, 9 definitions
- [A fixed test for a random flight time](PhyslibColdAtoms/Scattering/TimeVariation.md): `PhyslibColdAtoms.Scattering.TimeVariation`, 6 theorems, 5 definitions
- [How far the total momentum of two Gaussian atoms spreads](PhyslibColdAtoms/Scattering/TotalMoments.md): `PhyslibColdAtoms.Scattering.TotalMoments`, 10 theorems, 1 definition
- [Comparing the two branches joined by one fixed Bragg kick](PhyslibColdAtoms/Scattering/TranslatedShell.md): `PhyslibColdAtoms.Scattering.TranslatedShell`, 7 theorems, 1 definition
- [Momentum weight of a pair of translated windows](PhyslibColdAtoms/Scattering/TranslatedWeight.md): `PhyslibColdAtoms.Scattering.TranslatedWeight`, 15 theorems, 6 definitions
- [A sufficient time to measure two transverse regions](PhyslibColdAtoms/Scattering/TransverseClock.md): `PhyslibColdAtoms.Scattering.TransverseClock`, 3 theorems, 0 definitions
- [A transverse momentum selection for the shell beam](PhyslibColdAtoms/Scattering/TransverseRegion.md): `PhyslibColdAtoms.Scattering.TransverseRegion`, 6 theorems, 1 definition
- [A finite-time Bell margin for a pair of transverse balls](PhyslibColdAtoms/Scattering/TransverseSettling.md): `PhyslibColdAtoms.Scattering.TransverseSettling`, 3 theorems, 0 definitions
- [Approximating momentum transfers by cubic cells](PhyslibColdAtoms/Scattering/TransferCells.md): `PhyslibColdAtoms.Scattering.TransferCells`, 4 theorems, 2 definitions
- [Counting momentum transfers in a cube](PhyslibColdAtoms/Scattering/TransferCount.md): `PhyslibColdAtoms.Scattering.TransferCount`, 4 theorems, 0 definitions
- [Errors from a finite set of momentum transfers and a finite box](PhyslibColdAtoms/Scattering/TransferError.md): `PhyslibColdAtoms.Scattering.TransferError`, 3 theorems, 2 definitions
- [A lower bound on the number of retained momentum transfers](PhyslibColdAtoms/Scattering/TransferInnerCube.md): `PhyslibColdAtoms.Scattering.TransferInnerCube`, 4 theorems, 0 definitions
- [Variation of the collision probability with wave vector transfer](PhyslibColdAtoms/Scattering/TransferKernel.md): `PhyslibColdAtoms.Scattering.TransferKernel`, 4 theorems, 1 definition
- [Inverse-square sums over momentum transfers](PhyslibColdAtoms/Scattering/TransferShells.md): `PhyslibColdAtoms.Scattering.TransferShells`, 8 theorems, 1 definition
- [Sums over nonzero momentum transfers](PhyslibColdAtoms/Scattering/TransferSum.md): `PhyslibColdAtoms.Scattering.TransferSum`, 2 theorems, 2 definitions
- [Large momentum transfers in a contact collision](PhyslibColdAtoms/Scattering/TransferTail.md): `PhyslibColdAtoms.Scattering.TransferTail`, 6 theorems, 1 definition
- [`S` from whole trials, with several pairs and detectors that miss atoms](PhyslibColdAtoms/Scattering/TrialBell.md): `PhyslibColdAtoms.Scattering.TrialBell`, 13 theorems, 5 definitions
- [Whole trials with pairs that obey the equation of motion](PhyslibColdAtoms/Scattering/TrialLaw.md): `PhyslibColdAtoms.Scattering.TrialLaw`, 8 theorems, 4 definitions
- [`S` of whole trials from the counts of one pair](PhyslibColdAtoms/Scattering/TrialMeans.md): `PhyslibColdAtoms.Scattering.TrialMeans`, 2 theorems, 1 definition
- [From tuned inequalities to the moving-pair experiment](PhyslibColdAtoms/Scattering/TunedBell.md): `PhyslibColdAtoms.Scattering.TunedBell`, 3 theorems, 0 definitions
- [Attaining the minimum with one fixed strip](PhyslibColdAtoms/Scattering/TunedRun.md): `PhyslibColdAtoms.Scattering.TunedRun`, 5 theorems, 4 definitions
- [From two atoms in space to the radial equation](PhyslibColdAtoms/Scattering/TwoAtoms.md): `PhyslibColdAtoms.Scattering.TwoAtoms`, 8 theorems, 3 definitions
- [The Bell test on two Gaussian atoms](PhyslibColdAtoms/Scattering/TwoGaussianBell.md): `PhyslibColdAtoms.Scattering.TwoGaussianBell`, 14 theorems, 2 definitions
- [The wave of two Gaussian atoms in the total and the relative momentum](PhyslibColdAtoms/Scattering/TwoGaussians.md): `PhyslibColdAtoms.Scattering.TwoGaussians`, 15 theorems, 3 definitions
- [Functions with two bounded slopes](PhyslibColdAtoms/Scattering/TwoSlopes.md): `PhyslibColdAtoms.Scattering.TwoSlopes`, 18 theorems, 1 definition
- [A unitary flow from the inverse of its generator](PhyslibColdAtoms/Scattering/UnitaryFlow.md): `PhyslibColdAtoms.Scattering.UnitaryFlow`, 22 theorems, 3 definitions
- [Vacuum waves for the photon momenta of a Bragg pulse](PhyslibColdAtoms/Scattering/VacuumPhotons.md): `PhyslibColdAtoms.Scattering.VacuumPhotons`, 3 theorems, 2 definitions
- [Virtual photons](PhyslibColdAtoms/Scattering/Virtual.md): `PhyslibColdAtoms.Scattering.Virtual`, 11 theorems, 5 definitions
- [An integral equation with a kernel that depends smoothly on a parameter](PhyslibColdAtoms/Scattering/VolterraSlopes.md): `PhyslibColdAtoms.Scattering.VolterraSlopes`, 22 theorems, 7 definitions
- [The scattering wave far away](PhyslibColdAtoms/Scattering/WaveFarAway.md): `PhyslibColdAtoms.Scattering.WaveFarAway`, 18 theorems, 4 definitions
- [The scattering wave of two atoms in space](PhyslibColdAtoms/Scattering/WaveInSpace.md): `PhyslibColdAtoms.Scattering.WaveInSpace`, 8 theorems, 3 definitions
- [There is only one scattering wave](PhyslibColdAtoms/Scattering/WaveUnique.md): `PhyslibColdAtoms.Scattering.WaveUnique`, 5 theorems, 1 definition
- [The scattering waves of a range of energies](PhyslibColdAtoms/Scattering/WavesOfARange.md): `PhyslibColdAtoms.Scattering.WavesOfARange`, 8 theorems, 3 definitions
- [A radial wave known only through its averages solves the radial equation](PhyslibColdAtoms/Scattering/WeakRadial.md): `PhyslibColdAtoms.Scattering.WeakRadial`, 20 theorems, 1 definition
- [From a wave in space to one radial wave for each angular momentum](PhyslibColdAtoms/Scattering/WeakWave.md): `PhyslibColdAtoms.Scattering.WeakWave`, 10 theorems, 3 definitions
- [A flying atom in the whole light of its beams](PhyslibColdAtoms/Scattering/WholeAtom.md): `PhyslibColdAtoms.Scattering.WholeAtom`, 19 theorems, 5 definitions
- [A two-level atom in the whole light of two beams](PhyslibColdAtoms/Scattering/WholeLight.md): `PhyslibColdAtoms.Scattering.WholeLight`, 11 theorems, 8 definitions
- [Whole light that is good enough exists](PhyslibColdAtoms/Scattering/WholeLightExist.md): `PhyslibColdAtoms.Scattering.WholeLightExist`, 1 theorem, 0 definitions
- [The whole pair at the start of the pulses](PhyslibColdAtoms/Scattering/WholePair.md): `PhyslibColdAtoms.Scattering.WholePair`, 17 theorems, 3 definitions
- [Keeping pairs outside the momentum windows in the Bell test](PhyslibColdAtoms/Scattering/WholePairTable.md): `PhyslibColdAtoms.Scattering.WholePairTable`, 4 theorems, 3 definitions
- [The counts of the selected momenta don't notice the other atoms](PhyslibColdAtoms/Scattering/WholeWave.md): `PhyslibColdAtoms.Scattering.WholeWave`, 22 theorems, 2 definitions
- [A fixed strip with a width tolerance](PhyslibColdAtoms/Scattering/WidthTolerance.md): `PhyslibColdAtoms.Scattering.WidthTolerance`, 5 theorems, 1 definition
- [Uniform score bounds through the earlier time interval](PhyslibColdAtoms/Scattering/WindowBounds.md): `PhyslibColdAtoms.Scattering.WindowBounds`, 5 theorems, 1 definition
- [How often may the two local momentum filters disagree?](PhyslibColdAtoms/Scattering/WindowMismatch.md): `PhyslibColdAtoms.Scattering.WindowMismatch`, 4 theorems, 2 definitions
- [Limits on retuning the error inequalities](PhyslibColdAtoms/Scattering/YoungBounds.md): `PhyslibColdAtoms.Scattering.YoungBounds`, 4 theorems, 3 definitions

`Simulation/`

- [Interpolating two measured field components](PhyslibColdAtoms/Simulation/FieldSampling.md): `PhyslibColdAtoms.Simulation.FieldSampling`, 6 theorems, 15 definitions
- [A step that loses energy while keeping the atoms](PhyslibColdAtoms/Simulation/DissipativeStep.md): `PhyslibColdAtoms.Simulation.DissipativeStep`, 19 theorems, 15 definitions
- [Random collisions one trial at a time](PhyslibColdAtoms/Simulation/JumpStep.md): `PhyslibColdAtoms.Simulation.JumpStep`, 19 theorems, 1 definition
- [Damping and noise with a finite step](PhyslibColdAtoms/Simulation/LinearDamping.md): `PhyslibColdAtoms.Simulation.LinearDamping`, 11 theorems, 1 definition
- [Kinetic energy of a cloud in a moving frame](PhyslibColdAtoms/Simulation/MovingFrame.md): `PhyslibColdAtoms.Simulation.MovingFrame`, 14 theorems, 2 definitions
- [Tracking a zero by corrections to a measured field](PhyslibColdAtoms/Simulation/NoisyTracking.md): `PhyslibColdAtoms.Simulation.NoisyTracking`, 23 theorems, 8 definitions
- [Pair collisions of numbered atoms that depend on who is already there](PhyslibColdAtoms/Simulation/PairCollisions.md): `PhyslibColdAtoms.Simulation.PairCollisions`, 14 theorems, 6 definitions
- [Moves of particles that keep the books exactly](PhyslibColdAtoms/Simulation/ParticleMoves.md): `PhyslibColdAtoms.Simulation.ParticleMoves`, 9 theorems, 7 definitions
- [Changes of a score in two observations of a population](PhyslibColdAtoms/Simulation/PopulationBalance.md): `PhyslibColdAtoms.Simulation.PopulationBalance`, 9 theorems, 5 definitions
- [Motion and changes of membership with uncertain positions](PhyslibColdAtoms/Simulation/PopulationBounds.md): `PhyslibColdAtoms.Simulation.PopulationBounds`, 18 theorems, 4 definitions
- [How often to observe moving particles](PhyslibColdAtoms/Simulation/PopulationRecovery.md): `PhyslibColdAtoms.Simulation.PopulationRecovery`, 7 theorems, 6 definitions
- [When does adding observations preserve a track?](PhyslibColdAtoms/Simulation/PopulationSchedule.md): `PhyslibColdAtoms.Simulation.PopulationSchedule`, 8 theorems, 5 definitions
- [A classical field on finitely many modes](PhyslibColdAtoms/Simulation/ProjectedField.md): `PhyslibColdAtoms.Simulation.ProjectedField`, 8 theorems, 6 definitions
- [How many runs a mean needs](PhyslibColdAtoms/Simulation/Sampling.md): `PhyslibColdAtoms.Simulation.Sampling`, 6 theorems, 1 definition
- [Errors of a split time step](PhyslibColdAtoms/Simulation/SplitStep.md): `PhyslibColdAtoms.Simulation.SplitStep`, 19 theorems, 4 definitions
- [The symmetric step of a unitary motion: error from the commutators](PhyslibColdAtoms/Simulation/SplitStepUnitary.md): `PhyslibColdAtoms.Simulation.SplitStepUnitary`, 10 theorems, 4 definitions
- [Choosing the number of observations for a track](PhyslibColdAtoms/Simulation/TrackingBudget.md): `PhyslibColdAtoms.Simulation.TrackingBudget`, 4 theorems, 6 definitions
- [Vortex winding through a spacetime cell](PhyslibColdAtoms/Simulation/VortexCell.md): `PhyslibColdAtoms.Simulation.VortexCell`, 12 theorems, 5 definitions
- [Conservation of vortex winding on a spacetime grid](PhyslibColdAtoms/Simulation/VortexGrid.md): `PhyslibColdAtoms.Simulation.VortexGrid`, 12 theorems, 10 definitions
- [Vortex paths and loops on a finite grid](PhyslibColdAtoms/Simulation/VortexPaths.md): `PhyslibColdAtoms.Simulation.VortexPaths`, 13 theorems, 5 definitions
- [When vertex samples recover the winding of a field](PhyslibColdAtoms/Simulation/VortexSampling.md): `PhyslibColdAtoms.Simulation.VortexSampling`, 11 theorems, 4 definitions

`TimeOfFlight/`

- [Classical atoms in flight](PhyslibColdAtoms/TimeOfFlight/Ballistic.md): `PhyslibColdAtoms.TimeOfFlight.Ballistic`, 10 theorems, 3 definitions
- [A Thomas-Fermi condensate released from its trap](PhyslibColdAtoms/TimeOfFlight/CondensateExpansion.md): `PhyslibColdAtoms.TimeOfFlight.CondensateExpansion`, 9 theorems, 5 definitions
- [After a long flight there are no atoms where no momentum points](PhyslibColdAtoms/TimeOfFlight/Cones.md): `PhyslibColdAtoms.TimeOfFlight.Cones`, 2 theorems, 0 definitions
- [How fast every axis of a released condensate expands](PhyslibColdAtoms/TimeOfFlight/ExpansionRates.md): `PhyslibColdAtoms.TimeOfFlight.ExpansionRates`, 18 theorems, 3 definitions
- [A long flight shows the momentum distribution](PhyslibColdAtoms/TimeOfFlight/FarField.md): `PhyslibColdAtoms.TimeOfFlight.FarField`, 18 theorems, 3 definitions
- [The wave itself after a long flight](PhyslibColdAtoms/TimeOfFlight/FarWave.md): `PhyslibColdAtoms.TimeOfFlight.FarWave`, 11 theorems, 2 definitions
- [A released matter wave: free flight and free fall](PhyslibColdAtoms/TimeOfFlight/FreeWave.md): `PhyslibColdAtoms.TimeOfFlight.FreeWave`, 7 theorems, 2 definitions
- [A released cloud with quantum pressure, in terms of a few averages](PhyslibColdAtoms/TimeOfFlight/MomentEquations.md): `PhyslibColdAtoms.TimeOfFlight.MomentEquations`, 19 theorems, 8 definitions
- [What the quantum pressure does to a released condensate](PhyslibColdAtoms/TimeOfFlight/QuantumPressure.md): `PhyslibColdAtoms.TimeOfFlight.QuantumPressure`, 20 theorems, 4 definitions
- [Clouds that only change their scale](PhyslibColdAtoms/TimeOfFlight/Rescale.md): `PhyslibColdAtoms.TimeOfFlight.Rescale`, 10 theorems, 1 definition
- [The scaling equations of a released condensate](PhyslibColdAtoms/TimeOfFlight/ScalingEquations.md): `PhyslibColdAtoms.TimeOfFlight.ScalingEquations`, 22 theorems, 1 definition
- [An ideal gas released from a harmonic trap](PhyslibColdAtoms/TimeOfFlight/TrapRelease.md): `PhyslibColdAtoms.TimeOfFlight.TrapRelease`, 10 theorems, 3 definitions
- [The size of a cloud without a trap](PhyslibColdAtoms/TimeOfFlight/Virial.md): `PhyslibColdAtoms.TimeOfFlight.Virial`, 23 theorems, 5 definitions

`Trap/`

- [The product waves are all the levels of the trap](PhyslibColdAtoms/Trap/AllLevels.md): `PhyslibColdAtoms.Trap.AllLevels`, 41 theorems, 8 definitions
- [A count law with a different rate after each kick](PhyslibColdAtoms/Trap/ClockProfile.md): `PhyslibColdAtoms.Trap.ClockProfile`, 10 theorems, 2 definitions
- [Products of oscillator levels are complete in `d` dimensions](PhyslibColdAtoms/Trap/Completeness.md): `PhyslibColdAtoms.Trap.Completeness`, 4 theorems, 0 definitions
- [How well does the rate at rest predict a run of cooling cycles?](PhyslibColdAtoms/Trap/CoolingRun.md): `PhyslibColdAtoms.Trap.CoolingRun`, 5 theorems, 2 definitions
- [Fourth-order errors in the fastest six-beam setting](PhyslibColdAtoms/Trap/CoolingWindow.md): `PhyslibColdAtoms.Trap.CoolingWindow`, 4 theorems, 0 definitions
- [Counting points under a sloping plane](PhyslibColdAtoms/Trap/Counting.md): `PhyslibColdAtoms.Trap.Counting`, 15 theorems, 2 definitions
- [Radiation pressure, friction and the spring in six beams](PhyslibColdAtoms/Trap/Doppler.md): `PhyslibColdAtoms.Trap.Doppler`, 20 theorems, 13 definitions
- [From the radiative jump to pressure and recoil](PhyslibColdAtoms/Trap/DopplerAtom.md): `PhyslibColdAtoms.Trap.DopplerAtom`, 10 theorems, 2 definitions
- [Fastest linear cooling for a temperature budget](PhyslibColdAtoms/Trap/DopplerDesign.md): `PhyslibColdAtoms.Trap.DopplerDesign`, 12 theorems, 2 definitions
- [Recoil and the Doppler limit](PhyslibColdAtoms/Trap/DopplerLimit.md): `PhyslibColdAtoms.Trap.DopplerLimit`, 17 theorems, 6 definitions
- [A speed range for linear friction](PhyslibColdAtoms/Trap/DopplerRange.md): `PhyslibColdAtoms.Trap.DopplerRange`, 5 theorems, 0 definitions
- [Stopping the recoil clock and bounding its mean](PhyslibColdAtoms/Trap/JumpClock.md): `PhyslibColdAtoms.Trap.JumpClock`, 5 theorems, 1 definition
- [Levels of an anisotropic harmonic trap](PhyslibColdAtoms/Trap/Levels.md): `PhyslibColdAtoms.Trap.Levels`, 15 theorems, 8 definitions
- [Scattering and recoil heating at nonzero axial velocity](PhyslibColdAtoms/Trap/MovingRates.md): `PhyslibColdAtoms.Trap.MovingRates`, 8 theorems, 4 definitions
- [Leaving a Doppler interval during an observation](PhyslibColdAtoms/Trap/MovingRecoil.md): `PhyslibColdAtoms.Trap.MovingRecoil`, 11 theorems, 2 definitions
- [Recoil when the number of scattered photons fluctuates](PhyslibColdAtoms/Trap/RecoilCounts.md): `PhyslibColdAtoms.Trap.RecoilCounts`, 7 theorems, 3 definitions
- [A photon count bound for a moving atom](PhyslibColdAtoms/Trap/RecoilFlux.md): `PhyslibColdAtoms.Trap.RecoilFlux`, 11 theorems, 2 definitions
- [Mean squared photon count before a stopping level](PhyslibColdAtoms/Trap/StoppedMoment.md): `PhyslibColdAtoms.Trap.StoppedMoment`, 2 theorems, 0 definitions
- [A moving atom between two beams on distinct transitions](PhyslibColdAtoms/Trap/VAtom.md): `PhyslibColdAtoms.Trap.VAtom`, 7 theorems, 9 definitions
- [Two independent emissions in a V atom](PhyslibColdAtoms/Trap/VChannel.md): `PhyslibColdAtoms.Trap.VChannel`, 5 theorems, 1 definition
- [Friction from two optical Bloch transitions and from a rate model](PhyslibColdAtoms/Trap/VForce.md): `PhyslibColdAtoms.Trap.VForce`, 9 theorems, 4 definitions
- [A uniform error bound for the two-beam force](PhyslibColdAtoms/Trap/VForceBound.md): `PhyslibColdAtoms.Trap.VForceBound`, 3 theorems, 0 definitions
- [The stationary density matrix for two distinct transitions](PhyslibColdAtoms/Trap/VState.md): `PhyslibColdAtoms.Trap.VState`, 6 theorems, 5 definitions
