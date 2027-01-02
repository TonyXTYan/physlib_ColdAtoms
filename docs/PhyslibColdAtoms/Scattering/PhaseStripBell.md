# All-pair Bell score with 901 momentum strips

Module `PhyslibColdAtoms.Scattering.PhaseStripBell`, source [`PhyslibColdAtoms/Scattering/PhaseStripBell.lean`](../../../PhyslibColdAtoms/Scattering/PhaseStripBell.lean).

## Overview

At the fixed flight time 10⁹, use all 901 strips of the first input
and their translates by the same kick. A single drive and phase apply
across every strip at each setting. Only the kinetic frequencies vary
with momentum. Sum the nine outcome weights over the full selection,
add the rejected pairs to the double miss and divide by the weight of
the entire packet.

## Key results

* `phaseStrip_frequencies` identifies the physical kinetic energies
  in both ladders at every admitted label and every integer rung.
* `phaseStrip_marginals` shows that changing one pulse leaves the
  remote distribution unchanged, including the probability of a miss.
* `everyPhaseStripPair` gives the normalised law and the strict
  all-pair bound S > 2 + 1.9 × 10⁻¹¹ for calibrated pulses.
* `nominalPhaseStripPair` instantiates the bound at the nominal settings.

## Hypotheses

One distinguishable pair per trial, total momentum zero, both masses one,
ℏ = 1 and unit hard sphere. The incoming shell already has correlations.
Absolute L² preparation error is at most 10⁻⁹. Coherent local filters
precede the independent settings. After the flight the two stationary
effective lattices act independently for 1600π model time units with no
further interaction or spontaneous emission. Detection is independently
85% efficient on each side. Only a detected atom on rung one scores −1.
The bound concerns the expectation at one flight time.

### `PhyslibColdAtoms.Scattering.KickSelection.strips`

All 901 strips obey the same calibration limit. The filter is
independent of the choice of pulse on either side.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.strips : PhyslibColdAtoms.Scattering.KickSelection
```

Definition:

```lean
noncomputable def KickSelection.strips : KickSelection where
  labels := phaseWindow
  measurable := measurableSet_phaseWindow
  subset := phaseWindow_subset
  detuning := fun hk => (phaseWindow_detuning hk).le.trans (by norm_num)
```

### `PhyslibColdAtoms.Scattering.phaseStrip_frequencies`

On every strip the scaled frequencies are those of the two opposite
kicks with the average of the two input energies subtracted.

```lean
theorem PhyslibColdAtoms.Scattering.phaseStrip_frequencies {θ : ℝ}
  (p : PhyslibColdAtoms.Scattering.KickSetting θ) {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow) (n : ℤ) :
  (PhyslibColdAtoms.Scattering.KickSelection.strips.pulse p k).freq n =
      64 *
        (‖k + ↑n • PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
          (‖k‖ ^ 2 + ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4) ∧
    (PhyslibColdAtoms.Scattering.KickSelection.strips.pulse p k).freq n =
      64 *
        (‖-k + ↑n • -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
          (‖-k‖ ^ 2 + ‖-k + -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4)
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow`

### `PhyslibColdAtoms.Scattering.phaseStrip_central`

Every input of the original window still experiences exactly the
same calibrated pulse after admitting the other 900 strips.

```lean
theorem PhyslibColdAtoms.Scattering.phaseStrip_central {θ : ℝ}
  (p : PhyslibColdAtoms.Scattering.KickSetting θ) {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow) :
  PhyslibColdAtoms.Scattering.KickSelection.strips.pulse p k = p.pulse k
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow`

### `PhyslibColdAtoms.Scattering.phaseStrip_marginals`

Each of the two recorded marginal distributions is independent of
the setting at the other station. This includes all missed detections.

```lean
theorem PhyslibColdAtoms.Scattering.phaseStrip_marginals {α β α' β' : ℝ}
  (p : PhyslibColdAtoms.Scattering.KickSetting α) (q : PhyslibColdAtoms.Scattering.KickSetting β)
  (p' : PhyslibColdAtoms.Scattering.KickSetting α')
  (q' : PhyslibColdAtoms.Scattering.KickSetting β')
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (i j : PhyslibQuantumMechanics.Bell.Click) :
  ∑ l, PhyslibColdAtoms.Scattering.KickSelection.strips.table p q x i l =
      ∑ l, PhyslibColdAtoms.Scattering.KickSelection.strips.table p q' x i l ∧
    ∑ l, PhyslibColdAtoms.Scattering.KickSelection.strips.table p q x l j =
      ∑ l, PhyslibColdAtoms.Scattering.KickSelection.strips.table p' q x l j
```

### `PhyslibColdAtoms.Scattering.everyPhaseStripPair`

At time 10⁹ every pair contributes to the detector law and CHSH.
The excess follows from the measured packet's weight and mismatch
bounds for all allowed preparations and calibrated settings.

```lean
theorem PhyslibColdAtoms.Scattering.everyPhaseStripPair (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g;
  (∀ {α β : ℝ} (p : PhyslibColdAtoms.Scattering.KickSetting α)
      (q : PhyslibColdAtoms.Scattering.KickSetting β),
      (∀ (i j : PhyslibQuantumMechanics.Bell.Click),
          0 ≤ PhyslibColdAtoms.Scattering.KickSelection.strips.table p q x i j) ∧
        ∑ i, ∑ j, PhyslibColdAtoms.Scattering.KickSelection.strips.table p q x i j = 1) ∧
    2 + 19 / 10 ^ 12 < PhyslibColdAtoms.Scattering.KickSelection.strips.chsh a b c d x
```

Hypotheses:

- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.nominalPhaseStripPair`

The exact shell and the four nominal pulses meet the hypotheses.

```lean
theorem PhyslibColdAtoms.Scattering.nominalPhaseStripPair :
  2 + 19 / 10 ^ 12 <
    PhyslibColdAtoms.Scattering.KickSelection.strips.chsh
      (PhyslibColdAtoms.Scattering.KickSetting.nominal 0)
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (Real.pi / 2))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (3 * Real.pi / 4))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (5 * Real.pi / 4))
      (PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000
        PhyslibColdAtoms.Scattering.shellInput)
```
