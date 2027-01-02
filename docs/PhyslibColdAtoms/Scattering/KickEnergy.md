# The kinetic energies of the two Bragg ladders

Module `PhyslibColdAtoms.Scattering.KickEnergy`, source [`PhyslibColdAtoms/Scattering/KickEnergy.lean`](../../../PhyslibColdAtoms/Scattering/KickEnergy.lean).

## Overview

For each momentum in the first window, the local ladders start at `k` and
`-k` and run in opposite directions. Both have the same kinetic energies.
Subtract the mean of the first two energies and multiply by 64 to use
the frequency convention of the one-dimensional Bragg splitter.

## Key results

* `kick_energy` and `kick_energy_neg` identify the frequency at every rung.
* `kickDetuning_le` verifies the detuning tolerance of `0.0001` throughout
  the first window.
* `kick_rung_unique` gives each momentum on the ladders a unique starting
  point in the first window and a unique integer rung.

## Hypotheses

The atoms have mass one, the total momentum is zero and ħ is one. The
rescaling concerns kinetic frequencies. The drive strength and duration
must use the corresponding units when applying a pulse estimate.

### `PhyslibColdAtoms.Scattering.kickDetuning`

Signed frequency difference between rungs zero and one in the rescaled units.

```lean
def PhyslibColdAtoms.Scattering.kickDetuning (k : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def kickDetuning (k : Space3) : ℝ := 32 * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.continuous_kickDetuning`

The two-rung detuning varies continuously across the ladder labels.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_kickDetuning :
  Continuous PhyslibColdAtoms.Scattering.kickDetuning
```

### `PhyslibColdAtoms.Scattering.kickDetuning_le`

The incident window fits inside the certified detuning range.

```lean
theorem PhyslibColdAtoms.Scattering.kickDetuning_le {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow) :
  |PhyslibColdAtoms.Scattering.kickDetuning k| ≤ 1e-4
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow`

### `PhyslibColdAtoms.Scattering.kick_doppler`

The longitudinal offset in the Bragg frequency convention has the opposite sign.

```lean
theorem PhyslibColdAtoms.Scattering.kick_doppler (k : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibQuantumMechanics.Bragg.dopplerDetuning 1 (1 / 2) 2
      (-PhyslibColdAtoms.Scattering.kickDetuning k / 4) =
    PhyslibColdAtoms.Scattering.kickDetuning k
```

### `PhyslibColdAtoms.Scattering.kick_energy`

Alice's kinetic frequencies in units of 1/64, measured from the mean
of the energies of rungs zero and one.

```lean
theorem PhyslibColdAtoms.Scattering.kick_energy (k : PhyslibColdAtoms.Scattering.Space3) (n : ℤ) :
  64 *
      (‖k + ↑n • PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
        (‖k‖ ^ 2 + ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4) =
    PhyslibQuantumMechanics.Bragg.braggFreq 1 (1 / 2) 2
      (-PhyslibColdAtoms.Scattering.kickDetuning k / 4) n
```

### `PhyslibColdAtoms.Scattering.kick_energy_neg`

Bob starts at the opposite momentum and receives the opposite kick.

```lean
theorem PhyslibColdAtoms.Scattering.kick_energy_neg (k : PhyslibColdAtoms.Scattering.Space3) (n : ℤ) :
  64 *
      (‖-k + ↑n • -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
        (‖-k‖ ^ 2 + ‖-k + -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4) =
    PhyslibQuantumMechanics.Bragg.braggFreq 1 (1 / 2) 2
      (-PhyslibColdAtoms.Scattering.kickDetuning k / 4) n
```

### `PhyslibColdAtoms.Scattering.transverse_rung_unique`

Distinct ladder labels cannot name the same momentum. Two starting
points are less than 1/16 apart, while one kick already exceeds that.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_rung_unique {k l : PhyslibColdAtoms.Scattering.Space3}
  {n m : ℤ} (hk : k ∈ PhyslibColdAtoms.Scattering.transverseRegion)
  (hl : l ∈ PhyslibColdAtoms.Scattering.transverseRegion)
  (h : k + ↑n • PhyslibColdAtoms.Scattering.kickQ = l + ↑m • PhyslibColdAtoms.Scattering.kickQ) :
  k = l ∧ n = m
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.transverseRegion`
- `hl : l ∈ PhyslibColdAtoms.Scattering.transverseRegion`
- `h : k + ↑n • PhyslibColdAtoms.Scattering.kickQ = l + ↑m • PhyslibColdAtoms.Scattering.kickQ`

### `PhyslibColdAtoms.Scattering.kick_rung_unique`

The central window inherits uniqueness of the momentum ladder labels.

```lean
theorem PhyslibColdAtoms.Scattering.kick_rung_unique {k l : PhyslibColdAtoms.Scattering.Space3} {n m : ℤ}
  (hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow)
  (hl : l ∈ PhyslibColdAtoms.Scattering.kickWindow)
  (h : k + ↑n • PhyslibColdAtoms.Scattering.kickQ = l + ↑m • PhyslibColdAtoms.Scattering.kickQ) :
  k = l ∧ n = m
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow`
- `hl : l ∈ PhyslibColdAtoms.Scattering.kickWindow`
- `h : k + ↑n • PhyslibColdAtoms.Scattering.kickQ = l + ↑m • PhyslibColdAtoms.Scattering.kickQ`

### `PhyslibColdAtoms.Scattering.transverse_rung_mem_iff`

A mode of a ladder belongs to the two input windows precisely at rungs zero and one.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_rung_mem_iff {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion) {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ W) (n : ℤ) :
  k + ↑n • PhyslibColdAtoms.Scattering.kickQ ∈
      W ∪ (fun l => l + PhyslibColdAtoms.Scattering.kickQ) '' W ↔
    n = 0 ∨ n = 1
```

Hypotheses:

- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`
- `hk : k ∈ W`

### `PhyslibColdAtoms.Scattering.kick_rung_mem_iff`

Only rungs zero and one lie in the two central input windows.

```lean
theorem PhyslibColdAtoms.Scattering.kick_rung_mem_iff {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow) (n : ℤ) :
  k + ↑n • PhyslibColdAtoms.Scattering.kickQ ∈
      PhyslibColdAtoms.Scattering.kickWindow ∪
        (fun l => l + PhyslibColdAtoms.Scattering.kickQ) '' PhyslibColdAtoms.Scattering.kickWindow ↔
    n = 0 ∨ n = 1
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow`
