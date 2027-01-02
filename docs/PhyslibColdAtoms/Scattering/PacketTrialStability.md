# How close the outgoing branches must be for a Bell test

Module `PhyslibColdAtoms.Scattering.PacketTrialStability`, source [`PhyslibColdAtoms/Scattering/PacketTrialStability.lean`](../../../PhyslibColdAtoms/Scattering/PacketTrialStability.lean).

## Overview

Take the fixed splitter settings `(0, π/2)` and `(3π/4, 5π/4)`. The loss of contrast at
these settings is exactly the squared distance between the branches divided by their
total weight. This includes a phase error as well as a change of shape. The settings
can therefore be chosen before the actual outgoing amplitudes are known.

## Key results

* `packetTrialS_defect` gives the CHSH value in terms of the squared distance.
* `packetTrialS_close_joint` gives positive weight and `S > 2` at 85% efficiency when
  the sum of the squared errors from a common nonzero packet `f` is at most `‖f‖²/24`.
* `packetTrialS_close` and `packetTrialS_close_of_integral` suffice when each branch is
  within `‖f‖/8` of `f` in the mean square norm.

## Hypotheses

One pair is prepared in the two branches before choosing the settings. Ideal local splitters
pair corresponding modes. The label integrated over can include momentum or a random source
label. Losses are independent with equal efficiencies for both outcomes and settings. Every
prepared trial is kept and each missed atom scores `+1`. The error bounds concern the
amplitudes before normalisation and give no preparation rate.

### `PhyslibColdAtoms.Scattering.packetTrialS_defect`

At the fixed settings only the real part of the branch overlap contributes.
The term from two missed atoms is independent of the packet.

```lean
theorem PhyslibColdAtoms.Scattering.packetTrialS_defect.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (hp : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (η : ℝ) :
  PhyslibColdAtoms.Scattering.packetTrialS ν u w η 0 =
    2 * √2 * η ^ 2 *
        (1 - (∫ (x : X), ‖u x - w x‖ ^ 2 ∂ν) / PhyslibColdAtoms.Scattering.branchWeight ν u w) +
      2 * (1 - η) ^ 2
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `hp : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.packetTrialS_of_mismatch`

A squared mismatch of at most one twenty-fourth of the weight suffices at 85%
efficiency, even without adjusting either splitter to the overlap phase.

```lean
theorem PhyslibColdAtoms.Scattering.packetTrialS_of_mismatch.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (hp : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (hd : ∫ (x : X), ‖u x - w x‖ ^ 2 ∂ν ≤ PhyslibColdAtoms.Scattering.branchWeight ν u w / 24) :
  2003 / 1000 < PhyslibColdAtoms.Scattering.packetTrialS ν u w (17 / 20) 0
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `hp : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`
- `hd : ∫ (x : X), ‖u x - w x‖ ^ 2 ∂ν ≤ PhyslibColdAtoms.Scattering.branchWeight ν u w / 24`

### `PhyslibColdAtoms.Scattering.packetTrialS_close_joint_of_integral`

A single squared error budget for both branches, integrated over all unresolved labels.
In particular the errors need not be small at every momentum.

```lean
theorem PhyslibColdAtoms.Scattering.packetTrialS_close_joint_of_integral.{u_1} {X : Type u_1}
  [MeasurableSpace X] {ν : MeasureTheory.Measure X} {u w f : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (hf : MeasureTheory.MemLp f 2 ν)
  (hp : 0 < ∫ (x : X), ‖f x‖ ^ 2 ∂ν)
  (he : ∫ (x : X), ‖u x - f x‖ ^ 2 + ‖w x - f x‖ ^ 2 ∂ν ≤ (∫ (x : X), ‖f x‖ ^ 2 ∂ν) / 24) :
  0 < PhyslibColdAtoms.Scattering.branchWeight ν u w ∧
    2 < PhyslibColdAtoms.Scattering.packetTrialS ν u w (17 / 20) 0
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `hf : MeasureTheory.MemLp f 2 ν`
- `hp : 0 < ∫ (x : X), ‖f x‖ ^ 2 ∂ν`
- `he : ∫ (x : X), ‖u x - f x‖ ^ 2 + ‖w x - f x‖ ^ 2 ∂ν ≤ (∫ (x : X), ‖f x‖ ^ 2 ∂ν) / 24`

### `PhyslibColdAtoms.Scattering.packetTrialS_close_of_integral`

Each branch may have an error of one eighth of the reference amplitude in `L²`.

```lean
theorem PhyslibColdAtoms.Scattering.packetTrialS_close_of_integral.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w f : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (hf : MeasureTheory.MemLp f 2 ν)
  (hp : 0 < ∫ (x : X), ‖f x‖ ^ 2 ∂ν)
  (heu : ∫ (x : X), ‖u x - f x‖ ^ 2 ∂ν ≤ (∫ (x : X), ‖f x‖ ^ 2 ∂ν) / 64)
  (hew : ∫ (x : X), ‖w x - f x‖ ^ 2 ∂ν ≤ (∫ (x : X), ‖f x‖ ^ 2 ∂ν) / 64) :
  0 < PhyslibColdAtoms.Scattering.branchWeight ν u w ∧
    2 < PhyslibColdAtoms.Scattering.packetTrialS ν u w (17 / 20) 0
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `hf : MeasureTheory.MemLp f 2 ν`
- `hp : 0 < ∫ (x : X), ‖f x‖ ^ 2 ∂ν`
- `heu : ∫ (x : X), ‖u x - f x‖ ^ 2 ∂ν ≤ (∫ (x : X), ‖f x‖ ^ 2 ∂ν) / 64`
- `hew : ∫ (x : X), ‖w x - f x‖ ^ 2 ∂ν ≤ (∫ (x : X), ‖f x‖ ^ 2 ∂ν) / 64`

### `PhyslibColdAtoms.Scattering.packetTrialS_close_joint`

**Two branches close to the same packet.** For disjoint selections the two squared
errors can be paid for by the squared error of the whole scattered state.

```lean
theorem PhyslibColdAtoms.Scattering.packetTrialS_close_joint.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w f : ↥(MeasureTheory.Lp ℂ 2 ν)} (hf : 0 < ‖f‖)
  (he : ‖u - f‖ ^ 2 + ‖w - f‖ ^ 2 ≤ ‖f‖ ^ 2 / 24) :
  0 < PhyslibColdAtoms.Scattering.branchWeight ν ↑↑u ↑↑w ∧
    2 < PhyslibColdAtoms.Scattering.packetTrialS ν (↑↑u) (↑↑w) (17 / 20) 0
```

Hypotheses:

- `hf : 0 < ‖f‖`
- `he : ‖u - f‖ ^ 2 + ‖w - f‖ ^ 2 ≤ ‖f‖ ^ 2 / 24`

### `PhyslibColdAtoms.Scattering.packetTrialS_close`

**Separate `L²` error bounds** for the two branches at fixed splitter settings.

```lean
theorem PhyslibColdAtoms.Scattering.packetTrialS_close.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w f : ↥(MeasureTheory.Lp ℂ 2 ν)} (hf : 0 < ‖f‖)
  (hu : ‖u - f‖ ≤ ‖f‖ / 8) (hw : ‖w - f‖ ≤ ‖f‖ / 8) :
  0 < PhyslibColdAtoms.Scattering.branchWeight ν ↑↑u ↑↑w ∧
    2 < PhyslibColdAtoms.Scattering.packetTrialS ν (↑↑u) (↑↑w) (17 / 20) 0
```

Hypotheses:

- `hf : 0 < ‖f‖`
- `hu : ‖u - f‖ ≤ ‖f‖ / 8`
- `hw : ‖w - f‖ ≤ ‖f‖ / 8`
