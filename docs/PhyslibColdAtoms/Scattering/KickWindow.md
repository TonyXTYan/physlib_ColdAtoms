# Two narrow momentum windows joined by a fixed kick

Module `PhyslibColdAtoms.Scattering.KickWindow`, source [`PhyslibColdAtoms/Scattering/KickWindow.lean`](../../../PhyslibColdAtoms/Scattering/KickWindow.lean).

## Overview

The kick translates the first transverse ball onto the second. The kinetic
energies need not match across a translation. Their difference is linear in
the displacement from the plane of resonance. Restricting the first ball
to a thin box in sheared coordinates keeps the difference small, with two
directions still 1/50 wide.

## Key results

* `kickCell_volume` gives the volume for arbitrary centres and half-widths.
* `kickWindow_disjoint` separates the first window from its translate.
* `kickWindow_energy` bounds the squared momentum difference by `10⁻¹¹`.
* `kickWindow_weight` gives at least `10⁻¹⁴` of unnormalised squared
  amplitude in the first window for the incident shell profile.

## Hypotheses

The transverse centres are a quarter of a momentum unit along the first
and second axes. The weight uses Lebesgue measure in momentum space.

### `PhyslibColdAtoms.Scattering.kickQ`

The displacement between the two transverse centres.

```lean
def PhyslibColdAtoms.Scattering.kickQ : PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def kickQ : Space3 :=
  (1 / 4 : ℝ) • (haloAxis 1 : Space3) - (1 / 4 : ℝ) • (haloAxis 0 : Space3)
```

### `PhyslibColdAtoms.Scattering.kickWindow`

The first window is thin in the direction of the kick.

```lean
def PhyslibColdAtoms.Scattering.kickWindow : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def kickWindow : Set Space3 :=
  {k | |k 0 - k 1 - 1 / 4| ≤ 1 / 50000000000 ∧ |k 1| ≤ 1 / 100 ∧ |k 2| ≤ 1 / 100}
```

### `PhyslibColdAtoms.Scattering.kickQ_norm_sq`

The squared size of one step of the ladder.

```lean
theorem PhyslibColdAtoms.Scattering.kickQ_norm_sq : ‖PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 = 1 / 8
```

### `PhyslibColdAtoms.Scattering.kickQ_energy_diff`

The signed difference in squared momenta is linear in the distance
from the resonance plane.

```lean
theorem PhyslibColdAtoms.Scattering.kickQ_energy_diff (k : PhyslibColdAtoms.Scattering.Space3) :
  ‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 = (k.ofLp 0 - k.ofLp 1 - 1 / 4) / 2
```

### `PhyslibColdAtoms.Scattering.kickWindow_energy`

The shear limits the free kinetic phase drift per unit flight time.

```lean
theorem PhyslibColdAtoms.Scattering.kickWindow_energy {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow) :
  |‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2| ≤ 1 / 100000000000
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow`

### `PhyslibColdAtoms.Scattering.transverse_box`

A box containing the resonant window and small shifts along the first axis
still fits inside the transverse ball.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_box {k : PhyslibColdAtoms.Scattering.Space3}
  (hx : |k.ofLp 0 - 1 / 4| ≤ 1 / 80) (hy : |k.ofLp 1| ≤ 1 / 100) (hz : |k.ofLp 2| ≤ 1 / 100) :
  k ∈ PhyslibColdAtoms.Scattering.transverseRegion
```

Hypotheses:

- `hx : |k.ofLp 0 - 1 / 4| ≤ 1 / 80`
- `hy : |k.ofLp 1| ≤ 1 / 100`
- `hz : |k.ofLp 2| ≤ 1 / 100`

### `PhyslibColdAtoms.Scattering.kickWindow_subset`

The entire first window fits in the ball about the first centre.

```lean
theorem PhyslibColdAtoms.Scattering.kickWindow_subset :
  PhyslibColdAtoms.Scattering.kickWindow ⊆ PhyslibColdAtoms.Scattering.transverseRegion
```

### `PhyslibColdAtoms.Scattering.transverse_kick`

One kick translates any point of the first ball into the second.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_kick {k : PhyslibColdAtoms.Scattering.Space3}
  (ht : k ∈ PhyslibColdAtoms.Scattering.transverseRegion) :
  k + PhyslibColdAtoms.Scattering.kickQ ∈
    ⇑PhyslibColdAtoms.Scattering.swapTransverse '' PhyslibColdAtoms.Scattering.transverseRegion
```

Hypotheses:

- `ht : k ∈ PhyslibColdAtoms.Scattering.transverseRegion`

### `PhyslibColdAtoms.Scattering.kickWindow_shift_subset`

The translated window fits in the ball about the second centre.

```lean
theorem PhyslibColdAtoms.Scattering.kickWindow_shift_subset :
  (fun k => k + PhyslibColdAtoms.Scattering.kickQ) '' PhyslibColdAtoms.Scattering.kickWindow ⊆
    ⇑PhyslibColdAtoms.Scattering.swapTransverse '' PhyslibColdAtoms.Scattering.transverseRegion
```

### `PhyslibColdAtoms.Scattering.kickWindow_disjoint`

A momentum cannot be in both input windows.

```lean
theorem PhyslibColdAtoms.Scattering.kickWindow_disjoint :
  Disjoint PhyslibColdAtoms.Scattering.kickWindow
    ((fun k => k + PhyslibColdAtoms.Scattering.kickQ) '' PhyslibColdAtoms.Scattering.kickWindow)
```

### `PhyslibColdAtoms.Scattering.transverse_kick_norm`

Both radial momenta lie within a thirty-second of the shell centre.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_kick_norm {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.transverseRegion) :
  |‖k‖ - 1 / 4| ≤ 1 / 32 ∧ |‖k + PhyslibColdAtoms.Scattering.kickQ‖ - 1 / 4| ≤ 1 / 32
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.transverseRegion`

### `PhyslibColdAtoms.Scattering.kickWindow_norm`

Both inputs of the central window satisfy the radial bounds.

```lean
theorem PhyslibColdAtoms.Scattering.kickWindow_norm {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow) :
  |‖k‖ - 1 / 4| ≤ 1 / 32 ∧ |‖k + PhyslibColdAtoms.Scattering.kickQ‖ - 1 / 4| ≤ 1 / 32
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow`

### `PhyslibColdAtoms.Scattering.kickFrame`

Keep the transverse pair and use the displacement from resonance
as the last coordinate.

```lean
def PhyslibColdAtoms.Scattering.kickFrame (k : PhyslibColdAtoms.Scattering.Space3) : (Fin 2 → ℝ) × ℝ
```

Definition:

```lean
noncomputable def kickFrame (k : Space3) : (Fin 2 → ℝ) × ℝ :=
  (fun i => k i.succ, k 0 + (-(k 1) - 1 / 4))
```

### `PhyslibColdAtoms.Scattering.kickFrame_volume`

Shearing the first coordinate preserves momentum volume.

```lean
theorem PhyslibColdAtoms.Scattering.kickFrame_volume :
  MeasureTheory.MeasurePreserving PhyslibColdAtoms.Scattering.kickFrame MeasureTheory.volume
    MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.kickCell`

A box centred at displacement a in the sheared frame, with half-width
b along the shear and d in each of the other two coordinates.

```lean
def PhyslibColdAtoms.Scattering.kickCell (a b d : ℝ) : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def kickCell (a b d : ℝ) : Set Space3 :=
  kickFrame ⁻¹' ((univ.pi fun _ => Icc (-d) d) ×ˢ Icc (a - b) (a + b))
```

### `PhyslibColdAtoms.Scattering.mem_kickCell`

The three bounds defining a box in laboratory coordinates.

```lean
theorem PhyslibColdAtoms.Scattering.mem_kickCell {k : PhyslibColdAtoms.Scattering.Space3} {a b d : ℝ} :
  k ∈ PhyslibColdAtoms.Scattering.kickCell a b d ↔
    |k.ofLp 0 - k.ofLp 1 - 1 / 4 - a| ≤ b ∧ |k.ofLp 1| ≤ d ∧ |k.ofLp 2| ≤ d
```

### `PhyslibColdAtoms.Scattering.measurableSet_kickCell`

Any sheared box is measurable.

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_kickCell (a b d : ℝ) :
  MeasurableSet (PhyslibColdAtoms.Scattering.kickCell a b d)
```

### `PhyslibColdAtoms.Scattering.kickCell_volume`

Multiply the three full widths to obtain the exact volume.

```lean
theorem PhyslibColdAtoms.Scattering.kickCell_volume (a : ℝ) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
  MeasureTheory.volume.real (PhyslibColdAtoms.Scattering.kickCell a b d) = (2 * d) ^ 2 * (2 * b)
```

Hypotheses:

- `hb : 0 ≤ b`
- `hd : 0 ≤ d`

### `PhyslibColdAtoms.Scattering.measurableSet_kickWindow`

The sheared window is measurable for the momentum integrals.

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_kickWindow :
  MeasurableSet PhyslibColdAtoms.Scattering.kickWindow
```

### `PhyslibColdAtoms.Scattering.kickWindow_volume`

The shear preserves volume, so the three widths multiply.

```lean
theorem PhyslibColdAtoms.Scattering.kickWindow_volume :
  MeasureTheory.volume.real PhyslibColdAtoms.Scattering.kickWindow = 1 / 62500000000000
```

### `PhyslibColdAtoms.Scattering.shellBeam_sq_lower`

Lower bound for the squared shell profile on either transverse input.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_sq_lower {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : |‖k‖ - 1 / 4| ≤ 1 / 32) :
  ((15 / 16) ^ 3) ^ 2 ≤ ‖PhyslibColdAtoms.Scattering.shellBeam k‖ ^ 2
```

Hypotheses:

- `hk : |‖k‖ - 1 / 4| ≤ 1 / 32`

### `PhyslibColdAtoms.Scattering.shell_weight_on_subset`

The shell profile gives a uniform lower bound on the incident weight
of any measurable part of the first ball.

```lean
theorem PhyslibColdAtoms.Scattering.shell_weight_on_subset {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion) :
  MeasureTheory.volume.real W * ((15 / 16) ^ 3) ^ 2 ≤
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W, ‖PhyslibColdAtoms.Scattering.shellBeam k‖ ^ 2
```

Hypotheses:

- `hm : MeasurableSet W`
- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`

### `PhyslibColdAtoms.Scattering.kickWindow_weight`

The squared amplitude on the first window is large enough to survive
a small absolute perturbation of the packet.

```lean
theorem PhyslibColdAtoms.Scattering.kickWindow_weight :
  1 / 100000000000000 ≤
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.kickWindow,
      ‖PhyslibColdAtoms.Scattering.shellBeam k‖ ^ 2
```
