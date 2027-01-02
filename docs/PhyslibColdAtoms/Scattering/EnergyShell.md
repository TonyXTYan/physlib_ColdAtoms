# Counting lattice sites in a kinetic energy interval

Module `PhyslibColdAtoms.Scattering.EnergyShell`, source [`PhyslibColdAtoms/Scattering/EnergyShell.lean`](../../../PhyslibColdAtoms/Scattering/EnergyShell.lean).

## Overview

In three dimensions the free kinetic energy is proportional to the
squared length of the wave vector. For a shifted lattice of spacing h,
count the sites with squared length within r of y and length at most B.
The estimate is uniform in the shift and in the centre y of the interval.

Each lattice cell has volume h³. Within a cell the length changes by
at most h, so the squared length changes by at most 3hB when h ≤ B.
The resulting spherical shell has outer radius at most 2B. Subtracting
the volumes of its two balls gives an upper bound linear in r + 3hB.

## Key results

* `cell_count_le` bounds the number of cells contained in a region of finite volume.
* `energyShell_volume_le` bounds the total cell volume of sites in the shell.
* `energyShell_card_le_of_mem` applies the radius bound only at selected sites.
* `energyShell_card_le` selects sites from a set of bounded wave vectors.

## Hypotheses

The spacing is positive, B is at least the spacing and r is nonnegative.
The set of sites is finite and the shift can be any vector. The estimate
allows zero width, repeated energies and the origin.

### `PhyslibColdAtoms.BoxSum.cell_count_le`

**Counting by cells.** If all points assigned to sites in A lie
in a measurable region D, the cells have total volume at most that of D.

```lean
theorem PhyslibColdAtoms.BoxSum.cell_count_le {h : ℝ} {A : Finset (Fin 3 → ℤ)} (hh : 0 < h)
  {D : Set PhyslibColdAtoms.Scattering.Space3} (hm : MeasurableSet D)
  (hf : MeasureTheory.volume D ≠ ⊤)
  (hs :
    ∀ (x : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.BoxSum.nearest h x ∈ A → x ∈ D) :
  h ^ 3 * ↑A.card ≤ MeasureTheory.volume.real D
```

Hypotheses:

- `hh : 0 < h`
- `hm : MeasurableSet D`
- `hf : MeasureTheory.volume D ≠ ⊤`
- `hs : ∀ (x : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.BoxSum.nearest h x ∈ A → x ∈ D`

### `PhyslibColdAtoms.BoxSum.energyShell_volume_le`

**Volume of the selected cells.** For wave vectors of length at most
B in a single squared-length interval, the bound is independent of the
centre y. The term 3hB accounts for variation within each cell.

```lean
theorem PhyslibColdAtoms.BoxSum.energyShell_volume_le {h B r y : ℝ} {K : PhyslibColdAtoms.Scattering.Space3}
  {A : Finset (Fin 3 → ℤ)} (hh : 0 < h) (hB : h ≤ B) (hr : 0 ≤ r)
  (hK : ∀ q ∈ A, ‖K + PhyslibColdAtoms.BoxSum.point h q‖ ≤ B)
  (hE : ∀ q ∈ A, |‖K + PhyslibColdAtoms.BoxSum.point h q‖ ^ 2 - y| ≤ r) :
  h ^ 3 * ↑A.card ≤ 8 * Real.pi * B * (r + 3 * h * B)
```

Hypotheses:

- `hh : 0 < h`
- `hB : h ≤ B`
- `hr : 0 ≤ r`
- `hK : ∀ q ∈ A, ‖K + PhyslibColdAtoms.BoxSum.point h q‖ ≤ B`
- `hE : ∀ q ∈ A, |‖K + PhyslibColdAtoms.BoxSum.point h q‖ ^ 2 - y| ≤ r`

### `PhyslibColdAtoms.BoxSum.energyShell_card_le_of_mem`

**Counting in a squared-length interval.** Only the selected wave
vectors need a radius bound.

```lean
theorem PhyslibColdAtoms.BoxSum.energyShell_card_le_of_mem {h B r y : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} {A : Finset (Fin 3 → ℤ)} (hh : 0 < h) (hB : h ≤ B)
  (hr : 0 ≤ r)
  (hK :
    ∀ q ∈ A,
      |‖K + PhyslibColdAtoms.BoxSum.point h q‖ ^ 2 - y| ≤ r →
        ‖K + PhyslibColdAtoms.BoxSum.point h q‖ ≤ B) :
  h ^ 3 * ↑{q ∈ A | |‖K + PhyslibColdAtoms.BoxSum.point h q‖ ^ 2 - y| ≤ r}.card ≤
    8 * Real.pi * B * (r + 3 * h * B)
```

Hypotheses:

- `hh : 0 < h`
- `hB : h ≤ B`
- `hr : 0 ≤ r`
- `hK : ∀ q ∈ A, |‖K + PhyslibColdAtoms.BoxSum.point h q‖ ^ 2 - y| ≤ r → ‖K + PhyslibColdAtoms.BoxSum.point h q‖ ≤ B`

### `PhyslibColdAtoms.BoxSum.energyShell_card_le`

**Counting in a finite cut-off.** If every retained wave vector
has length at most B, the same estimate works for every centre y.

```lean
theorem PhyslibColdAtoms.BoxSum.energyShell_card_le {h B r y : ℝ} {K : PhyslibColdAtoms.Scattering.Space3}
  {A : Finset (Fin 3 → ℤ)} (hh : 0 < h) (hB : h ≤ B) (hr : 0 ≤ r)
  (hK : ∀ q ∈ A, ‖K + PhyslibColdAtoms.BoxSum.point h q‖ ≤ B) :
  h ^ 3 * ↑{q ∈ A | |‖K + PhyslibColdAtoms.BoxSum.point h q‖ ^ 2 - y| ≤ r}.card ≤
    8 * Real.pi * B * (r + 3 * h * B)
```

Hypotheses:

- `hh : 0 < h`
- `hB : h ≤ B`
- `hr : 0 ≤ r`
- `hK : ∀ q ∈ A, ‖K + PhyslibColdAtoms.BoxSum.point h q‖ ≤ B`
