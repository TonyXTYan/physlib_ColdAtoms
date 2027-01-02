# A radial integral for the inverse phase gradient

Module `PhyslibColdAtoms.Scattering.PhaseIntegral`, source [`PhyslibColdAtoms/Scattering/PhaseIntegral.lean`](../../../PhyslibColdAtoms/Scattering/PhaseIntegral.lean).

## Overview

The gradient of the phase `s k + t k²` with respect to the wave number is
`s + 2 t k`. Here we integrate its inverse fourth power over
the band `[1/8, 3/8]`. At positive time the remaining integral over
`s = 1 + r` for all positive radii is finite and can be evaluated exactly.

## Key results

* `phaseWeight_anti` bounds the weight by its value at smaller distance.
* `phaseWeight_eq` gives the weight at a fixed distance.
* `integral_phaseWeight` gives the total weight integrated over the radius.
* `integral_phaseWeight_anti_time` bounds the total weight at any later time.

## Hypotheses

The slope estimate and integral evaluation use strictly positive time and
distance. The constants use the unit hard-sphere band and kinetic coefficient.

### `PhyslibColdAtoms.Scattering.phaseWeight`

The integral of the inverse fourth power of the phase gradient over the shell.

```lean
def PhyslibColdAtoms.Scattering.phaseWeight (s t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def phaseWeight (s t : ℝ) : ℝ :=
  ∫ k in (1 / 8 : ℝ)..3 / 8, ((s + 2 * t * k)⁻¹ ^ 2) ^ 2
```

### `PhyslibColdAtoms.Scattering.phaseWeight_nonneg`

A nonnegative weight, including at zero time.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWeight_nonneg (s t : ℝ) :
  0 ≤ PhyslibColdAtoms.Scattering.phaseWeight s t
```

### `PhyslibColdAtoms.Scattering.phaseWeight_anti`

At positive time increasing the distance can only decrease the weight.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWeight_anti {s u t : ℝ} (hs : 0 < s) (hsu : s ≤ u) (ht : 0 < t) :
  PhyslibColdAtoms.Scattering.phaseWeight u t ≤ PhyslibColdAtoms.Scattering.phaseWeight s t
```

Hypotheses:

- `hs : 0 < s`
- `hsu : s ≤ u`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.phaseWeight_anti_time`

At positive distance the weight cannot increase with time.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWeight_anti_time {s t u : ℝ} (hs : 0 < s) (ht : 0 < t)
  (htu : t ≤ u) :
  PhyslibColdAtoms.Scattering.phaseWeight s u ≤ PhyslibColdAtoms.Scattering.phaseWeight s t
```

Hypotheses:

- `hs : 0 < s`
- `ht : 0 < t`
- `htu : t ≤ u`

### `PhyslibColdAtoms.Scattering.phaseWeight_eq`

Integrating first in wave number gives a difference of inverse cubes.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWeight_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
  PhyslibColdAtoms.Scattering.phaseWeight s t =
    1 / (6 * t) * (1 / (s + t / 4) ^ 3 - 1 / (s + 3 * t / 4) ^ 3)
```

Hypotheses:

- `hs : 0 < s`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.integral_phaseWeight`

The total weight on the radial half-line, including integrability.

```lean
theorem PhyslibColdAtoms.Scattering.integral_phaseWeight {t : ℝ} (ht : 0 < t) :
  MeasureTheory.IntegrableOn (fun r => PhyslibColdAtoms.Scattering.phaseWeight (1 + r) t)
      (Set.Ioi 0) MeasureTheory.volume ∧
    ∫ (r : ℝ) in Set.Ioi 0, PhyslibColdAtoms.Scattering.phaseWeight (1 + r) t =
      1 / (12 * t) * (1 / (1 + t / 4) ^ 2 - 1 / (1 + 3 * t / 4) ^ 2)
```

Hypotheses:

- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.integral_phaseWeight_anti_time`

The same total weight bounds every later time.

```lean
theorem PhyslibColdAtoms.Scattering.integral_phaseWeight_anti_time {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
  ∫ (r : ℝ) in Set.Ioi 0, PhyslibColdAtoms.Scattering.phaseWeight (1 + r) u ≤
    ∫ (r : ℝ) in Set.Ioi 0, PhyslibColdAtoms.Scattering.phaseWeight (1 + r) t
```

Hypotheses:

- `ht : 0 < t`
- `htu : t ≤ u`
