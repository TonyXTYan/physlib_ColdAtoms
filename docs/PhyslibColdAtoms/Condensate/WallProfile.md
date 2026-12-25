# A condensate at a hard wall

Module `PhyslibColdAtoms.Condensate.WallProfile`, source [`PhyslibColdAtoms/Condensate/WallProfile.lean`](../../../PhyslibColdAtoms/Condensate/WallProfile.lean).

## Overview

At a hard wall the wave of a condensate must vanish, and it comes back to its bulk value `√n` over the
healing length `ξ = ħ/√(m g n)`:

  `φ(z) = √n tanh(z/ξ)`.

This solves the Gross-Pitaevskii equation with the chemical potential `g n` of the uniform gas. The wall
pushes the atoms of a layer of thickness `ξ` away.

## Key results

* `wallWave_solves` : the equation `-(ħ²/2m)φ'' + gφ³ = gnφ`, with `φ(0) = 0`.
* `integral_missing` : `∫₀^∞ (n - φ²) dz = n ξ`.

## References

* C. J. Pethick, H. Smith, *Bose-Einstein Condensation in Dilute Gases*, section on the healing length.

### `PhyslibColdAtoms.WallProfile.healing`

Healing length `ħ/√(m g n)`, in which the wave recovers as a hyperbolic tangent.

```lean
def PhyslibColdAtoms.WallProfile.healing (m g n : ℝ) : ℝ
```

Definition:

```lean
noncomputable def healing (m g n : ℝ) : ℝ := ℏ / √(m * g * n)
```

### `PhyslibColdAtoms.WallProfile.wallWave`

The wave of a condensate with a hard wall at `z = 0`.

```lean
def PhyslibColdAtoms.WallProfile.wallWave (m g n z : ℝ) : ℝ
```

Definition:

```lean
noncomputable def wallWave (m g n z : ℝ) : ℝ := √n * (sinh (z / healing m g n) / cosh (z / healing m g n))
```

### `PhyslibColdAtoms.WallProfile.healing_pos`

```lean
theorem PhyslibColdAtoms.WallProfile.healing_pos {m g n : ℝ} (hm : 0 < m) (hg : 0 < g) (hn : 0 < n) :
  0 < PhyslibColdAtoms.WallProfile.healing m g n
```

Hypotheses:

- `hm : 0 < m`
- `hg : 0 < g`
- `hn : 0 < n`

### `PhyslibColdAtoms.WallProfile.healing_sq`

```lean
theorem PhyslibColdAtoms.WallProfile.healing_sq {m g n : ℝ} (hm : 0 < m) (hg : 0 < g) (hn : 0 < n) :
  PhyslibColdAtoms.WallProfile.healing m g n ^ 2 = ↑Constants.ℏ ^ 2 / (m * g * n)
```

Hypotheses:

- `hm : 0 < m`
- `hg : 0 < g`
- `hn : 0 < n`

### `PhyslibColdAtoms.WallProfile.wallWave_zero`

```lean
theorem PhyslibColdAtoms.WallProfile.wallWave_zero {m g n : ℝ} :
  PhyslibColdAtoms.WallProfile.wallWave m g n 0 = 0
```

### `PhyslibColdAtoms.WallProfile.hasDerivAt_ratio`

```lean
theorem PhyslibColdAtoms.WallProfile.hasDerivAt_ratio (l z : ℝ) :
  HasDerivAt (fun z => Real.sinh (z / l) / Real.cosh (z / l)) (1 / l / Real.cosh (z / l) ^ 2) z
```

### `PhyslibColdAtoms.WallProfile.hasDerivAt_slope`

```lean
theorem PhyslibColdAtoms.WallProfile.hasDerivAt_slope (l z : ℝ) :
  HasDerivAt (fun z => 1 / l / Real.cosh (z / l) ^ 2)
    (-(2 / l ^ 2) * (Real.sinh (z / l) / Real.cosh (z / l)) / Real.cosh (z / l) ^ 2) z
```

### `PhyslibColdAtoms.WallProfile.wallWave_solves`

**The wave at a wall solves the Gross-Pitaevskii equation** with the chemical potential of the
uniform gas.

```lean
theorem PhyslibColdAtoms.WallProfile.wallWave_solves {m g n : ℝ} (hm : 0 < m) (hg : 0 < g) (hn : 0 < n)
  (z : ℝ) :
  -(↑Constants.ℏ ^ 2 / (2 * m)) * deriv (deriv (PhyslibColdAtoms.WallProfile.wallWave m g n)) z +
      g * PhyslibColdAtoms.WallProfile.wallWave m g n z ^ 3 =
    g * n * PhyslibColdAtoms.WallProfile.wallWave m g n z
```

Hypotheses:

- `hm : 0 < m`
- `hg : 0 < g`
- `hn : 0 < n`

### `PhyslibColdAtoms.WallProfile.integral_missing`

**The wall pushes away the atoms of a layer of one healing length.**

```lean
theorem PhyslibColdAtoms.WallProfile.integral_missing {m g n : ℝ} (hm : 0 < m) (hg : 0 < g) (hn : 0 < n) :
  ∫ (z : ℝ) in Set.Ioi 0, n - PhyslibColdAtoms.WallProfile.wallWave m g n z ^ 2 =
    n * PhyslibColdAtoms.WallProfile.healing m g n
```

Hypotheses:

- `hm : 0 < m`
- `hg : 0 < g`
- `hn : 0 < n`
