# A smooth switch with bounded slope and curvature

Module `PhyslibColdAtoms.Scattering.SmoothSwitch`, source [`PhyslibColdAtoms/Scattering/SmoothSwitch.lean`](../../../PhyslibColdAtoms/Scattering/SmoothSwitch.lean).

## Overview

Average a smooth increasing step over a moving interval of length one, then do it again.
The switch goes from zero to one over an interval of length three. Each derivative of an
average takes a difference of endpoint values. Thus the first two derivatives can be
bounded using just the values of the original step.

## Key results

* `contDiff_smoothSwitch` gives smoothness, including at the ends of the transition.
* `smoothSwitch_zero` and `smoothSwitch_one` give its values outside `(0, 3)`.
* `abs_smoothSwitch'_le` and `abs_smoothSwitch''_le_one` bound the slope and curvature by one.

### `PhyslibColdAtoms.Scattering.smoothStepMean`

The first average is zero up to `0` and one from `2` on.

```lean
def PhyslibColdAtoms.Scattering.smoothStepMean (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def smoothStepMean (x : ℝ) : ℝ := ∫ y in x - 1..x, smoothTransition y
```

### `PhyslibColdAtoms.Scattering.smoothSwitch`

A smooth switch from zero to one obtained by averaging twice.

```lean
def PhyslibColdAtoms.Scattering.smoothSwitch (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def smoothSwitch (x : ℝ) : ℝ := ∫ y in x - 1..x, smoothStepMean y
```

### `PhyslibColdAtoms.Scattering.smoothSwitch'`

The first derivative of the switch.

```lean
def PhyslibColdAtoms.Scattering.smoothSwitch' (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def smoothSwitch' (x : ℝ) : ℝ := smoothStepMean x - smoothStepMean (x - 1)
```

### `PhyslibColdAtoms.Scattering.smoothSwitch''`

The second derivative is a second difference of the original step.

```lean
def PhyslibColdAtoms.Scattering.smoothSwitch'' (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def smoothSwitch'' (x : ℝ) : ℝ :=
  (smoothTransition x - smoothTransition (x - 1)) -
    (smoothTransition (x - 1) - smoothTransition (x - 1 - 1))
```

### `PhyslibColdAtoms.Scattering.contDiff_smoothSwitch`

The two averages preserve smoothness.

```lean
theorem PhyslibColdAtoms.Scattering.contDiff_smoothSwitch :
  ContDiff ℝ (↑⊤) PhyslibColdAtoms.Scattering.smoothSwitch
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_smoothSwitch`

The slope is the difference of two consecutive averages.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_smoothSwitch (x : ℝ) :
  HasDerivAt PhyslibColdAtoms.Scattering.smoothSwitch (PhyslibColdAtoms.Scattering.smoothSwitch' x)
    x
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_smoothSwitch'`

Differentiating the slope gives a second difference.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_smoothSwitch' (x : ℝ) :
  HasDerivAt PhyslibColdAtoms.Scattering.smoothSwitch'
    (PhyslibColdAtoms.Scattering.smoothSwitch'' x) x
```

### `PhyslibColdAtoms.Scattering.smoothSwitch_zero`

Both averages vanish to the left of the transition.

```lean
theorem PhyslibColdAtoms.Scattering.smoothSwitch_zero {x : ℝ} (hx : x ≤ 0) :
  PhyslibColdAtoms.Scattering.smoothSwitch x = 0
```

Hypotheses:

- `hx : x ≤ 0`

### `PhyslibColdAtoms.Scattering.smoothSwitch_one`

Both averages are one from the right endpoint onwards.

```lean
theorem PhyslibColdAtoms.Scattering.smoothSwitch_one {x : ℝ} (hx : 3 ≤ x) :
  PhyslibColdAtoms.Scattering.smoothSwitch x = 1
```

Hypotheses:

- `hx : 3 ≤ x`

### `PhyslibColdAtoms.Scattering.smoothSwitch_nonneg`

Averaging preserves the lower bound of zero.

```lean
theorem PhyslibColdAtoms.Scattering.smoothSwitch_nonneg (x : ℝ) :
  0 ≤ PhyslibColdAtoms.Scattering.smoothSwitch x
```

### `PhyslibColdAtoms.Scattering.smoothSwitch_le_one`

Averaging preserves the upper bound of one.

```lean
theorem PhyslibColdAtoms.Scattering.smoothSwitch_le_one (x : ℝ) :
  PhyslibColdAtoms.Scattering.smoothSwitch x ≤ 1
```

### `PhyslibColdAtoms.Scattering.abs_smoothSwitch'_le`

The difference of the averages lies between minus one and one.

```lean
theorem PhyslibColdAtoms.Scattering.abs_smoothSwitch'_le (x : ℝ) :
  |PhyslibColdAtoms.Scattering.smoothSwitch' x| ≤ 1
```

### `PhyslibColdAtoms.Scattering.abs_smoothSwitch''_le_one`

Monotonicity of the original step bounds the curvature by one.

```lean
theorem PhyslibColdAtoms.Scattering.abs_smoothSwitch''_le_one (x : ℝ) :
  |PhyslibColdAtoms.Scattering.smoothSwitch'' x| ≤ 1
```

### `PhyslibColdAtoms.Scattering.smoothSwitch'_zero`

The slope vanishes up to the left endpoint.

```lean
theorem PhyslibColdAtoms.Scattering.smoothSwitch'_zero {x : ℝ} (hx : x ≤ 0) :
  PhyslibColdAtoms.Scattering.smoothSwitch' x = 0
```

Hypotheses:

- `hx : x ≤ 0`

### `PhyslibColdAtoms.Scattering.smoothSwitch'_zero_of_three_le`

The slope vanishes from the right endpoint onwards.

```lean
theorem PhyslibColdAtoms.Scattering.smoothSwitch'_zero_of_three_le {x : ℝ} (hx : 3 ≤ x) :
  PhyslibColdAtoms.Scattering.smoothSwitch' x = 0
```

Hypotheses:

- `hx : 3 ≤ x`

### `PhyslibColdAtoms.Scattering.smoothSwitch''_zero`

The curvature vanishes up to the left endpoint.

```lean
theorem PhyslibColdAtoms.Scattering.smoothSwitch''_zero {x : ℝ} (hx : x ≤ 0) :
  PhyslibColdAtoms.Scattering.smoothSwitch'' x = 0
```

Hypotheses:

- `hx : x ≤ 0`

### `PhyslibColdAtoms.Scattering.smoothSwitch''_zero_of_three_le`

The curvature vanishes from the right endpoint onwards.

```lean
theorem PhyslibColdAtoms.Scattering.smoothSwitch''_zero_of_three_le {x : ℝ} (hx : 3 ≤ x) :
  PhyslibColdAtoms.Scattering.smoothSwitch'' x = 0
```

Hypotheses:

- `hx : 3 ≤ x`
