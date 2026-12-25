# How far a detuned Bragg pulse is from the ideal one

Module `PhyslibColdAtoms.Scattering.DetunedPulses`, source [`PhyslibColdAtoms/Scattering/DetunedPulses.lean`](../../../PhyslibColdAtoms/Scattering/DetunedPulses.lean).

## Overview

A square pulse with the detuning `Δ` and the Rabi frequency `Ω` turns the Bloch vector of an atom about a tilted axis. Here
`a = Δ/Ω` is the tilt and `s = Ωt` the area. The measurement after a `π/2` pulse is given by the vector `(b, c, d)`: the bias `b`,
and the turn `c + id` of the coherence, which are `0` and `1` for the ideal pulse. It obeys `b' = -c`, `c' = b - ad`, `d' = ac`.

## Key results

* `turn_pulse_eq`, `bias_pulse_eq` : bias and turn of a square pulse in `a` and `s`.
* `cos_le_rotB` : the tilt only slows down the way of the vector from the pole.
* `norm_rotZ_sub_le` : **the turn after a `π/2` pulse changes by at most the change of `Δ/Ω`**, and the constant `1` is the best.
* `rotB_nonneg`, `rotB_le` : the bias after a `π/2` pulse lies between `0` and `(Δ/Ω)²`.
* `one_sub_re_mul_le`, `abs_im_mul_le` : **two atoms with opposite detunings** lose only the fourth order of `Δ/Ω`.
* `mirror_miss_le` : a `π` pulse misses at most the share `(Δ/Ω)²` of the atoms.

## A. The vector of a tilted pulse

### `PhyslibColdAtoms.Scattering.tilt`

The generalised Rabi frequency in units of `Ω`.

```lean
def PhyslibColdAtoms.Scattering.tilt (a : ℝ) : ℝ
```

Definition:

```lean
noncomputable def tilt (a : ℝ) : ℝ := Real.sqrt (1 + a ^ 2)
```

### `PhyslibColdAtoms.Scattering.rotC`

The real part of the turn.

```lean
def PhyslibColdAtoms.Scattering.rotC (a s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rotC (a s : ℝ) : ℝ := Real.sin (tilt a * s) / tilt a
```

### `PhyslibColdAtoms.Scattering.rotD`

The imaginary part of the turn.

```lean
def PhyslibColdAtoms.Scattering.rotD (a s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rotD (a s : ℝ) : ℝ := a * (1 - Real.cos (tilt a * s)) / tilt a ^ 2
```

### `PhyslibColdAtoms.Scattering.rotB`

The bias.

```lean
def PhyslibColdAtoms.Scattering.rotB (a s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rotB (a s : ℝ) : ℝ := (a ^ 2 + Real.cos (tilt a * s)) / tilt a ^ 2
```

### `PhyslibColdAtoms.Scattering.tilt_sq`

```lean
theorem PhyslibColdAtoms.Scattering.tilt_sq (a : ℝ) : PhyslibColdAtoms.Scattering.tilt a ^ 2 = 1 + a ^ 2
```

### `PhyslibColdAtoms.Scattering.one_le_tilt`

```lean
theorem PhyslibColdAtoms.Scattering.one_le_tilt (a : ℝ) : 1 ≤ PhyslibColdAtoms.Scattering.tilt a
```

### `PhyslibColdAtoms.Scattering.tilt_pos`

```lean
theorem PhyslibColdAtoms.Scattering.tilt_pos (a : ℝ) : 0 < PhyslibColdAtoms.Scattering.tilt a
```

### `PhyslibColdAtoms.Scattering.tilt_le`

```lean
theorem PhyslibColdAtoms.Scattering.tilt_le (a : ℝ) : PhyslibColdAtoms.Scattering.tilt a ≤ 1 + a ^ 2 / 2
```

### `PhyslibColdAtoms.Scattering.rot_unit`

```lean
theorem PhyslibColdAtoms.Scattering.rot_unit (a s : ℝ) :
  PhyslibColdAtoms.Scattering.rotB a s ^ 2 + PhyslibColdAtoms.Scattering.rotC a s ^ 2 +
      PhyslibColdAtoms.Scattering.rotD a s ^ 2 =
    1
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_rot`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_rot (a s : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.rotB a) (-PhyslibColdAtoms.Scattering.rotC a s) s ∧
    HasDerivAt (PhyslibColdAtoms.Scattering.rotC a)
        (PhyslibColdAtoms.Scattering.rotB a s - a * PhyslibColdAtoms.Scattering.rotD a s) s ∧
      HasDerivAt (PhyslibColdAtoms.Scattering.rotD a) (a * PhyslibColdAtoms.Scattering.rotC a s) s
```

### `PhyslibColdAtoms.Scattering.abs_sin_mul_le`

`sin(wx) ≤ w sin x` for `w ≥ 1` up to a quarter turn.

```lean
theorem PhyslibColdAtoms.Scattering.abs_sin_mul_le {w x : ℝ} (hw : 1 ≤ w) (hx : 0 ≤ x)
  (hx' : x ≤ Real.pi / 2) : |Real.sin (w * x)| ≤ w * Real.sin x
```

Hypotheses:

- `hw : 1 ≤ w`
- `hx : 0 ≤ x`
- `hx' : x ≤ Real.pi / 2`

### `PhyslibColdAtoms.Scattering.cos_le_rotB`

The tilt only slows down the way of the vector from the pole.

```lean
theorem PhyslibColdAtoms.Scattering.cos_le_rotB (a : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ Real.pi / 2) :
  Real.cos s ≤ PhyslibColdAtoms.Scattering.rotB a s
```

Hypotheses:

- `hs : 0 ≤ s`
- `hs' : s ≤ Real.pi / 2`

### `PhyslibColdAtoms.Scattering.rot_sub_le`

**The vector after the area `s ≤ π/2` changes by at most `|a - b|(1 - cos s)`.**

```lean
theorem PhyslibColdAtoms.Scattering.rot_sub_le (a b : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ Real.pi / 2) :
  √((PhyslibColdAtoms.Scattering.rotB a s - PhyslibColdAtoms.Scattering.rotB b s) ^ 2 +
          (PhyslibColdAtoms.Scattering.rotC a s - PhyslibColdAtoms.Scattering.rotC b s) ^ 2 +
        (PhyslibColdAtoms.Scattering.rotD a s - PhyslibColdAtoms.Scattering.rotD b s) ^ 2) ≤
    |a - b| * (1 - Real.cos s)
```

Hypotheses:

- `hs : 0 ≤ s`
- `hs' : s ≤ Real.pi / 2`

## B. A quarter turn

### `PhyslibColdAtoms.Scattering.rotZ`

The turn of the coherence after a `π/2` pulse with `a = Δ/Ω`.

```lean
def PhyslibColdAtoms.Scattering.rotZ (a : ℝ) : ℂ
```

Definition:

```lean
noncomputable def rotZ (a : ℝ) : ℂ := ⟨rotC a (Real.pi / 2), rotD a (Real.pi / 2)⟩
```

### `PhyslibColdAtoms.Scattering.norm_rotZ_sub_le`

**The turn changes by at most the change of `Δ/Ω`.**

```lean
theorem PhyslibColdAtoms.Scattering.norm_rotZ_sub_le (a b : ℝ) :
  ‖PhyslibColdAtoms.Scattering.rotZ a - PhyslibColdAtoms.Scattering.rotZ b‖ ≤ |a - b|
```

### `PhyslibColdAtoms.Scattering.rotZ_neg`

```lean
theorem PhyslibColdAtoms.Scattering.rotZ_neg (a : ℝ) :
  PhyslibColdAtoms.Scattering.rotZ (-a) = (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.rotZ a)
```

### `PhyslibColdAtoms.Scattering.normSq_rotZ`

```lean
theorem PhyslibColdAtoms.Scattering.normSq_rotZ (a : ℝ) :
  Complex.normSq (PhyslibColdAtoms.Scattering.rotZ a) =
    1 - PhyslibColdAtoms.Scattering.rotB a (Real.pi / 2) ^ 2
```

### `PhyslibColdAtoms.Scattering.norm_rotZ_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_rotZ_le (a : ℝ) : ‖PhyslibColdAtoms.Scattering.rotZ a‖ ≤ 1
```

### `PhyslibColdAtoms.Scattering.rotB_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.rotB_nonneg (a : ℝ) :
  0 ≤ PhyslibColdAtoms.Scattering.rotB a (Real.pi / 2)
```

### `PhyslibColdAtoms.Scattering.rotB_le_one`

```lean
theorem PhyslibColdAtoms.Scattering.rotB_le_one (a s : ℝ) : PhyslibColdAtoms.Scattering.rotB a s ≤ 1
```

### `PhyslibColdAtoms.Scattering.rotB_le`

The bias is of second order.

```lean
theorem PhyslibColdAtoms.Scattering.rotB_le (a : ℝ) :
  PhyslibColdAtoms.Scattering.rotB a (Real.pi / 2) ≤ a ^ 2
```

### `PhyslibColdAtoms.Scattering.one_sub_re_mul_le`

Two atoms: the loss of the common coherence is of fourth order, up to the square of the sum of the detunings.

```lean
theorem PhyslibColdAtoms.Scattering.one_sub_re_mul_le (a b : ℝ) :
  0 ≤ 1 - (PhyslibColdAtoms.Scattering.rotZ a * PhyslibColdAtoms.Scattering.rotZ b).re ∧
    1 - (PhyslibColdAtoms.Scattering.rotZ a * PhyslibColdAtoms.Scattering.rotZ b).re ≤
      (PhyslibColdAtoms.Scattering.rotB a (Real.pi / 2) ^ 2 +
            PhyslibColdAtoms.Scattering.rotB b (Real.pi / 2) ^ 2) /
          2 +
        (a + b) ^ 2 / 2
```

### `PhyslibColdAtoms.Scattering.abs_im_mul_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_im_mul_le (a b : ℝ) :
  |(PhyslibColdAtoms.Scattering.rotZ a * PhyslibColdAtoms.Scattering.rotZ b).im| ≤ |a + b|
```

## C. Square pulses

### `PhyslibColdAtoms.Scattering.rabiFreq_eq`

```lean
theorem PhyslibColdAtoms.Scattering.rabiFreq_eq {Ω : ℝ} (hΩ : 0 < Ω) (Δ : ℝ) :
  PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ = Ω * PhyslibColdAtoms.Scattering.tilt (Δ / Ω)
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Scattering.bias_pulse_eq`

The bias of a square pulse.

```lean
theorem PhyslibColdAtoms.Scattering.bias_pulse_eq {Ω : ℝ} (hΩ : 0 < Ω) (Δ φ t : ℝ) :
  PhyslibColdAtoms.Scattering.pulseBias (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t) =
    PhyslibColdAtoms.Scattering.rotB (Δ / Ω) (Ω * t)
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Scattering.turn_pulse_eq`

The turn of a square pulse.

```lean
theorem PhyslibColdAtoms.Scattering.turn_pulse_eq {Ω : ℝ} (hΩ : 0 < Ω) (Δ φ t : ℝ) :
  PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t) =
    PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φ) *
      { re := PhyslibColdAtoms.Scattering.rotC (Δ / Ω) (Ω * t),
        im := PhyslibColdAtoms.Scattering.rotD (Δ / Ω) (Ω * t) }
```

Hypotheses:

- `hΩ : 0 < Ω`

## D. A half turn

### `PhyslibColdAtoms.Scattering.mirror_miss_le`

The share of the atoms that a `π` pulse misses, `1 - sin²(πw/2)/w²` with `w = √(1 + a²)`, is at most `a²`.

```lean
theorem PhyslibColdAtoms.Scattering.mirror_miss_le (a : ℝ) :
  1 - PhyslibColdAtoms.Scattering.rotC a (Real.pi / 2) ^ 2 ≤ a ^ 2
```
