# A speed range for linear friction

Module `PhyslibColdAtoms.Trap.DopplerRange`, source [`PhyslibColdAtoms/Trap/DopplerRange.lean`](../../../PhyslibColdAtoms/Trap/DopplerRange.lean).

## Overview

How much of a six-beam force does the term linear in velocity get
right? The line shifts by `u = kv/Γ`. The difference of the two rates
is odd in `u` and the common saturation falls quadratically. Factoring
the exact difference leaves only the product of the line denominators
to compare with its value at zero.

## Key results

* `saturation_loss` bounds the light lost from the common saturation.
* `linear_error` bounds the absolute force error by
  `30 u² / (1 + 6s + 4(Δ/Γ)²)` times the magnitude of the nonlinear force.
* `one_percent` gives a sufficient speed interval for one per cent error.

## Hypotheses

Use six equal plane waves, the shared saturation of `Doppler` and motion
along one beam at the centre, with positive linewidth and nonnegative
saturation. The comparison is between two forces in that same rate
model. It does not bound the error of the rate model itself.

### `PhyslibColdAtoms.Doppler.part_loss`

A relative shift x reduces a beam’s contribution to shared saturation
by at most 4x²/3, uniformly in the per-beam saturation.

```lean
theorem PhyslibColdAtoms.Doppler.part_loss {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
  0 ≤ s - PhyslibColdAtoms.Doppler.part s s x ∧
    s - PhyslibColdAtoms.Doppler.part s s x ≤ 4 / 3 * x ^ 2
```

Hypotheses:

- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.saturation_loss`

At every speed, only a quadratic amount of saturation can be lost.

```lean
theorem PhyslibColdAtoms.Doppler.saturation_loss {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
  0 ≤ 6 * s - PhyslibColdAtoms.Doppler.shared s u 0 ∧
    6 * s - PhyslibColdAtoms.Doppler.shared s u 0 ≤ 32 / 3 * u ^ 2
```

Hypotheses:

- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.pair_eq`

The product of the two denominators has no linear term in the shift.

```lean
theorem PhyslibColdAtoms.Doppler.pair_eq (d u B : ℝ) :
  PhyslibColdAtoms.Doppler.pair d u B = (1 + B + 4 * d ^ 2 + 4 * u ^ 2) ^ 2 - 64 * d ^ 2 * u ^ 2
```

### `PhyslibColdAtoms.Doppler.linear_error`

Finite-velocity error of the friction approximation, relative to the
full model force. Multiplication keeps the statement valid at zero force.

```lean
theorem PhyslibColdAtoms.Doppler.linear_error {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ v : ℝ)
  (hv : (k * v / Γ) ^ 2 ≤ 1 + 6 * s + 4 * (Δ / Γ) ^ 2) :
  (1 + 6 * s + 4 * (Δ / Γ) ^ 2) *
      |PhyslibColdAtoms.Doppler.force ħ k Γ Δ s v +
          PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s * v| ≤
    30 * (k * v / Γ) ^ 2 * |PhyslibColdAtoms.Doppler.force ħ k Γ Δ s v|
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
- `hv : (k * v / Γ) ^ 2 ≤ 1 + 6 * s + 4 * (Δ / Γ) ^ 2`

### `PhyslibColdAtoms.Doppler.one_percent`

A detuning- and intensity-dependent window where linear friction
agrees with the full force to within one per cent of that force.

```lean
theorem PhyslibColdAtoms.Doppler.one_percent {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ v : ℝ)
  (hv : 3000 * (k * v / Γ) ^ 2 ≤ 1 + 6 * s + 4 * (Δ / Γ) ^ 2) :
  100 *
      |PhyslibColdAtoms.Doppler.force ħ k Γ Δ s v +
          PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s * v| ≤
    |PhyslibColdAtoms.Doppler.force ħ k Γ Δ s v|
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
- `hv : 3000 * (k * v / Γ) ^ 2 ≤ 1 + 6 * s + 4 * (Δ / Γ) ^ 2`
