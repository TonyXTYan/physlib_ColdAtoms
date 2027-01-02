# Radiation pressure, friction and the spring in six beams

Module `PhyslibColdAtoms.Trap.Doppler`, source [`PhyslibColdAtoms/Trap/Doppler.lean`](../../../PhyslibColdAtoms/Trap/Doppler.lean).

## Overview

One absorbed photon gives an atom momentum `ħk` along the beam. Assume
that spontaneous emission has zero mean recoil. The force is then `ħk`
times the scattering rate. Frequencies are angular, `Γ` is the decay
rate, `Δ` is laser frequency minus atomic frequency and `s` is the
saturation parameter **of one beam**.

For six equal beams take an atom on the axis of the coils, moving along
that axis. In units of the linewidth, write `u` for the sum of Doppler
and Zeeman shifts and `w` for the Zeeman shift alone. Relative to the
forward beam the other axial beam is displaced by `2u`. The four
transverse beams together have powers `s, 2s, s` at offsets
`u-w, u, u+w`. The reverse beam sees the same set of squared offsets.
Each part counts towards saturation with a Lorentzian weight.

## Key results

* `rate_rabi` changes from Rabi frequency to saturation.
* `six_rates` relates the total rate at rest to a single drive.
* `axialRate_rabi` and `axial_eq` express the push as a difference of
  weighted stationary responses at shifted detunings.
* `force_eq` factors the force at the centre for every axial velocity.
* `force_cools` gives its sign for red detuning, even at large velocities.
* `axial_deriv` gives the spring and friction coefficients together.
  Only the common saturation at the origin enters this derivative.

## Hypotheses

The single-beam rate is the stationary two-level line shape. The six-beam
rule is a model for mutual saturation, with equal plane waves, axial
motion, linear Zeeman shift and no coherent interference between beams.
It interpolates between overlapping and separated lines. Its use away
from the centre or at finite velocity is an assumption. Friction by
itself says nothing about the recoil temperature or capture in a finite
beam.

### `PhyslibColdAtoms.Doppler.rate`

Scattered photons per unit time under a single stationary drive.

```lean
def PhyslibColdAtoms.Doppler.rate (Γ Δ s : ℝ) : ℝ
```

Definition:

```lean
def rate (Γ Δ s : ℝ) : ℝ := Γ / 2 * s / (1 + s + 4 * (Δ / Γ) ^ 2)
```

### `PhyslibColdAtoms.Doppler.pressure`

A photon absorbed from one beam contributes its incident momentum.

```lean
def PhyslibColdAtoms.Doppler.pressure (ħ k Γ Δ s : ℝ) : ℝ
```

Definition:

```lean
def pressure (ħ k Γ Δ s : ℝ) : ℝ := ħ * k * rate Γ Δ s
```

### `PhyslibColdAtoms.Doppler.rate_rabi`

The saturation parameter of a two-level drive is `2(Ω/Γ)²`.

```lean
theorem PhyslibColdAtoms.Doppler.rate_rabi (Γ Δ Ω : ℝ) (hΓ : 0 < Γ) :
  PhyslibColdAtoms.Doppler.rate Γ Δ (2 * (Ω / Γ) ^ 2) = Γ * Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2)
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibColdAtoms.Doppler.pressure_bounds`

Radiation pressure in a single beam stays below the saturation bound.

```lean
theorem PhyslibColdAtoms.Doppler.pressure_bounds {ħ k Γ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
  (hs : 0 ≤ s) (Δ : ℝ) :
  0 ≤ PhyslibColdAtoms.Doppler.pressure ħ k Γ Δ s ∧
    PhyslibColdAtoms.Doppler.pressure ħ k Γ Δ s < ħ * k * (Γ / 2)
```

Hypotheses:

- `hħ : 0 < ħ`
- `hk : 0 < k`
- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.rabi_of_saturation`

A real drive realising any specified nonnegative saturation.

```lean
theorem PhyslibColdAtoms.Doppler.rabi_of_saturation {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) :
  s = 2 * (Γ * √(s / 2) / Γ) ^ 2
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.restRate`

Rate per beam with six equal beams at rest at the centre.

```lean
def PhyslibColdAtoms.Doppler.restRate (Γ Δ s : ℝ) : ℝ
```

Definition:

```lean
def restRate (Γ Δ s : ℝ) : ℝ := rate Γ Δ (6 * s) / 6
```

### `PhyslibColdAtoms.Doppler.six_rates`

All six beams share the saturation at the centre. The effective drive
has the sum of their squared Rabi frequencies.

```lean
theorem PhyslibColdAtoms.Doppler.six_rates (Γ Δ Ω s : ℝ) (hΓ : 0 < Γ) (hΩ : 6 * s = 2 * (Ω / Γ) ^ 2) :
  6 * PhyslibColdAtoms.Doppler.restRate Γ Δ s = Γ * Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : 6 * s = 2 * (Ω / Γ) ^ 2`

### `PhyslibColdAtoms.Doppler.part`

Contribution of light of saturation `a`, shifted by `x` linewidths.
The squared width is broadened by half the total saturation.

```lean
def PhyslibColdAtoms.Doppler.part (s a x : ℝ) : ℝ
```

Definition:

```lean
def part (s a x : ℝ) : ℝ := a / (1 + 4 * x ^ 2 / (1 + 3 * s))
```

### `PhyslibColdAtoms.Doppler.shared`

The shared saturation for the two axial beams.

```lean
def PhyslibColdAtoms.Doppler.shared (s u w : ℝ) : ℝ
```

Definition:

```lean
def shared (s u w : ℝ) : ℝ :=
  s + part s s (2 * u) + part s s (u - w) + part s (2 * s) u + part s s (u + w)
```

### `PhyslibColdAtoms.Doppler.shared_nonneg`

Adding the contributions from all six beams preserves nonnegative saturation.

```lean
theorem PhyslibColdAtoms.Doppler.shared_nonneg {s : ℝ} (hs : 0 ≤ s) (u w : ℝ) :
  0 ≤ PhyslibColdAtoms.Doppler.shared s u w
```

Hypotheses:

- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.shared_zero`

When all shifts vanish the six saturations add in full.

```lean
theorem PhyslibColdAtoms.Doppler.shared_zero (s : ℝ) : PhyslibColdAtoms.Doppler.shared s 0 0 = 6 * s
```

### `PhyslibColdAtoms.Doppler.line`

Dimensionless denominator of an axial beam, for effective saturation
`B`, detuning `d` and shift `u` in linewidths.

```lean
def PhyslibColdAtoms.Doppler.line (d u B : ℝ) : ℝ
```

Definition:

```lean
def line (d u B : ℝ) : ℝ := 1 + B + 4 * (d - u) ^ 2
```

### `PhyslibColdAtoms.Doppler.line_pos`

The single-beam line denominator is positive at every detuning.

```lean
theorem PhyslibColdAtoms.Doppler.line_pos {B : ℝ} (hB : 0 ≤ B) (d u : ℝ) :
  0 < PhyslibColdAtoms.Doppler.line d u B
```

Hypotheses:

- `hB : 0 ≤ B`

### `PhyslibColdAtoms.Doppler.pair`

Product of the two axial line denominators.

```lean
def PhyslibColdAtoms.Doppler.pair (d u B : ℝ) : ℝ
```

Definition:

```lean
def pair (d u B : ℝ) : ℝ := line d u B * line d (-u) B
```

### `PhyslibColdAtoms.Doppler.pair_pos`

Both opposite-shift denominators are strictly positive.

```lean
theorem PhyslibColdAtoms.Doppler.pair_pos {B : ℝ} (hB : 0 ≤ B) (d u : ℝ) :
  0 < PhyslibColdAtoms.Doppler.pair d u B
```

Hypotheses:

- `hB : 0 ≤ B`

### `PhyslibColdAtoms.Doppler.excess`

Excess rate from the positive side of the axis, in units of `Γ`.
The two beams have the same saturation denominator apart from detuning.

```lean
def PhyslibColdAtoms.Doppler.excess (d s u B : ℝ) : ℝ
```

Definition:

```lean
def excess (d s u B : ℝ) : ℝ :=
  s / 2 / line d u B - s / 2 / line d (-u) B
```

### `PhyslibColdAtoms.Doppler.excess_eq`

Factoring the rate difference exposes the sign of the axial force.

```lean
theorem PhyslibColdAtoms.Doppler.excess_eq {B : ℝ} (hB : 0 ≤ B) (d s u : ℝ) :
  PhyslibColdAtoms.Doppler.excess d s u B = 8 * d * s * u / PhyslibColdAtoms.Doppler.pair d u B
```

Hypotheses:

- `hB : 0 ≤ B`

### `PhyslibColdAtoms.Doppler.axial`

Axial force for total shift `u` and magnetic shift `w`, both in linewidths.

```lean
def PhyslibColdAtoms.Doppler.axial (ħ k Γ Δ s u w : ℝ) : ℝ
```

Definition:

```lean
def axial (ħ k Γ Δ s u w : ℝ) : ℝ :=
  ħ * k * Γ * excess (Δ / Γ) s u (shared s u w)
```

### `PhyslibColdAtoms.Doppler.axialRate`

Rate due to the axial beam in the forward direction. With the same
signed shifts reversed this is the backward beam's rate.

```lean
def PhyslibColdAtoms.Doppler.axialRate (Γ Δ s u w : ℝ) : ℝ
```

Definition:

```lean
def axialRate (Γ Δ s u w : ℝ) : ℝ :=
  Γ / 2 * s / line (Δ / Γ) u (shared s u w)
```

### `PhyslibColdAtoms.Doppler.shared_neg`

Simultaneously reversing both shifts leaves their saturation overlap unchanged.

```lean
theorem PhyslibColdAtoms.Doppler.shared_neg (s u w : ℝ) :
  PhyslibColdAtoms.Doppler.shared s (-u) (-w) = PhyslibColdAtoms.Doppler.shared s u w
```

### `PhyslibColdAtoms.Doppler.axialRate_zero`

All six beams have the same rate at rest in the centre.

```lean
theorem PhyslibColdAtoms.Doppler.axialRate_zero (Γ Δ s : ℝ) :
  PhyslibColdAtoms.Doppler.axialRate Γ Δ s 0 0 = PhyslibColdAtoms.Doppler.restRate Γ Δ s
```

### `PhyslibColdAtoms.Doppler.axialRate_rabi`

Each axial rate is a weighted stationary line shape. The effective
drive is determined by the assumed mutual saturation rule.

```lean
theorem PhyslibColdAtoms.Doppler.axialRate_rabi (Γ Δ s u w Ω : ℝ) (hΓ : 0 < Γ) (hs : 0 < s)
  (hΩ : PhyslibColdAtoms.Doppler.shared s u w = 2 * (Ω / Γ) ^ 2) :
  PhyslibColdAtoms.Doppler.axialRate Γ Δ s u w =
    s / PhyslibColdAtoms.Doppler.shared s u w *
      (Γ * Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2 + 4 * (Δ - Γ * u) ^ 2))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 < s`
- `hΩ : PhyslibColdAtoms.Doppler.shared s u w = 2 * (Ω / Γ) ^ 2`

### `PhyslibColdAtoms.Doppler.axial_eq`

The axial force is incident momentum times the net rate.

```lean
theorem PhyslibColdAtoms.Doppler.axial_eq (ħ k Γ Δ s u w : ℝ) :
  PhyslibColdAtoms.Doppler.axial ħ k Γ Δ s u w =
    ħ * k *
      (PhyslibColdAtoms.Doppler.axialRate Γ Δ s u w -
        PhyslibColdAtoms.Doppler.axialRate Γ Δ s (-u) (-w))
```

### `PhyslibColdAtoms.Doppler.force`

Force at the centre on an atom with signed axial velocity `v`.

```lean
def PhyslibColdAtoms.Doppler.force (ħ k Γ Δ s v : ℝ) : ℝ
```

Definition:

```lean
def force (ħ k Γ Δ s v : ℝ) : ℝ := axial ħ k Γ Δ s (k * v / Γ) 0
```

### `PhyslibColdAtoms.Doppler.force_zero`

The opposing beams balance at zero speed at the trap centre.

```lean
theorem PhyslibColdAtoms.Doppler.force_zero (ħ k Γ Δ s : ℝ) : PhyslibColdAtoms.Doppler.force ħ k Γ Δ s 0 = 0
```

### `PhyslibColdAtoms.Doppler.force_eq`

The full nonlinear force has an explicit factor of velocity.

```lean
theorem PhyslibColdAtoms.Doppler.force_eq {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ v : ℝ) :
  PhyslibColdAtoms.Doppler.force ħ k Γ Δ s v =
    8 * ħ * k ^ 2 * s * (Δ / Γ) * v /
      PhyslibColdAtoms.Doppler.pair (Δ / Γ) (k * v / Γ)
        (PhyslibColdAtoms.Doppler.shared s (k * v / Γ) 0)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.force_cools`

Red detuning removes kinetic energy at every nonzero speed in this model.

```lean
theorem PhyslibColdAtoms.Doppler.force_cools {ħ k Γ Δ s v : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
  (hs : 0 < s) (hv : v ≠ 0) : PhyslibColdAtoms.Doppler.force ħ k Γ Δ s v * v < 0 ↔ Δ < 0
```

Hypotheses:

- `hħ : 0 < ħ`
- `hk : 0 < k`
- `hΓ : 0 < Γ`
- `hs : 0 < s`
- `hv : v ≠ 0`

### `PhyslibColdAtoms.Doppler.damping`

Friction coefficient, with the sign convention `F ≃ -α v`.

```lean
def PhyslibColdAtoms.Doppler.damping (ħ k Γ Δ s : ℝ) : ℝ
```

Definition:

```lean
def damping (ħ k Γ Δ s : ℝ) : ℝ :=
  -8 * ħ * k ^ 2 * s * (Δ / Γ) / (1 + 6 * s + 4 * (Δ / Γ) ^ 2) ^ 2
```

### `PhyslibColdAtoms.Doppler.damping_pos`

A red detuning and positive intensity give positive linear damping.

```lean
theorem PhyslibColdAtoms.Doppler.damping_pos {ħ k Γ Δ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
  (hs : 0 < s) (hΔ : Δ < 0) : 0 < PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s
```

Hypotheses:

- `hħ : 0 < ħ`
- `hk : 0 < k`
- `hΓ : 0 < Γ`
- `hs : 0 < s`
- `hΔ : Δ < 0`

### `PhyslibColdAtoms.Doppler.stiffness`

Axial stiffness for magnetic moment `μ` and field gradient `b`.

```lean
def PhyslibColdAtoms.Doppler.stiffness (ħ k Γ Δ s μ b : ℝ) : ℝ
```

Definition:

```lean
def stiffness (ħ k Γ Δ s μ b : ℝ) : ℝ := damping ħ k Γ Δ s * μ * b / (ħ * k)
```

### `PhyslibColdAtoms.Doppler.excess_deriv`

For any continuous common saturation the small-shift response depends
only on its central value.

```lean
theorem PhyslibColdAtoms.Doppler.excess_deriv {B : ℝ → ℝ} (hB : ∀ (t : ℝ), 0 ≤ B t) (hc : ContinuousAt B 0)
  (d s a : ℝ) :
  HasDerivAt (fun t => PhyslibColdAtoms.Doppler.excess d s (a * t) (B t))
    (8 * d * s * a / (1 + B 0 + 4 * d ^ 2) ^ 2) 0
```

Hypotheses:

- `hB : ∀ (t : ℝ), 0 ≤ B t`
- `hc : ContinuousAt B 0`

### `PhyslibColdAtoms.Doppler.axial_deriv`

Along a line of positions `t z` and velocities `t v`, friction and
the restoring force add to first order at the centre.

```lean
theorem PhyslibColdAtoms.Doppler.axial_deriv {ħ k Γ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
  (hs : 0 ≤ s) (Δ μ b z v : ℝ) :
  have w := μ * b * z / (ħ * Γ);
  have u := k * v / Γ + w;
  HasDerivAt (fun t => PhyslibColdAtoms.Doppler.axial ħ k Γ Δ s (u * t) (w * t))
    (-PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s * v -
      PhyslibColdAtoms.Doppler.stiffness ħ k Γ Δ s μ b * z)
    0
```

Hypotheses:

- `hħ : 0 < ħ`
- `hk : 0 < k`
- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.force_deriv`

At the centre the velocity derivative is minus the friction coefficient.

```lean
theorem PhyslibColdAtoms.Doppler.force_deriv {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Doppler.force ħ k Γ Δ s)
    (-PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s) 0
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
