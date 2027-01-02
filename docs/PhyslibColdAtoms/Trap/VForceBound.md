# A uniform error bound for the two-beam force

Module `PhyslibColdAtoms.Trap.VForceBound`, source [`PhyslibColdAtoms/Trap/VForceBound.lean`](../../../PhyslibColdAtoms/Trap/VForceBound.lean).

## Overview

Compare the common-saturation force with the stationary three-level
Bloch force of `VAtom`. At every detuning and every axial speed the
absolute error is at most the per-beam saturation `s` times the
magnitude of the Bloch force. For example, with `s = 0.01` this is
one per cent of the force at the velocity in question.

The two force laws have a common factor that vanishes at zero detuning
or speed. After cancelling it away from these zeros, positive polynomial
bounds control the ratio everywhere. The factor one in front of
`s` is sharp. At low intensity, small velocity and detuning approaching
resonance, the fractional error can approach `s` to first order.

## Key results

* `multiplier_bounds` encloses the ratio, including its continuous
  extension through zero force.
* `force_error` gives the uniform bound. It is informative at low intensity.
* `sharp_constant` proves that any smaller universal coefficient fails,
  even when restricted to red detunings and positive speeds.

## Hypotheses

Take two counterpropagating beams driving distinct excited states as in
`VAtom`. Here `r = s/2`, `d = Δ/Γ` and `u = kv/Γ`. The bounds compare
the specified two-beam interpolation to the stationary model. They
do not concern a six-beam trap or a time-varying velocity.

### `PhyslibColdAtoms.Doppler.VAtom.multiplier_bounds`

The rate multiplier is positive and within `2r = s` of one.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.multiplier_bounds {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
  1 - 2 * r ≤ PhyslibColdAtoms.Doppler.VAtom.multiplier r d u ∧
    PhyslibColdAtoms.Doppler.VAtom.multiplier r d u ≤ 1 + 2 * r
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Doppler.VAtom.force_error`

Uniform bound in units of `ħkΓ` for each detuning and velocity,
including zeros of the exact force.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.force_error {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
  |PhyslibColdAtoms.Doppler.VAtom.interpolated r d u -
        PhyslibColdAtoms.Doppler.VAtom.imbalance r d u| ≤
    2 * r * |PhyslibColdAtoms.Doppler.VAtom.imbalance r d u|
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Doppler.VAtom.sharp_constant`

No smaller constant works uniformly, even on red detunings and strictly
positive velocities. First send velocity to zero, then take `d = -r` as
the intensity tends to zero.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.sharp_constant {C : ℝ}
  (h :
    ∀ (r d u : ℝ),
      0 < r →
        d < 0 →
          0 < u →
            |PhyslibColdAtoms.Doppler.VAtom.interpolated r d u -
                  PhyslibColdAtoms.Doppler.VAtom.imbalance r d u| ≤
              C * (2 * r) * |PhyslibColdAtoms.Doppler.VAtom.imbalance r d u|) :
  1 ≤ C
```

Hypotheses:

- `h : ∀ (r d u : ℝ), 0 < r → d < 0 → 0 < u → |PhyslibColdAtoms.Doppler.VAtom.interpolated r d u - PhyslibColdAtoms.Doppler.VAtom.imbalance r d u| ≤ C * (2 * r) * |PhyslibColdAtoms.Doppler.VAtom.imbalance r d u|`
