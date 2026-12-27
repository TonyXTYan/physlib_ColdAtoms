# Recoil and the Doppler limit

Module `PhyslibColdAtoms.Trap.DopplerLimit`, source [`PhyslibColdAtoms/Trap/DopplerLimit.lean`](../../../PhyslibColdAtoms/Trap/DopplerLimit.lean).

## Overview

Measure the component of momentum along one pair of beams. Absorbing a
photon adds `ħk` times the incident direction cosine. Assume the emitted
photon has the same momentum magnitude and an isotropic direction, so
its direction cosine is uniform on `[-1,1]`. Squaring the new momentum
and integrating separates the work of the force from recoil heating.

In the slow-atom approximation take linear friction and freeze the
diffusion at zero velocity. The friction removes `2α⟨p²⟩/m` per unit
time. Equating the two rates gives the energy `k_B T = ⟨p²⟩/m` of
the balance. The detuning penalty is exactly a square divided by
twice the red detuning magnitude.

## Key results

* `moment_change` accounts for both axial beams and transverse light.
* `diffusion_eq` gives the contribution of all six beams at rest.
* `balance` and `balance_iff` give the stationary energy.
* `relaxation_eq` gives exponential cooling or heating from any initial
  energy in the linear model.
* `energy_gap` and `optimal_iff` quantify the unique red optimum.
* `above_limit` and `faint_light` give a strict bound at positive
  intensity and its limit as the beams fade.

## Hypotheses

Treat scattering cycles as independent photon kicks, with no other noise
or damping. The per-beam saturation is `s`, the linewidth `Γ` is positive
and the detuning `Δ` is laser frequency minus atomic frequency. The
temperature calculation assumes six equal beams at the centre and the
linear friction model. A solution at the minimum for `s > 0` need not
describe the whole velocity distribution. At zero light there is
neither cooling nor heating.

### `PhyslibColdAtoms.Doppler.kick`

Change in the squared axial momentum per cycle, averaged over an
isotropic emitted direction. `q` is photon momentum, `a` the cosine of
the incident direction and `p` the initial atomic momentum.

```lean
def PhyslibColdAtoms.Doppler.kick (q a p : ℝ) : ℝ
```

Definition:

```lean
def kick (q a p : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (-1 : ℝ)..1, (p + q * (a - x)) ^ 2 - p ^ 2
```

### `PhyslibColdAtoms.Doppler.kick_eq`

The emitted photon contributes one third of its squared momentum.

```lean
theorem PhyslibColdAtoms.Doppler.kick_eq (q a p : ℝ) :
  PhyslibColdAtoms.Doppler.kick q a p = 2 * p * q * a + q ^ 2 * (a ^ 2 + 1 / 3)
```

### `PhyslibColdAtoms.Doppler.moment_change`

At fixed momentum the first term is twice momentum times force. The
remaining two terms come from axial absorption and all emission events.
`R₁` and `R₂` are the axial rates and `Rₜ` sums the transverse rates.

```lean
theorem PhyslibColdAtoms.Doppler.moment_change (q p R₁ R₂ Rₜ : ℝ) :
  R₁ * PhyslibColdAtoms.Doppler.kick q 1 p + R₂ * PhyslibColdAtoms.Doppler.kick q (-1) p +
      Rₜ * PhyslibColdAtoms.Doppler.kick q 0 p =
    2 * p * (q * (R₁ - R₂)) + q ^ 2 * (R₁ + R₂ + (R₁ + R₂ + Rₜ) / 3)
```

### `PhyslibColdAtoms.Doppler.diffusion`

Growth rate of mean squared momentum due to recoil, evaluated at
rest. This convention is twice the diffusion coefficient in an equation
with term `D ∂²f/∂p²`.

```lean
def PhyslibColdAtoms.Doppler.diffusion (ħ k Γ Δ s : ℝ) : ℝ
```

Definition:

```lean
def diffusion (ħ k Γ Δ s : ℝ) : ℝ :=
  restRate Γ Δ s * kick (ħ * k) 1 0 + restRate Γ Δ s * kick (ħ * k) (-1) 0 +
    4 * restRate Γ Δ s * kick (ħ * k) 0 0
```

### `PhyslibColdAtoms.Doppler.diffusion_eq`

Equal axial absorption and emission contributions in six beams.

```lean
theorem PhyslibColdAtoms.Doppler.diffusion_eq (ħ k Γ Δ s : ℝ) :
  PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s =
    4 * (ħ * k) ^ 2 * PhyslibColdAtoms.Doppler.restRate Γ Δ s
```

### `PhyslibColdAtoms.Doppler.energy`

Equilibrium value of `⟨p²⟩/m` for a red beam pair in six-beam molasses.

```lean
def PhyslibColdAtoms.Doppler.energy (ħ Γ Δ s : ℝ) : ℝ
```

Definition:

```lean
def energy (ħ Γ Δ s : ℝ) : ℝ :=
  ħ * Γ * (1 + 6 * s + 4 * (Δ / Γ) ^ 2) / (-8 * (Δ / Γ))
```

### `PhyslibColdAtoms.Doppler.balance`

Recoil and friction balance at the Doppler temperature.

```lean
theorem PhyslibColdAtoms.Doppler.balance {Γ Δ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0) (ħ k : ℝ) :
  PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s =
    2 * PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s * PhyslibColdAtoms.Doppler.energy ħ Γ Δ s
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
- `hΔ : Δ < 0`

### `PhyslibColdAtoms.Doppler.balance_iff`

Positive brightness and red detuning fix the equilibrium energy uniquely.

```lean
theorem PhyslibColdAtoms.Doppler.balance_iff {ħ k Γ Δ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
  (hs : 0 < s) (hΔ : Δ < 0) (E : ℝ) :
  PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s =
      2 * PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s * E ↔
    E = PhyslibColdAtoms.Doppler.energy ħ Γ Δ s
```

Hypotheses:

- `hħ : 0 < ħ`
- `hk : 0 < k`
- `hΓ : 0 < Γ`
- `hs : 0 < s`
- `hΔ : Δ < 0`

### `PhyslibColdAtoms.Doppler.no_light`

With the light off, energy balance alone fixes no temperature.

```lean
theorem PhyslibColdAtoms.Doppler.no_light (ħ k Γ Δ : ℝ) :
  PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ 0 = 0 ∧ PhyslibColdAtoms.Doppler.damping ħ k Γ Δ 0 = 0
```

### `PhyslibColdAtoms.Doppler.bestDetuning`

Detuning that minimises the equilibrium energy at given intensity.

```lean
def PhyslibColdAtoms.Doppler.bestDetuning (Γ s : ℝ) : ℝ
```

Definition:

```lean
def bestDetuning (Γ s : ℝ) : ℝ := -Γ * √(1 + 6 * s) / 2
```

### `PhyslibColdAtoms.Doppler.minimumEnergy`

Minimum equilibrium energy for a positive saturation, continued to
zero saturation by its faint-light limit.

```lean
def PhyslibColdAtoms.Doppler.minimumEnergy (ħ Γ s : ℝ) : ℝ
```

Definition:

```lean
def minimumEnergy (ħ Γ s : ℝ) : ℝ := ħ * Γ * √(1 + 6 * s) / 2
```

### `PhyslibColdAtoms.Doppler.best_red`

The temperature-minimising detuning lies on the red side of the line.

```lean
theorem PhyslibColdAtoms.Doppler.best_red {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) :
  PhyslibColdAtoms.Doppler.bestDetuning Γ s < 0
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.energy_gap`

Exact excess over the optimum for any red detuning.

```lean
theorem PhyslibColdAtoms.Doppler.energy_gap {Γ Δ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0) (ħ : ℝ) :
  PhyslibColdAtoms.Doppler.energy ħ Γ Δ s - PhyslibColdAtoms.Doppler.minimumEnergy ħ Γ s =
    ħ * (Δ - PhyslibColdAtoms.Doppler.bestDetuning Γ s) ^ 2 / (-2 * Δ)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
- `hΔ : Δ < 0`

### `PhyslibColdAtoms.Doppler.minimum_le`

At any other red detuning the equilibrium energy is higher.

```lean
theorem PhyslibColdAtoms.Doppler.minimum_le {ħ Γ Δ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) (hs : 0 ≤ s)
  (hΔ : Δ < 0) :
  PhyslibColdAtoms.Doppler.minimumEnergy ħ Γ s ≤ PhyslibColdAtoms.Doppler.energy ħ Γ Δ s
```

Hypotheses:

- `hħ : 0 < ħ`
- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
- `hΔ : Δ < 0`

### `PhyslibColdAtoms.Doppler.optimal_iff`

Among red detunings, the minimum occurs at exactly one setting.

```lean
theorem PhyslibColdAtoms.Doppler.optimal_iff {ħ Γ Δ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) (hs : 0 ≤ s)
  (hΔ : Δ < 0) :
  PhyslibColdAtoms.Doppler.energy ħ Γ Δ s = PhyslibColdAtoms.Doppler.minimumEnergy ħ Γ s ↔
    Δ = PhyslibColdAtoms.Doppler.bestDetuning Γ s
```

Hypotheses:

- `hħ : 0 < ħ`
- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
- `hΔ : Δ < 0`

### `PhyslibColdAtoms.Doppler.at_best`

The minimum is attained by the displayed red detuning.

```lean
theorem PhyslibColdAtoms.Doppler.at_best {ħ Γ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) (hs : 0 ≤ s) :
  PhyslibColdAtoms.Doppler.energy ħ Γ (PhyslibColdAtoms.Doppler.bestDetuning Γ s) s =
    PhyslibColdAtoms.Doppler.minimumEnergy ħ Γ s
```

Hypotheses:

- `hħ : 0 < ħ`
- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.above_limit`

Every strictly positive intensity lies above the faint-light limit.

```lean
theorem PhyslibColdAtoms.Doppler.above_limit {ħ Γ Δ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) (hs : 0 < s)
  (hΔ : Δ < 0) : ħ * Γ / 2 < PhyslibColdAtoms.Doppler.energy ħ Γ Δ s
```

Hypotheses:

- `hħ : 0 < ħ`
- `hΓ : 0 < Γ`
- `hs : 0 < s`
- `hΔ : Δ < 0`

### `PhyslibColdAtoms.Doppler.faint_light`

The best attainable balance approaches `ħΓ/2` as the beams fade.

```lean
theorem PhyslibColdAtoms.Doppler.faint_light {ħ Γ : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) :
  Filter.Tendsto
    (fun s => PhyslibColdAtoms.Doppler.energy ħ Γ (PhyslibColdAtoms.Doppler.bestDetuning Γ s) s)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (ħ * Γ / 2))
```

Hypotheses:

- `hħ : 0 < ħ`
- `hΓ : 0 < Γ`

### `PhyslibColdAtoms.Doppler.relaxation`

Solution of the second-moment equation. Here `E₀` is the initial
value of `⟨p²⟩/m`.

```lean
def PhyslibColdAtoms.Doppler.relaxation (ħ k Γ Δ s m E₀ t : ℝ) : ℝ
```

Definition:

```lean
def relaxation (ħ k Γ Δ s m E₀ t : ℝ) : ℝ :=
  energy ħ Γ Δ s + (E₀ - energy ħ Γ Δ s) * exp (-(2 * damping ħ k Γ Δ s / m) * t)
```

### `PhyslibColdAtoms.Doppler.relaxation_zero`

The relaxation curve starts at the specified initial energy.

```lean
theorem PhyslibColdAtoms.Doppler.relaxation_zero (ħ k Γ Δ s m E₀ : ℝ) :
  PhyslibColdAtoms.Doppler.relaxation ħ k Γ Δ s m E₀ 0 = E₀
```

### `PhyslibColdAtoms.Doppler.relaxation_deriv`

The displayed trajectory solves the linear second-moment equation.

```lean
theorem PhyslibColdAtoms.Doppler.relaxation_deriv {Γ Δ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0)
  (ħ k m E₀ t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Doppler.relaxation ħ k Γ Δ s m E₀)
    ((PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s -
        2 * PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s *
          PhyslibColdAtoms.Doppler.relaxation ħ k Γ Δ s m E₀ t) /
      m)
    t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
- `hΔ : Δ < 0`

### `PhyslibColdAtoms.Doppler.relaxation_eq`

Every trajectory obeying the linear balance law at nonnegative times
has this exponential form.

```lean
theorem PhyslibColdAtoms.Doppler.relaxation_eq {ħ k Γ Δ s m : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0)
  {Y : ℝ → ℝ}
  (hY :
    ∀ (t : ℝ),
      0 ≤ t →
        HasDerivWithinAt Y
          ((PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s -
              2 * PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s * Y t) /
            m)
          (Set.Ici 0) t)
  {t : ℝ} (ht : 0 ≤ t) : Y t = PhyslibColdAtoms.Doppler.relaxation ħ k Γ Δ s m (Y 0) t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
- `hΔ : Δ < 0`
- `hY : ∀ (t : ℝ), 0 ≤ t → HasDerivWithinAt Y ((PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s - 2 * PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s * Y t) / m) (Set.Ici 0) t`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Doppler.relaxation_tendsto`

Positive light and red detuning make the memory of the initial energy vanish.

```lean
theorem PhyslibColdAtoms.Doppler.relaxation_tendsto {ħ k Γ Δ s m : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
  (hs : 0 < s) (hΔ : Δ < 0) (hm : 0 < m) (E₀ : ℝ) :
  Filter.Tendsto (PhyslibColdAtoms.Doppler.relaxation ħ k Γ Δ s m E₀) Filter.atTop
    (nhds (PhyslibColdAtoms.Doppler.energy ħ Γ Δ s))
```

Hypotheses:

- `hħ : 0 < ħ`
- `hk : 0 < k`
- `hΓ : 0 < Γ`
- `hs : 0 < s`
- `hΔ : Δ < 0`
- `hm : 0 < m`
