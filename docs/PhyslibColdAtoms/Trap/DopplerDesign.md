# Fastest linear cooling for a temperature budget

Module `PhyslibColdAtoms.Trap.DopplerDesign`, source [`PhyslibColdAtoms/Trap/DopplerDesign.lean`](../../../PhyslibColdAtoms/Trap/DopplerDesign.lean).

## Overview

Let `θ = k_B T / (ħΓ)` be the equilibrium energy in linewidth units
and let `a = α / (ħk²)` measure the friction. Cooling is faster at
larger friction for a fixed mass. With red detuning `d = Δ/Γ` the
six-beam model gives the exact tradeoff

`2θ - 1 - 12aθ² = (2d + 1)² / (-4d)`.

At a prescribed temperature the optimum is always half a linewidth
to the red. Adjust brightness to achieve that temperature. With only
a ceiling on temperature, it never pays to go hotter than `θ = 1`.

## Key results

* `energy_scale` and `damping_scale` relate the dimensionless model
  to physical units.
* `tradeoff` gives the penalty for any other red detuning.
* `damping_max` and `damping_max_iff` give the unrestricted maximum
  and the unique setting that achieves it.
* `cap_optimum` and `cap_unique` give the fastest setting at or below
  a prescribed equilibrium energy.
* `fastest_relaxation` gives the corresponding time scale at full speed.

## Hypotheses

Use equal plane waves in all six directions and the linear friction
and independent-recoil model at the centre. Vary detuning and the
common per-beam saturation freely. A ceiling in units of `ħΓ` must
exceed `1/2` to be attainable with nonzero cooling. This optimises the
linear decay rate, with no restriction on laser power or capture
velocity.

### `PhyslibColdAtoms.Doppler.energy_scale`

Multiply the equilibrium energy in linewidth units by `ħΓ`.

```lean
theorem PhyslibColdAtoms.Doppler.energy_scale (ħ Γ Δ s : ℝ) :
  PhyslibColdAtoms.Doppler.energy ħ Γ Δ s = ħ * Γ * PhyslibColdAtoms.Doppler.energy 1 1 (Δ / Γ) s
```

### `PhyslibColdAtoms.Doppler.damping_scale`

Multiply the dimensionless friction coefficient by `ħk²`.

```lean
theorem PhyslibColdAtoms.Doppler.damping_scale (ħ k Γ Δ s : ℝ) :
  PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s =
    ħ * k ^ 2 * PhyslibColdAtoms.Doppler.damping 1 1 1 (Δ / Γ) s
```

### `PhyslibColdAtoms.Doppler.designSaturation`

The saturation per beam that reaches `θ` at half a linewidth to the red.

```lean
def PhyslibColdAtoms.Doppler.designSaturation (θ : ℝ) : ℝ
```

Definition:

```lean
def designSaturation (θ : ℝ) : ℝ := (2 * θ - 1) / 3
```

### `PhyslibColdAtoms.Doppler.designDamping`

The maximum friction at a given equilibrium energy, in units of `ħk²`.

```lean
def PhyslibColdAtoms.Doppler.designDamping (θ : ℝ) : ℝ
```

Definition:

```lean
def designDamping (θ : ℝ) : ℝ := (2 * θ - 1) / (12 * θ ^ 2)
```

### `PhyslibColdAtoms.Doppler.tradeoff`

The exact detuning cost when both temperature and friction matter.

```lean
theorem PhyslibColdAtoms.Doppler.tradeoff {d s : ℝ} (hd : d < 0) (hs : 0 ≤ s) :
  have θ := PhyslibColdAtoms.Doppler.energy 1 1 d s;
  2 * θ - 1 - 12 * PhyslibColdAtoms.Doppler.damping 1 1 1 d s * θ ^ 2 = (2 * d + 1) ^ 2 / (-4 * d)
```

Hypotheses:

- `hd : d < 0`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.design_at`

The proposed setting reaches the target energy and the corresponding
friction simultaneously.

```lean
theorem PhyslibColdAtoms.Doppler.design_at {θ : ℝ} (hθ : 1 / 2 < θ) :
  0 < PhyslibColdAtoms.Doppler.designSaturation θ ∧
    PhyslibColdAtoms.Doppler.energy 1 1 (-1 / 2) (PhyslibColdAtoms.Doppler.designSaturation θ) = θ ∧
      PhyslibColdAtoms.Doppler.damping 1 1 1 (-1 / 2)
          (PhyslibColdAtoms.Doppler.designSaturation θ) =
        PhyslibColdAtoms.Doppler.designDamping θ
```

Hypotheses:

- `hθ : 1 / 2 < θ`

### `PhyslibColdAtoms.Doppler.damping_bound`

No other red-detuned setting cools faster at its equilibrium energy.

```lean
theorem PhyslibColdAtoms.Doppler.damping_bound {d s : ℝ} (hd : d < 0) (hs : 0 < s) :
  PhyslibColdAtoms.Doppler.damping 1 1 1 d s ≤
    PhyslibColdAtoms.Doppler.designDamping (PhyslibColdAtoms.Doppler.energy 1 1 d s)
```

Hypotheses:

- `hd : d < 0`
- `hs : 0 < s`

### `PhyslibColdAtoms.Doppler.damping_bound_iff`

Equality at fixed temperature forces both the detuning and brightness.

```lean
theorem PhyslibColdAtoms.Doppler.damping_bound_iff {d s : ℝ} (hd : d < 0) (hs : 0 < s) :
  PhyslibColdAtoms.Doppler.damping 1 1 1 d s =
      PhyslibColdAtoms.Doppler.designDamping (PhyslibColdAtoms.Doppler.energy 1 1 d s) ↔
    d = -1 / 2 ∧
      s = PhyslibColdAtoms.Doppler.designSaturation (PhyslibColdAtoms.Doppler.energy 1 1 d s)
```

Hypotheses:

- `hd : d < 0`
- `hs : 0 < s`

### `PhyslibColdAtoms.Doppler.damping_max`

The largest linear friction coefficient across all red detunings
and positive intensities is `ħk²/12`.

```lean
theorem PhyslibColdAtoms.Doppler.damping_max {ħ k Γ Δ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) (hΔ : Δ < 0)
  (hs : 0 < s) : PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s ≤ ħ * k ^ 2 / 12
```

Hypotheses:

- `hħ : 0 < ħ`
- `hΓ : 0 < Γ`
- `hΔ : Δ < 0`
- `hs : 0 < s`

### `PhyslibColdAtoms.Doppler.damping_max_iff`

The maximum is achieved only with `Δ = -Γ/2` and saturation
`1/3` per beam.

```lean
theorem PhyslibColdAtoms.Doppler.damping_max_iff {ħ k Γ Δ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
  (hΔ : Δ < 0) (hs : 0 < s) :
  PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s = ħ * k ^ 2 / 12 ↔ Δ = -Γ / 2 ∧ s = 1 / 3
```

Hypotheses:

- `hħ : 0 < ħ`
- `hk : 0 < k`
- `hΓ : 0 < Γ`
- `hΔ : Δ < 0`
- `hs : 0 < s`

### `PhyslibColdAtoms.Doppler.design_strict`

For energies up to one linewidth, more thermal allowance permits
strictly faster cooling.

```lean
theorem PhyslibColdAtoms.Doppler.design_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
  PhyslibColdAtoms.Doppler.designDamping x < PhyslibColdAtoms.Doppler.designDamping y
```

Hypotheses:

- `hx : 0 < x`
- `hxy : x < y`
- `hy : y ≤ 1`

### `PhyslibColdAtoms.Doppler.cap_optimum`

For a ceiling `T` on dimensionless equilibrium energy, the fastest
setting reaches the lower of `T` and one linewidth of energy.

```lean
theorem PhyslibColdAtoms.Doppler.cap_optimum {T : ℝ} (hT : 1 / 2 < T) :
  have θ := min T 1;
  have s₀ := PhyslibColdAtoms.Doppler.designSaturation θ;
  0 < s₀ ∧
    PhyslibColdAtoms.Doppler.energy 1 1 (-1 / 2) s₀ ≤ T ∧
      ∀ (d s : ℝ),
        d < 0 →
          0 < s →
            PhyslibColdAtoms.Doppler.energy 1 1 d s ≤ T →
              PhyslibColdAtoms.Doppler.damping 1 1 1 d s ≤
                PhyslibColdAtoms.Doppler.damping 1 1 1 (-1 / 2) s₀
```

Hypotheses:

- `hT : 1 / 2 < T`

### `PhyslibColdAtoms.Doppler.cap_unique`

Equality in the temperature-constrained design fixes the two controls.

```lean
theorem PhyslibColdAtoms.Doppler.cap_unique {T d s : ℝ} (hT : 1 / 2 < T) (hd : d < 0) (hs : 0 < s)
  (hcap : PhyslibColdAtoms.Doppler.energy 1 1 d s ≤ T) :
  PhyslibColdAtoms.Doppler.damping 1 1 1 d s =
      PhyslibColdAtoms.Doppler.damping 1 1 1 (-1 / 2)
        (PhyslibColdAtoms.Doppler.designSaturation (min T 1)) ↔
    d = -1 / 2 ∧ s = PhyslibColdAtoms.Doppler.designSaturation (min T 1)
```

Hypotheses:

- `hT : 1 / 2 < T`
- `hd : d < 0`
- `hs : 0 < s`
- `hcap : PhyslibColdAtoms.Doppler.energy 1 1 d s ≤ T`

### `PhyslibColdAtoms.Doppler.fastest_relaxation`

At the fastest setting the equilibrium energy is one linewidth and
the second moment has time constant `6m/(ħk²)`.

```lean
theorem PhyslibColdAtoms.Doppler.fastest_relaxation {ħ k Γ : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
  (m E₀ t : ℝ) :
  PhyslibColdAtoms.Doppler.relaxation ħ k Γ (-Γ / 2) (1 / 3) m E₀ t =
    ħ * Γ + (E₀ - ħ * Γ) * Real.exp (-(ħ * k ^ 2 / (6 * m)) * t)
```

Hypotheses:

- `hħ : 0 < ħ`
- `hk : 0 < k`
- `hΓ : 0 < Γ`
