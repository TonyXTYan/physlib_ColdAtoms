# The core of a vortex

Module `PhyslibColdAtoms.Condensate.VortexCore`, source [`PhyslibColdAtoms/Condensate/VortexCore.lean`](../../../PhyslibColdAtoms/Condensate/VortexCore.lean).

## Overview

A vortex with `d` quanta of circulation in a uniform condensate is the state
`ψ = √n₀ f(r/ξ) e^{idθ}`, with the healing length `ξ = ħ/√(m g n₀)`. The Gross-Pitaevskii equation
turns into an ordinary equation for the profile `f`,

  `f'' + f'/r - d² f/r² + 2 (1 - f²) f = 0`,  `f(0) = 0`,  `f → 1` far away.

The profile has no closed form. The integral over its core has one:

  `∫ (1 - f²)² d²r = π d²`, in units of `ξ²`.

It holds because the function `d²f² + r²(1 - f²)² - (r f')²` has the derivative `2r(1 - f²)²`.
Physically it fixes the interaction energy of the core, `½g ∫ (|ψ|² - n₀)² = d² π n₀ ħ²/(2m)`.

## Key results

* `hasDerivAt_balance` : the derivative just named.
* `IsVortexProfile.integral_core` : `∫₀^∞ r (1 - f²)² dr = d²/2`, and the integral converges.
* `IsVortexProfile.integral_core_plane` : `∫ (1 - f²)² d²r = π d²` over the plane.
* `IsVortexProfile.interaction_energy` : the same in physical units.

## What is assumed

That a profile exists, with the behaviour at the centre and far away that `IsVortexProfile` lists.

## References

* H. Brezis, F. Merle, T. Rivière, *Quantization effects for -Δu = u(1 - |u|²) in ℝ²*,
  Arch. Rational Mech. Anal. 126, 35 (1994). Their lengths are `√2` times shorter.
* C. J. Pethick, H. Smith, *Bose-Einstein Condensation in Dilute Gases*, chapter on vortices.

### `PhyslibColdAtoms.VortexCore.IsVortexProfile`

The radial profile `f` of a vortex with `d` quanta, with the slope `f'`; lengths in units of the
healing length `ħ/√(m g n₀)`. The equation is written for `r f'`.

```lean
structure PhyslibColdAtoms.VortexCore.IsVortexProfile (d : ℝ) (f f' : ℝ → ℝ) : Prop
```

Definition:

```lean
structure IsVortexProfile (d : ℝ) (f f' : ℝ → ℝ) : Prop where
  /-- `f'` is the slope of `f`. -/
  slope : ∀ r, 0 < r → HasDerivAt f (f' r) r
  /-- `(r f')' = d² f/r - 2 r (1 - f²) f`. -/
  equation : ∀ r, 0 < r →
    HasDerivAt (fun r => r * f' r) (d ^ 2 * f r / r - 2 * r * (1 - f r ^ 2) * f r) r
  /-- No atoms at the centre. -/
  centre : f 0 = 0
  /-- The profile is continuous at the centre. -/
  centre_cont : ContinuousWithinAt f (Ici 0) 0
  /-- `r f' → 0` at the centre. -/
  centre_slope : ContinuousWithinAt (fun r => r * f' r) (Ici 0) 0
  /-- Far away the density is that of the uniform gas, with an error smaller than `1/r`. -/
  far : Tendsto (fun r => r * (1 - f r ^ 2)) atTop (𝓝 0)
  /-- `r f' → 0` far away. -/
  far_slope : Tendsto (fun r => r * f' r) atTop (𝓝 0)
```

### `PhyslibColdAtoms.VortexCore.balance`

The function whose growth is the integral over the core.

```lean
def PhyslibColdAtoms.VortexCore.balance (d : ℝ) (f f' : ℝ → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def balance (d : ℝ) (f f' : ℝ → ℝ) (r : ℝ) : ℝ :=
  d ^ 2 * f r ^ 2 + (r * (1 - f r ^ 2)) ^ 2 - (r * f' r) ^ 2
```

### `PhyslibColdAtoms.VortexCore.hasDerivAt_balance`

**The terms with the slope cancel**, and only the integrand of the core is left.

```lean
theorem PhyslibColdAtoms.VortexCore.hasDerivAt_balance {d : ℝ} {f f' : ℝ → ℝ}
  (h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f') {r : ℝ} (hr : 0 < r) :
  HasDerivAt (PhyslibColdAtoms.VortexCore.balance d f f') (2 * (r * (1 - f r ^ 2) ^ 2)) r
```

Hypotheses:

- `h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f'`
- `hr : 0 < r`

### `PhyslibColdAtoms.VortexCore.IsVortexProfile.continuousWithinAt_balance`

```lean
theorem PhyslibColdAtoms.VortexCore.IsVortexProfile.continuousWithinAt_balance {d : ℝ} {f f' : ℝ → ℝ}
  (h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f') :
  ContinuousWithinAt (PhyslibColdAtoms.VortexCore.balance d f f') (Set.Ici 0) 0
```

Hypotheses:

- `h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f'`

### `PhyslibColdAtoms.VortexCore.IsVortexProfile.balance_zero`

```lean
theorem PhyslibColdAtoms.VortexCore.IsVortexProfile.balance_zero {d : ℝ} {f f' : ℝ → ℝ}
  (h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f') :
  PhyslibColdAtoms.VortexCore.balance d f f' 0 = 0
```

Hypotheses:

- `h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f'`

### `PhyslibColdAtoms.VortexCore.IsVortexProfile.tendsto_density`

The density tends to that of the uniform gas.

```lean
theorem PhyslibColdAtoms.VortexCore.IsVortexProfile.tendsto_density {d : ℝ} {f f' : ℝ → ℝ}
  (h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f') :
  Filter.Tendsto (fun r => f r ^ 2) Filter.atTop (nhds 1)
```

Hypotheses:

- `h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f'`

### `PhyslibColdAtoms.VortexCore.IsVortexProfile.tendsto_balance`

```lean
theorem PhyslibColdAtoms.VortexCore.IsVortexProfile.tendsto_balance {d : ℝ} {f f' : ℝ → ℝ}
  (h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f') :
  Filter.Tendsto (PhyslibColdAtoms.VortexCore.balance d f f') Filter.atTop (nhds (d ^ 2))
```

Hypotheses:

- `h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f'`

### `PhyslibColdAtoms.VortexCore.IsVortexProfile.integrableOn_core`

```lean
theorem PhyslibColdAtoms.VortexCore.IsVortexProfile.integrableOn_core {d : ℝ} {f f' : ℝ → ℝ}
  (h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f') :
  MeasureTheory.IntegrableOn (fun r => r * (1 - f r ^ 2) ^ 2) (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f'`

### `PhyslibColdAtoms.VortexCore.IsVortexProfile.integral_core`

**The integral over the core**, without knowing the profile.

```lean
theorem PhyslibColdAtoms.VortexCore.IsVortexProfile.integral_core {d : ℝ} {f f' : ℝ → ℝ}
  (h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f') :
  ∫ (r : ℝ) in Set.Ioi 0, r * (1 - f r ^ 2) ^ 2 = d ^ 2 / 2
```

Hypotheses:

- `h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f'`

### `PhyslibColdAtoms.VortexCore.IsVortexProfile.integral_core_plane`

**The same over the plane**: `∫ (1 - f²)² d²r = π d²`, in units of the healing length squared.

```lean
theorem PhyslibColdAtoms.VortexCore.IsVortexProfile.integral_core_plane {d : ℝ} {f f' : ℝ → ℝ}
  (h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f') :
  ∫ (x : EuclideanSpace ℝ (Fin 2)), (1 - f ‖x‖ ^ 2) ^ 2 = Real.pi * d ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f'`

### `PhyslibColdAtoms.VortexCore.IsVortexProfile.interaction_energy`

**Interaction energy of the core**, `½g ∫ (|ψ|² - n₀)² = d² π n₀ ħ²/(2m)`, for the density
`n₀ f(r/ξ)²` with `ξ = ħ/√(m g n₀)`.

```lean
theorem PhyslibColdAtoms.VortexCore.IsVortexProfile.interaction_energy {d : ℝ} {f f' : ℝ → ℝ}
  (h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f') {m g n₀ : ℝ} (hm : 0 < m) (hg : 0 < g)
  (hn : 0 < n₀) :
  g / 2 *
      ∫ (x : EuclideanSpace ℝ (Fin 2)),
        (n₀ * f (‖x‖ / (↑Constants.ℏ / √(m * g * n₀))) ^ 2 - n₀) ^ 2 =
    d ^ 2 * (Real.pi * n₀ * ↑Constants.ℏ ^ 2 / (2 * m))
```

Hypotheses:

- `h : PhyslibColdAtoms.VortexCore.IsVortexProfile d f f'`
- `hm : 0 < m`
- `hg : 0 < g`
- `hn : 0 < n₀`
