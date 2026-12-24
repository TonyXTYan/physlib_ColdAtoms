# An ideal gas released from a harmonic trap

Module `PhyslibColdAtoms.TimeOfFlight.TrapRelease`, source [`PhyslibColdAtoms/TimeOfFlight/TrapRelease.lean`](../../../PhyslibColdAtoms/TimeOfFlight/TrapRelease.lean).

## Overview

A level of a harmonic trap that is released keeps its shape: at time `t` its density is that of the
trapped level with every length along axis `i` stretched by `√(1 + ωᵢ²t²)`. This is exact, for each
level and at every time, so it also holds for a gas with any numbers of atoms in the levels. With the
Bose occupation this is the expansion of an ideal Bose gas at any temperature, condensate included,
and no semiclassical approximation is made.

## Key results

* `scaled_solves` : if `b̈ = -k(t) b + ω²/b³` and `θ̇ = 1/b²`, a level `χ` with energy `E` of the
  oscillator with frequency `ω` gives a solution
  `b^{-1/2} e^{i(mḃx²/2ħb - Eθ/ħ)} χ(x/b)` of the Schrödinger equation with the potential
  `½ m k(t) x²`. The trap may be changed in any way, and `k = 0` is a release.
* `released_solves`, `released_zero` : the product waves of the trap with `b = √(1 + ω²t²)` solve the
  free equation and start from `HarmonicTrap.wave`.
* `norm_sq_released` : the density only changes its scale.
* `gasDensity_eq`, `atoms_released`, `width_released` : for a gas with `N n` atoms in level `n` the
  density changes its scale, the number is conserved, and the mean square along axis `i` grows as
  `1 + ωᵢ²t²`. `boseGas_released` is this for the Bose occupation.

## Hypotheses

No interactions, before or after the release. The levels are the product waves of
`Trap/Levels`; that a product basis is complete is not used.

## A. One axis, and any change of the trap

### `PhyslibColdAtoms.TimeOfFlight.scaled`

A level `χ` with energy `E`, stretched by `b`, with the phase of the motion `ẋ = (ḃ/b) x`.

```lean
def PhyslibColdAtoms.TimeOfFlight.scaled (ħ m E : ℝ) (b b' θ : ℝ → ℝ) (χ : ℝ → ℂ) (x t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def scaled (ħ m E : ℝ) (b b' θ : ℝ → ℝ) (χ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  (((√(b t))⁻¹ : ℝ) : ℂ) * (cexp (I * (m * b' t / (2 * ħ * b t) * x ^ 2 - E * θ t / ħ : ℝ)) * χ (x / b t))
```

### `PhyslibColdAtoms.TimeOfFlight.scaled_solves`

**Scaling solution** of `iħ ∂ₜΨ = -(ħ²/2m) ∂ₓ²Ψ + ½ m k(t) x² Ψ`, written as
`∂ₜΨ = (iħ/2m) ∂ₓ²Ψ - (im k/2ħ) x² Ψ`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.scaled_solves {ħ m ω E : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
  {k b b' θ : ℝ → ℝ} (hb : ∀ (t : ℝ), 0 < b t) (db : ∀ (t : ℝ), HasDerivAt b (b' t) t)
  (db' : ∀ (t : ℝ), HasDerivAt b' (-(k t * b t) + ω ^ 2 / b t ^ 3) t)
  (dθ : ∀ (t : ℝ), HasDerivAt θ (1 / b t ^ 2) t) {χ χ' χ'' : ℝ → ℂ}
  (dχ : ∀ (y : ℝ), HasDerivAt χ (χ' y) y) (dχ' : ∀ (y : ℝ), HasDerivAt χ' (χ'' y) y)
  (hχ : ∀ (y : ℝ), -(↑ħ ^ 2 / (2 * ↑m)) * χ'' y + ↑m * ↑ω ^ 2 / 2 * ↑y ^ 2 * χ y = ↑E * χ y)
  (x t : ℝ) :
  ∃ Ψ₁ Ψ₂,
    (∀ (y : ℝ),
        HasDerivAt (fun y => PhyslibColdAtoms.TimeOfFlight.scaled ħ m E b b' θ χ y t) (Ψ₁ y) y) ∧
      (∀ (y : ℝ), HasDerivAt Ψ₁ (Ψ₂ y) y) ∧
        HasDerivAt (fun t => PhyslibColdAtoms.TimeOfFlight.scaled ħ m E b b' θ χ x t)
          (Complex.I * ↑ħ / (2 * ↑m) * Ψ₂ x -
            Complex.I * ↑m * ↑(k t) / (2 * ↑ħ) * ↑x ^ 2 *
              PhyslibColdAtoms.TimeOfFlight.scaled ħ m E b b' θ χ x t)
          t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hm : m ≠ 0`
- `hb : ∀ (t : ℝ), 0 < b t`
- `db : ∀ (t : ℝ), HasDerivAt b (b' t) t`
- `db' : ∀ (t : ℝ), HasDerivAt b' (-(k t * b t) + ω ^ 2 / b t ^ 3) t`
- `dθ : ∀ (t : ℝ), HasDerivAt θ (1 / b t ^ 2) t`
- `dχ : ∀ (y : ℝ), HasDerivAt χ (χ' y) y`
- `dχ' : ∀ (y : ℝ), HasDerivAt χ' (χ'' y) y`
- `hχ : ∀ (y : ℝ), -(↑ħ ^ 2 / (2 * ↑m)) * χ'' y + ↑m * ↑ω ^ 2 / 2 * ↑y ^ 2 * χ y = ↑E * χ y`

### `PhyslibColdAtoms.TimeOfFlight.norm_sq_scaled`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.norm_sq_scaled {ħ m E : ℝ} {b b' θ : ℝ → ℝ} {t : ℝ} (hb : 0 < b t)
  (χ : ℝ → ℂ) (x : ℝ) :
  ‖PhyslibColdAtoms.TimeOfFlight.scaled ħ m E b b' θ χ x t‖ ^ 2 = (b t)⁻¹ * ‖χ (x / b t)‖ ^ 2
```

Hypotheses:

- `hb : 0 < b t`

## B. The levels of the trap after the release

### `PhyslibColdAtoms.TimeOfFlight.released`

The wave at time `t` of an atom that was in level `n` of the trap when it was released.

```lean
def PhyslibColdAtoms.TimeOfFlight.released {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (n : Fin d → ℕ)
  (x : Fin d → ℝ) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def released (n : Fin d → ℕ) (x : Fin d → ℝ) (t : ℝ) : ℂ :=
  ∏ i, scaled ℏ T.m ((T.axis i).eigenValue (n i)) (growth (T.ω i))
    (fun t => T.ω i ^ 2 * t / growth (T.ω i) t) (fun t => Real.arctan (T.ω i * t) / T.ω i)
    ((T.axis i).eigenfunction (n i)) (x i) t
```

### `PhyslibColdAtoms.TimeOfFlight.released_zero`

The wave starts from the level of the trap.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.released_zero {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (x : Fin d → ℝ) : PhyslibColdAtoms.TimeOfFlight.released T n x 0 = T.wave n x
```

### `PhyslibColdAtoms.TimeOfFlight.released_solves`

**The released wave solves the free Schrödinger equation** `∂ₜΨ = (iħ/2m) ∑ ∂ᵢ²Ψ`. The function
`D₂ i` is the second derivative along axis `i`, with the other coordinates held fixed.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.released_solves {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (x : Fin d → ℝ) (t : ℝ) :
  ∃ D₁ D₂,
    (∀ (i : Fin d) (y : ℝ),
        HasDerivAt (fun y => PhyslibColdAtoms.TimeOfFlight.released T n (Function.update x i y) t)
          (D₁ i y) y) ∧
      (∀ (i : Fin d) (y : ℝ), HasDerivAt (D₁ i) (D₂ i y) y) ∧
        HasDerivAt (fun t => PhyslibColdAtoms.TimeOfFlight.released T n x t)
          (Complex.I * ↑↑Constants.ℏ / (2 * ↑T.m) * ∑ i, D₂ i (x i)) t
```

### `PhyslibColdAtoms.TimeOfFlight.norm_sq_released`

**The density of a released level only changes its scale**, by `√(1 + ωᵢ²t²)` along axis `i`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.norm_sq_released {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (x : Fin d → ℝ) (t : ℝ) :
  ‖PhyslibColdAtoms.TimeOfFlight.released T n x t‖ ^ 2 =
    (∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
      ‖T.wave n fun i => x i / PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t‖ ^ 2
```

## C. A gas

### `PhyslibColdAtoms.TimeOfFlight.gasDensity`

The density at time `t` of a gas with `N n` atoms in level `n` at the release.

```lean
def PhyslibColdAtoms.TimeOfFlight.gasDensity {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (N : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def gasDensity (N : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑' n, N n * ‖released T n x t‖ ^ 2
```

### `PhyslibColdAtoms.TimeOfFlight.gasDensity_zero`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.gasDensity_zero {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (N : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) :
  PhyslibColdAtoms.TimeOfFlight.gasDensity T N x 0 = ∑' (n : Fin d → ℕ), N n * ‖T.wave n x‖ ^ 2
```

### `PhyslibColdAtoms.TimeOfFlight.gasDensity_eq`

**An ideal gas keeps its shape when the trap is switched off**, whatever the numbers of atoms in the
levels: `n(x,t) = n(x₁/b₁, …, 0)/(b₁ ⋯ b_d)` with `bᵢ = √(1 + ωᵢ²t²)`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.gasDensity_eq {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (N : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) (t : ℝ) :
  PhyslibColdAtoms.TimeOfFlight.gasDensity T N x t =
    (∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
      PhyslibColdAtoms.TimeOfFlight.gasDensity T N
        (fun i => x i / PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t) 0
```

### `PhyslibColdAtoms.TimeOfFlight.atoms_released`

The number of atoms is conserved.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.atoms_released {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (N : (Fin d → ℕ) → ℝ) (t : ℝ) :
  ∫ (x : Fin d → ℝ), PhyslibColdAtoms.TimeOfFlight.gasDensity T N x t =
    ∫ (x : Fin d → ℝ), PhyslibColdAtoms.TimeOfFlight.gasDensity T N x 0
```

### `PhyslibColdAtoms.TimeOfFlight.width_released`

**The width after a flight**: the mean square along axis `i` has grown by `1 + ωᵢ²t²`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.width_released {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (N : (Fin d → ℕ) → ℝ) (t : ℝ) (i : Fin d) :
  ∫ (x : Fin d → ℝ), x i ^ 2 * PhyslibColdAtoms.TimeOfFlight.gasDensity T N x t =
    (1 + T.ω i ^ 2 * t ^ 2) *
      ∫ (x : Fin d → ℝ), x i ^ 2 * PhyslibColdAtoms.TimeOfFlight.gasDensity T N x 0
```

### `PhyslibColdAtoms.TimeOfFlight.boseGas_released`

**The ideal Bose gas**, exactly: at temperature `k_BT` and fugacity `z`, with the Bose occupation of
every level of the trap, the released cloud keeps its shape. Condensate and thermal cloud stretch by the
same factors.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.boseGas_released {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kT z : ℝ) (x : Fin d → ℝ) (t : ℝ) :
  PhyslibColdAtoms.TimeOfFlight.gasDensity T
      (PhyslibColdAtoms.occupation (fun i => T.quantum i / kT) z) x t =
    (∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
      ∑' (n : Fin d → ℕ),
        PhyslibColdAtoms.occupation (fun i => T.quantum i / kT) z n *
          ‖T.wave n fun i => x i / PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t‖ ^ 2
```
