# A Thomas-Fermi condensate released from its trap

Module `PhyslibColdAtoms.TimeOfFlight.CondensateExpansion`, source [`PhyslibColdAtoms/TimeOfFlight/CondensateExpansion.lean`](../../../PhyslibColdAtoms/TimeOfFlight/CondensateExpansion.lean).

## Overview

When the trap is switched off the interaction drives the condensate apart. The density
`n(x,t) = n_TF(x₁/b₁, x₂/b₂, x₃/b₃)/(b₁b₂b₃)` with the velocity `uᵢ = (ḃᵢ/bᵢ) xᵢ` follows the equations of
an ideal fluid exactly, when the `bᵢ` obey `b̈ᵢ = ωᵢ²/(bᵢ b₁b₂b₃)` (`TimeOfFlight/ScalingEquations`).

**Where the quantum pressure is dropped.** The full Gross-Pitaevskii equation has one more term, the
quantum pressure `-(ħ²/2m) Δ√n`. `gross_pitaevskii_residual` says exactly how the two are related: the
wave `√n e^{iS}` made from the scaling solution satisfies the Gross-Pitaevskii equation inside the cloud
up to this one term. Dropping it is the approximation, both for the profile in the trap and during the
flight. At the edge of the cloud, where `Δ√n` is not bounded, it is not small. What it does to the density
and to the size of the cloud all the same is bounded in `TimeOfFlight/QuantumPressure`.

## Key results

* `continuity`, `euler` : conservation of atoms and Newton's law, `m(∂ₜuᵢ + u·∇uᵢ) = -∂ᵢ(g n)`, inside the
  cloud and without a trap.
* `gross_pitaevskii_residual` : the statement above.
* `atoms_expanding` : the number of atoms stays the same.
* `kinetic_energy`, `tendsto_kinetic_energy` : the kinetic energy of the flow is
  `(2/7) μN (1 - 1/(b₁b₂b₃))`, so in the end all of the interaction energy `(2/7) μN` is motion.
* `condensate_inversion`, `condensate_final_ratio` : a condensate that was shorter along the tight axis
  is longer along it from a certain time on, and stays so.

### `PhyslibColdAtoms.TimeOfFlight.expandingDensity`

The density at time `t`.

```lean
def PhyslibColdAtoms.TimeOfFlight.expandingDensity (T : PhyslibColdAtoms.HarmonicTrap 3) (g μ : ℝ)
  (b : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def expandingDensity (b : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  density T g μ (fun i => x i / b t i) / ∏ j, b t j
```

### `PhyslibColdAtoms.TimeOfFlight.flow`

The velocity `(ḃᵢ/bᵢ) xᵢ` at `x` along axis `i`.

```lean
def PhyslibColdAtoms.TimeOfFlight.flow (b v : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ
```

Definition:

```lean
noncomputable def flow (b v : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ :=
  v t i / b t i * x i
```

### `PhyslibColdAtoms.TimeOfFlight.Inside`

The edge of the cloud at time `t` is the stretched ellipsoid; inside it the trap potential at the
starting point is below `μ`.

```lean
def PhyslibColdAtoms.TimeOfFlight.Inside (T : PhyslibColdAtoms.HarmonicTrap 3) (μ : ℝ)
  (b : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Prop
```

Definition:

```lean
def Inside (b : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Prop := potential T (fun i => x i / b t i) < μ
```

## A. The density inside the cloud

## B. The equations of an ideal fluid

### `PhyslibColdAtoms.TimeOfFlight.continuity`

**Conservation of atoms**, `∂ₜn = -∇·(n u)`, inside the cloud. `J i` is the derivative of `n uᵢ` along
axis `i`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.continuity {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (hg : 0 < g) (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  {x : Fin 3 → ℝ} {t : ℝ} (hx : PhyslibColdAtoms.TimeOfFlight.Inside T μ b x t) :
  ∃ J,
    (∀ (i : Fin 3),
        HasDerivAt
          (fun y =>
            PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b (Function.update x i y) t *
              PhyslibColdAtoms.TimeOfFlight.flow b v (Function.update x i y) t i)
          (J i) (x i)) ∧
      HasDerivAt (fun t => PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t) (-∑ i, J i) t
```

Hypotheses:

- `hg : 0 < g`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hx : PhyslibColdAtoms.TimeOfFlight.Inside T μ b x t`

### `PhyslibColdAtoms.TimeOfFlight.euler`

**Newton's law for the fluid**, `m (∂ₜuᵢ + u·∇uᵢ) = -∂ᵢ(g n)`, inside the cloud, after the trap has been
switched off. Along axis `i` the velocity depends only on `xᵢ`, so `u·∇uᵢ = uᵢ ∂ᵢuᵢ`. The quantum pressure
is absent: this is the approximation.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.euler {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (hg : 0 < g) (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  {x : Fin 3 → ℝ} {t : ℝ} (hx : PhyslibColdAtoms.TimeOfFlight.Inside T μ b x t) (i : Fin 3) :
  ∃ A D F,
    HasDerivAt (fun t => PhyslibColdAtoms.TimeOfFlight.flow b v x t i) A t ∧
      HasDerivAt (fun y => PhyslibColdAtoms.TimeOfFlight.flow b v (Function.update x i y) t i) D
          (x i) ∧
        HasDerivAt
            (fun y =>
              g * PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b (Function.update x i y) t)
            F (x i) ∧
          T.m * (A + PhyslibColdAtoms.TimeOfFlight.flow b v x t i * D) = -F
```

Hypotheses:

- `hg : 0 < g`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hx : PhyslibColdAtoms.TimeOfFlight.Inside T μ b x t`

## C. The Gross-Pitaevskii equation

### `PhyslibColdAtoms.TimeOfFlight.expandingPhase`

The phase `S = (m/2ħ) ∑ (ḃᵢ/bᵢ) xᵢ² - Θ(t)`, whose slope is `m u/ħ`.

```lean
def PhyslibColdAtoms.TimeOfFlight.expandingPhase (T : PhyslibColdAtoms.HarmonicTrap 3)
  (b v : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def expandingPhase (b v : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  T.m / (2 * ℏ) * ∑ i, v t i / b t i * x i ^ 2 - Θ t
```

### `PhyslibColdAtoms.TimeOfFlight.expandingWave`

The wave `√n e^{iS}` of the expanding condensate.

```lean
def PhyslibColdAtoms.TimeOfFlight.expandingWave (T : PhyslibColdAtoms.HarmonicTrap 3) (g μ : ℝ)
  (b v : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def expandingWave (b v : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  (√(expandingDensity T g μ b x t) : ℝ) * Complex.exp (Complex.I * (expandingPhase T b v Θ x t : ℝ))
```

### `PhyslibColdAtoms.TimeOfFlight.gross_pitaevskii_residual`

**Exactly the quantum pressure is missing.** Let `Θ̇ = μ/(ħ b₁b₂b₃)`. Inside the cloud the wave
`Ψ = √n e^{iS}` of the scaling solution satisfies
`iħ ∂ₜΨ = -(ħ²/2m) ΔΨ + g|Ψ|²Ψ + (ħ²/2m) (Δ√n) e^{iS}`,
the Gross-Pitaevskii equation without a trap, plus one term. `A₂ i` and `D₂ i` are the second derivatives
of `√n` and of `Ψ` along axis `i`. The scaling solution is the approximation in which that last term is
left out.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.gross_pitaevskii_residual {T : PhyslibColdAtoms.HarmonicTrap 3}
  {g μ : ℝ} {b v : ℝ → Fin 3 → ℝ} (hg : 0 < g) (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  {Θ : ℝ → ℝ} (hΘ : ∀ (t : ℝ), HasDerivAt Θ (μ / (↑Constants.ℏ * ∏ j, b t j)) t) {x : Fin 3 → ℝ}
  {t : ℝ} (hx : PhyslibColdAtoms.TimeOfFlight.Inside T μ b x t) :
  ∃ A₁ A₂ D₁ D₂ Dt,
    (∀ (i : Fin 3),
        ∀ᶠ (y : ℝ) in nhds (x i),
          HasDerivAt
            (fun y =>
              √(PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b (Function.update x i y) t))
            (A₁ i y) y) ∧
      (∀ (i : Fin 3), HasDerivAt (A₁ i) (A₂ i) (x i)) ∧
        (∀ (i : Fin 3),
            ∀ᶠ (y : ℝ) in nhds (x i),
              HasDerivAt
                (fun y =>
                  PhyslibColdAtoms.TimeOfFlight.expandingWave T g μ b v Θ (Function.update x i y) t)
                (D₁ i y) y) ∧
          (∀ (i : Fin 3), HasDerivAt (D₁ i) (D₂ i) (x i)) ∧
            HasDerivAt (fun t => PhyslibColdAtoms.TimeOfFlight.expandingWave T g μ b v Θ x t) Dt t ∧
              Complex.I * ↑↑Constants.ℏ * Dt =
                -(↑↑Constants.ℏ ^ 2 / (2 * ↑T.m)) * ∑ i, D₂ i +
                    ↑g * ↑(‖PhyslibColdAtoms.TimeOfFlight.expandingWave T g μ b v Θ x t‖ ^ 2) *
                      PhyslibColdAtoms.TimeOfFlight.expandingWave T g μ b v Θ x t +
                  (↑↑Constants.ℏ ^ 2 / (2 * ↑T.m) * ∑ i, ↑(A₂ i)) *
                    Complex.exp
                      (Complex.I * ↑(PhyslibColdAtoms.TimeOfFlight.expandingPhase T b v Θ x t))
```

Hypotheses:

- `hg : 0 < g`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hΘ : ∀ (t : ℝ), HasDerivAt Θ (μ / (↑Constants.ℏ * ∏ j, b t j)) t`
- `hx : PhyslibColdAtoms.TimeOfFlight.Inside T μ b x t`

## D. The whole cloud

### `PhyslibColdAtoms.TimeOfFlight.atoms_expanding`

The number of atoms stays the same.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.atoms_expanding {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) (t : ℝ) :
  ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t =
    ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`

### `PhyslibColdAtoms.TimeOfFlight.axis_energy`

In the trap the potential energy is shared equally by the three axes: `½ m ωᵢ² ∫ xᵢ² n = μN/7`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.axis_energy {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) (i : Fin 3) :
  T.m / 2 * T.ω i ^ 2 * ∫ (x : Fin 3 → ℝ), x i ^ 2 * PhyslibColdAtoms.ThomasFermi.density T g μ x =
    μ / 7 * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.TimeOfFlight.kinetic_energy`

**The kinetic energy of the expansion**, `∑ ∫ ½ m uᵢ² n = (2/7) μN (1 - 1/(b₁b₂b₃))`. It comes from the
interaction energy, which was `(2/7) μN` in the trap.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.kinetic_energy {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) (t : ℝ) :
  ∑ i,
      ∫ (x : Fin 3 → ℝ),
        T.m / 2 * PhyslibColdAtoms.TimeOfFlight.flow b v x t i ^ 2 *
          PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t =
    (2 / 7 * μ * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) *
      (1 - 1 / ∏ j, b t j)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`

### `PhyslibColdAtoms.TimeOfFlight.tendsto_kinetic_energy`

**In the end all of the interaction energy is motion.**

```lean
theorem PhyslibColdAtoms.TimeOfFlight.tendsto_kinetic_energy {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) :
  Filter.Tendsto
    (fun t =>
      ∑ i,
        ∫ (x : Fin 3 → ℝ),
          T.m / 2 * PhyslibColdAtoms.TimeOfFlight.flow b v x t i ^ 2 *
            PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t)
    Filter.atTop
    (nhds (g / 2 * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x ^ 2))
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`

### `PhyslibColdAtoms.TimeOfFlight.condensate_inversion`

**The aspect ratio of a released condensate inverts.** Let the trap be tighter along `i` than along
`j`. The half length `Rᵢbᵢ` along `i` is the smaller one until a time `t₁ > 0` and the larger one at every
later time. This needs no assumption on how elongated the trap is.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.condensate_inversion {T : PhyslibColdAtoms.HarmonicTrap 3} {μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (hμ : 0 < μ) (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  {i j : Fin 3} (hij : T.ω j < T.ω i) :
  ∃ t₁,
    0 < t₁ ∧
      (∀ t ∈ Set.Ico 0 t₁,
          PhyslibColdAtoms.ThomasFermi.radius T μ i * b t i <
            PhyslibColdAtoms.ThomasFermi.radius T μ j * b t j) ∧
        ∀ (t : ℝ),
          t₁ < t →
            PhyslibColdAtoms.ThomasFermi.radius T μ j * b t j <
              PhyslibColdAtoms.ThomasFermi.radius T μ i * b t i
```

Hypotheses:

- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hij : T.ω j < T.ω i`

### `PhyslibColdAtoms.TimeOfFlight.condensate_final_ratio`

The ratio of the half lengths tends to a limit above one, while that of a thermal cloud tends to one
(`tendsto_thermal_ratio`).

```lean
theorem PhyslibColdAtoms.TimeOfFlight.condensate_final_ratio {T : PhyslibColdAtoms.HarmonicTrap 3} {μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (hμ : 0 < μ) (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  {i j : Fin 3} (hij : T.ω j < T.ω i) :
  ∃ r,
    1 < r ∧
      Filter.Tendsto
        (fun t =>
          PhyslibColdAtoms.ThomasFermi.radius T μ i * b t i /
            (PhyslibColdAtoms.ThomasFermi.radius T μ j * b t j))
        Filter.atTop (nhds r)
```

Hypotheses:

- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hij : T.ω j < T.ω i`
