# What the quantum pressure does to a released condensate

Module `PhyslibColdAtoms.TimeOfFlight.QuantumPressure`, source [`PhyslibColdAtoms/TimeOfFlight/QuantumPressure.lean`](../../../PhyslibColdAtoms/TimeOfFlight/QuantumPressure.lean).

## Overview

`TimeOfFlight/CondensateExpansion` drops the quantum pressure and finds a cloud that only changes its
scale. Here it is kept. Let `φ` be a state of lowest Gross-Pitaevskii energy in the trap, and `ψ` the
solution of the Gross-Pitaevskii equation without a trap that starts from `φ`. Let `η` be the energy of
`φ` above the Thomas-Fermi energy `𝓔_TF`; `Condensate/ThomasFermiError` bounds it. Then, at every time
`t ≥ 0` after the release:

* `density_error_released` : `½g ∫ (|ψ|² - n)² ≤ η/G²`, with `n` the density of the scaling solution and
  `G = 1 + (ω_min/ω_max)² (b_W - 1)`, `W` the tightest axis.
* `meanSquare_released` : along each axis the mean square of the position differs from that of the scaling
  solution by a fraction of at most `(2 + √5 L)² η/𝓔_TF`. Here `L` grows with the time but stays below
  `√6 (π/2) ω_max/ω_min`. **So the bound holds for all times at once.**
* `aspectRatio_released` : the same for the aspect ratio, taken as the ratio of the mean squares.
* `tendsto_meanSquare`, `aspectRatio_inverts` : as `N a/a_ho → ∞` in a fixed trap, the scaling solution
  becomes exact for the mean squares, uniformly in time, and **the aspect ratio inverts with the quantum
  pressure included**.

## How

In coordinates that expand with the scaling solution the kinetic energy and the energy above the
Thomas-Fermi value are both positive, and their sum can only fall. This bounds the density. The mean
squares obey exact equations (`TimeOfFlight/Virial`), driven by those same energies
(`TimeOfFlight/MomentEquations`). Nothing is estimated point by point, so the edge of the cloud, where
the quantum pressure of the scaling solution is infinite, needs no special treatment.

## What is assumed

That the minimiser `φ` exists, and that the solution `ψ` exists with the smoothness and fall-off of
`GrossPitaevskii.IsGPSolution`. The Gross-Pitaevskii equation itself is the starting point. The numbers
in the bounds are not optimal. The density bound does not improve on the spreading of the cloud: relative
to `½g ∫ n²` it is of the order `(η/𝓔_TF) b₁b₂b₃/G²`, which grows with time.

## A. The expanding cloud as a cloud at rest in a weaker trap

### `PhyslibColdAtoms.TimeOfFlight.movingTrap`

The trap with the frequencies `ωᵢ/(bᵢ √(b₁b₂b₃))`. The expanding cloud has the shape of the
Thomas-Fermi cloud in it, with the chemical potential `μ/(b₁b₂b₃)`.

```lean
def PhyslibColdAtoms.TimeOfFlight.movingTrap (T : PhyslibColdAtoms.HarmonicTrap 3) {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) (t : ℝ) : PhyslibColdAtoms.HarmonicTrap 3
```

Definition:

```lean
noncomputable def movingTrap (h : IsScaling T.ω b v) (t : ℝ) : HarmonicTrap 3 where
  m := T.m
  ω := fun i => T.ω i / (b t i * √(∏ j, b t j))
  hm := T.hm
  hω := fun i => div_pos (T.hω i) (mul_pos (h.pos t i) (Real.sqrt_pos.2 (h.volume_pos t)))
```

### `PhyslibColdAtoms.TimeOfFlight.movingTrap_sq`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.movingTrap_sq {T : PhyslibColdAtoms.HarmonicTrap 3}
  {b v : ℝ → Fin 3 → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) (t : ℝ) (i : Fin 3) :
  (PhyslibColdAtoms.TimeOfFlight.movingTrap T h t).ω i ^ 2 = T.ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j)
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`

### `PhyslibColdAtoms.TimeOfFlight.potential_movingTrap`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.potential_movingTrap {T : PhyslibColdAtoms.HarmonicTrap 3}
  {b v : ℝ → Fin 3 → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) (t : ℝ)
  (x : Fin 3 → ℝ) :
  PhyslibColdAtoms.ThomasFermi.potential (PhyslibColdAtoms.TimeOfFlight.movingTrap T h t) x =
    (PhyslibColdAtoms.ThomasFermi.potential T fun i => x i / b t i) / ∏ j, b t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`

### `PhyslibColdAtoms.TimeOfFlight.density_movingTrap`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.density_movingTrap {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) (t : ℝ)
  (x : Fin 3 → ℝ) :
  PhyslibColdAtoms.ThomasFermi.density (PhyslibColdAtoms.TimeOfFlight.movingTrap T h t) g
      (μ / ∏ j, b t j) x =
    PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`

## B. The averages of the true cloud

### `PhyslibColdAtoms.TimeOfFlight.meanSquare_thomasFermi`

The mean square of the Thomas-Fermi cloud along axis `i`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.meanSquare_thomasFermi {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) (i : Fin 3) :
  0 < ∫ (x : Fin 3 → ℝ), x i ^ 2 * PhyslibColdAtoms.ThomasFermi.density T g μ x
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.TimeOfFlight.meanSquare_expanding`

And that of the expanding cloud.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.meanSquare_expanding {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) (t : ℝ) (i : Fin 3) :
  ∫ (x : Fin 3 → ℝ), x i ^ 2 * PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t =
    b t i ^ 2 * ∫ (x : Fin 3 → ℝ), x i ^ 2 * PhyslibColdAtoms.ThomasFermi.density T g μ x
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`

### `PhyslibColdAtoms.TimeOfFlight.isWave_solution`

At each time the solution is a wave of finite energy, also with respect to any harmonic trap.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.isWave_solution {T : PhyslibColdAtoms.HarmonicTrap 3} {g : ℝ}
  {ψ : ℝ → (Fin 3 → ℝ) → ℂ}
  (hψ : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution T.m g (fun x => 0) ψ)
  (T' : PhyslibColdAtoms.HarmonicTrap 3) (t : ℝ) :
  PhyslibColdAtoms.ThomasFermi.IsWave T' (∫ (x : Fin 3 → ℝ), ‖ψ 0 x‖ ^ 2) (ψ t)
```

Hypotheses:

- `hψ : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution T.m g (fun x => 0) ψ`

### `PhyslibColdAtoms.TimeOfFlight.density_le_relPotential`

**The density against the scaling solution**: trap and interaction energy in the moving frame are
above the Thomas-Fermi value by at least `½g ∫ (|ψ|² - n)²`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.density_le_relPotential {T : PhyslibColdAtoms.HarmonicTrap 3}
  {g μ : ℝ} {b v : ℝ → Fin 3 → ℝ} {ψ : ℝ → (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  (hψ : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution T.m g (fun x => 0) ψ)
  (h0 :
    PhyslibColdAtoms.ThomasFermi.IsWave T
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) (ψ 0))
  (t : ℝ) :
  g / 2 *
      ∫ (x : Fin 3 → ℝ),
        (‖ψ t x‖ ^ 2 - PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t) ^ 2 ≤
    PhyslibColdAtoms.TimeOfFlight.relPotential T.ω b T.m
      (μ / 7 * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x)
      (fun t => PhyslibColdAtoms.GrossPitaevskii.meanSquare (ψ t))
      (fun t => PhyslibColdAtoms.GrossPitaevskii.interaction g (ψ t)) t
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hψ : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution T.m g (fun x => 0) ψ`
- `h0 : PhyslibColdAtoms.ThomasFermi.IsWave T (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) (ψ 0)`

### `PhyslibColdAtoms.TimeOfFlight.moments`

**The averages of the released cloud** obey the moment equations.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.moments {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} {ψ : ℝ → (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  (hψ : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution T.m g (fun x => 0) ψ)
  (h0 :
    PhyslibColdAtoms.ThomasFermi.IsWave T
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) (ψ 0)) :
  PhyslibColdAtoms.TimeOfFlight.Moments T.ω b v T.m
    (μ / 7 * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x)
    (PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (fun x => 0) (ψ 0))
    (fun t => PhyslibColdAtoms.GrossPitaevskii.meanSquare (ψ t))
    (fun t => PhyslibColdAtoms.GrossPitaevskii.outflow T.m (ψ t))
    (fun t => PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m (ψ t)) fun t =>
    PhyslibColdAtoms.GrossPitaevskii.interaction g (ψ t)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hψ : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution T.m g (fun x => 0) ψ`
- `h0 : PhyslibColdAtoms.ThomasFermi.IsWave T (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) (ψ 0)`

### `PhyslibColdAtoms.TimeOfFlight.excess_zero`

At the start the excess is the energy above the Thomas-Fermi energy.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.excess_zero {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} {ψ : ℝ → (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  (h0 :
    PhyslibColdAtoms.ThomasFermi.IsWave T
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) (ψ 0)) :
  PhyslibColdAtoms.TimeOfFlight.excess T.ω b v T.m
      (μ / 7 * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x)
      (fun t => PhyslibColdAtoms.GrossPitaevskii.meanSquare (ψ t))
      (fun t => PhyslibColdAtoms.GrossPitaevskii.outflow T.m (ψ t))
      (fun t => PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m (ψ t))
      (fun t => PhyslibColdAtoms.GrossPitaevskii.interaction g (ψ t)) 0 =
    PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) (ψ 0) -
      PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `h0 : PhyslibColdAtoms.ThomasFermi.IsWave T (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) (ψ 0)`

## C. The bounds, for any wave at the start

### `PhyslibColdAtoms.TimeOfFlight.density_error_released`

**The density stays close to the scaling solution**, for any wave at the start:
`½g ∫ (|ψ|² - n)² ≤ η/G²`, with `η` the energy above the Thomas-Fermi energy when the trap is switched
off.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.density_error_released {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} {ψ : ℝ → (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  (hψ : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution T.m g (fun x => 0) ψ)
  (h0 :
    PhyslibColdAtoms.ThomasFermi.IsWave T
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) (ψ 0))
  {i₀ j₀ : Fin 3} (hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀) (hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j) {t : ℝ}
  (ht : 0 ≤ t) :
  g / 2 *
      ∫ (x : Fin 3 → ℝ),
        (‖ψ t x‖ ^ 2 - PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t) ^ 2 ≤
    (PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) (ψ 0) -
        PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ)) /
      (1 + (T.ω j₀ / T.ω i₀) ^ 2 * (b t i₀ - 1)) ^ 2
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hψ : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution T.m g (fun x => 0) ψ`
- `h0 : PhyslibColdAtoms.ThomasFermi.IsWave T (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) (ψ 0)`
- `hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀`
- `hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j`
- `ht : 0 ≤ t`

## D. A condensate released from its ground state

### `PhyslibColdAtoms.TimeOfFlight.IsRelease`

`ψ` is the flight of a condensate of as many atoms as the Thomas-Fermi cloud with chemical potential
`μ`: it starts from a state of lowest energy in the trap `T` and follows the Gross-Pitaevskii equation
without a trap. That there is such a `ψ` is not proved here.

```lean
structure PhyslibColdAtoms.TimeOfFlight.IsRelease (T : PhyslibColdAtoms.HarmonicTrap 3) (g μ : ℝ)
  (ψ : ℝ → (Fin 3 → ℝ) → ℂ) : Prop
```

Definition:

```lean
structure IsRelease (T : HarmonicTrap 3) (g μ : ℝ) (ψ : ℝ → (Fin 3 → ℝ) → ℂ) : Prop where
  wave : IsWave T (∫ x, density T g μ x) (ψ 0)
  lowest : IsMinimiser T.m g (potential T) (ψ 0)
  flight : IsGPSolution T.m g (fun _ => 0) ψ
```

### `PhyslibColdAtoms.TimeOfFlight.releaseError`

The relative error `(2 + √5 L)² (𝓔/𝓔_TF - 1)` of the mean squares, with `𝓔` the lowest
Gross-Pitaevskii energy.

```lean
def PhyslibColdAtoms.TimeOfFlight.releaseError (T : PhyslibColdAtoms.HarmonicTrap 3) (g μ L : ℝ) : ℝ
```

Definition:

```lean
noncomputable def releaseError (T : HarmonicTrap 3) (g μ L : ℝ) : ℝ :=
  (2 + √5 * L) ^ 2 * (gpGround T g (∫ x, density T g μ x) / energy T g (density T g μ) - 1)
```

### `PhyslibColdAtoms.TimeOfFlight.releaseError_nonneg`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.releaseError_nonneg {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) (L : ℝ) : 0 ≤ PhyslibColdAtoms.TimeOfFlight.releaseError T g μ L
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.TimeOfFlight.releaseError_mono`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.releaseError_mono {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) {L L' : ℝ} (h0 : 0 ≤ L) (h : L ≤ L') :
  PhyslibColdAtoms.TimeOfFlight.releaseError T g μ L ≤
    PhyslibColdAtoms.TimeOfFlight.releaseError T g μ L'
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h0 : 0 ≤ L`
- `h : L ≤ L'`

### `PhyslibColdAtoms.TimeOfFlight.meanSquare_released`

**The size of the released condensate, quantum pressure included.** At every time `t ≥ 0` and along
every axis the mean square of the position is that of the scaling solution, up to the fraction
`(2 + √5 L)² (𝓔/𝓔_TF - 1)` with `L = √6 (ω_max/ω_min) arctan((ω_min/ω_max) √(b_W - 1))`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.meanSquare_released {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} {ψ : ℝ → (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  (hψ : PhyslibColdAtoms.TimeOfFlight.IsRelease T g μ ψ) {i₀ j₀ : Fin 3}
  (hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀) (hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j) {t : ℝ} (ht : 0 ≤ t)
  (i : Fin 3) :
  |((∫ (x : Fin 3 → ℝ), x i ^ 2 * ‖ψ t x‖ ^ 2) /
          ∫ (x : Fin 3 → ℝ), x i ^ 2 * PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t) -
        1| ≤
    PhyslibColdAtoms.TimeOfFlight.releaseError T g μ
      (PhyslibColdAtoms.TimeOfFlight.expansionLength (T.ω j₀ / T.ω i₀) (fun t => b t i₀) t)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hψ : PhyslibColdAtoms.TimeOfFlight.IsRelease T g μ ψ`
- `hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀`
- `hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.meanSquare_released_uniform`

**One bound for all times**, with `L = √6 (π/2) ω_max/ω_min`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.meanSquare_released_uniform {T : PhyslibColdAtoms.HarmonicTrap 3}
  {g μ : ℝ} {b v : ℝ → Fin 3 → ℝ} {ψ : ℝ → (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  (hψ : PhyslibColdAtoms.TimeOfFlight.IsRelease T g μ ψ) {i₀ j₀ : Fin 3}
  (hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀) (hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j) {t : ℝ} (ht : 0 ≤ t)
  (i : Fin 3) :
  |((∫ (x : Fin 3 → ℝ), x i ^ 2 * ‖ψ t x‖ ^ 2) /
          ∫ (x : Fin 3 → ℝ), x i ^ 2 * PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t) -
        1| ≤
    PhyslibColdAtoms.TimeOfFlight.releaseError T g μ (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2))
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hψ : PhyslibColdAtoms.TimeOfFlight.IsRelease T g μ ψ`
- `hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀`
- `hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.meanSquare_released_early`

**One bound for all traps**, with `L = √6 √(b_W - 1)`, for flights that are not too long.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.meanSquare_released_early {T : PhyslibColdAtoms.HarmonicTrap 3}
  {g μ : ℝ} {b v : ℝ → Fin 3 → ℝ} {ψ : ℝ → (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  (hψ : PhyslibColdAtoms.TimeOfFlight.IsRelease T g μ ψ) {i₀ j₀ : Fin 3}
  (hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀) (hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j) {t : ℝ} (ht : 0 ≤ t)
  (i : Fin 3) :
  |((∫ (x : Fin 3 → ℝ), x i ^ 2 * ‖ψ t x‖ ^ 2) /
          ∫ (x : Fin 3 → ℝ), x i ^ 2 * PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t) -
        1| ≤
    PhyslibColdAtoms.TimeOfFlight.releaseError T g μ (√6 * √(b t i₀ - 1))
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hψ : PhyslibColdAtoms.TimeOfFlight.IsRelease T g μ ψ`
- `hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀`
- `hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.ratio_expanding`

The scaling solution has the mean squares `(2μ/7m) (bᵢ/ωᵢ)²` per atom.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.ratio_expanding {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) (t : ℝ) (i j : Fin 3) :
  (∫ (x : Fin 3 → ℝ), x i ^ 2 * PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t) /
      ∫ (x : Fin 3 → ℝ), x j ^ 2 * PhyslibColdAtoms.TimeOfFlight.expandingDensity T g μ b x t =
    (b t i / T.ω i / (b t j / T.ω j)) ^ 2
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`

### `PhyslibColdAtoms.TimeOfFlight.aspectRatio_released`

**The aspect ratio, quantum pressure included.** While the error `e` is below one, the ratio of the
mean squares along two axes is that of the scaling solution, `((bᵢ/ωᵢ)/(bⱼ/ωⱼ))²`, up to a factor
between `(1 - e)/(1 + e)` and `(1 + e)/(1 - e)`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.aspectRatio_released {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {b v : ℝ → Fin 3 → ℝ} {ψ : ℝ → (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v)
  (hψ : PhyslibColdAtoms.TimeOfFlight.IsRelease T g μ ψ) {i₀ j₀ : Fin 3}
  (hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀) (hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j) {t : ℝ} (ht : 0 ≤ t)
  (i j : Fin 3)
  (he :
    PhyslibColdAtoms.TimeOfFlight.releaseError T g μ (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2)) < 1) :
  have e :=
    PhyslibColdAtoms.TimeOfFlight.releaseError T g μ (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2));
  have R := (b t i / T.ω i / (b t j / T.ω j)) ^ 2;
  (1 - e) / (1 + e) * R ≤
      (∫ (x : Fin 3 → ℝ), x i ^ 2 * ‖ψ t x‖ ^ 2) / ∫ (x : Fin 3 → ℝ), x j ^ 2 * ‖ψ t x‖ ^ 2 ∧
    (∫ (x : Fin 3 → ℝ), x i ^ 2 * ‖ψ t x‖ ^ 2) / ∫ (x : Fin 3 → ℝ), x j ^ 2 * ‖ψ t x‖ ^ 2 ≤
      (1 + e) / (1 - e) * R
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hψ : PhyslibColdAtoms.TimeOfFlight.IsRelease T g μ ψ`
- `hi : ∀ (j : Fin 3), T.ω j ≤ T.ω i₀`
- `hj : ∀ (j : Fin 3), T.ω j₀ ≤ T.ω j`
- `ht : 0 ≤ t`
- `he : PhyslibColdAtoms.TimeOfFlight.releaseError T g μ (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2)) < 1`

## E. Many atoms

### `PhyslibColdAtoms.TimeOfFlight.releaseErrorOf`

The error for `N` atoms with scattering length `a`, over all times and axes.

```lean
def PhyslibColdAtoms.TimeOfFlight.releaseErrorOf (T : PhyslibColdAtoms.HarmonicTrap 3) (i₀ j₀ : Fin 3)
  (a N : ℝ) : ℝ
```

Definition:

```lean
noncomputable def releaseErrorOf (i₀ j₀ : Fin 3) (a N : ℝ) : ℝ :=
  releaseError T (coupling T a) (chemPot T a N) (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2))
```

### `PhyslibColdAtoms.TimeOfFlight.tendsto_releaseError`

**The error vanishes for many atoms**, `N a/a_ho → ∞` in a fixed trap.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.tendsto_releaseError.{u_1} {T : PhyslibColdAtoms.HarmonicTrap 3}
  {ι : Type u_1} {l : Filter ι} {N a : ι → ℝ} (hN : ∀ (i : ι), 0 < N i) (ha : ∀ (i : ι), 0 < a i)
  (hl :
    Filter.Tendsto (fun i => N i * a i / PhyslibColdAtoms.ThomasFermi.oscLength T) l Filter.atTop)
  (i₀ j₀ : Fin 3) :
  Filter.Tendsto (fun i => PhyslibColdAtoms.TimeOfFlight.releaseErrorOf T i₀ j₀ (a i) (N i)) l
    (nhds 0)
```

Hypotheses:

- `hN : ∀ (i : ι), 0 < N i`
- `ha : ∀ (i : ι), 0 < a i`
- `hl : Filter.Tendsto (fun i => N i * a i / PhyslibColdAtoms.ThomasFermi.oscLength T) l Filter.atTop`

### `PhyslibColdAtoms.TimeOfFlight.tendsto_meanSquare`

**The scaling solution becomes exact for the size of the cloud, uniformly in time.** Take
condensates with `N a/a_ho → ∞` in a fixed trap, and any `ε > 0`. From some point on, every release has
at all times and along all axes a mean square within the fraction `ε` of the scaling solution.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.tendsto_meanSquare.{u_1} {T : PhyslibColdAtoms.HarmonicTrap 3}
  {b v : ℝ → Fin 3 → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) {ι : Type u_1}
  {l : Filter ι} {N a : ι → ℝ} (hN : ∀ (i : ι), 0 < N i) (ha : ∀ (i : ι), 0 < a i)
  (hl :
    Filter.Tendsto (fun i => N i * a i / PhyslibColdAtoms.ThomasFermi.oscLength T) l Filter.atTop)
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ι) in l,
    ∀ (ψ : ℝ → (Fin 3 → ℝ) → ℂ),
      PhyslibColdAtoms.TimeOfFlight.IsRelease T (PhyslibColdAtoms.ThomasFermi.coupling T (a n))
          (PhyslibColdAtoms.ThomasFermi.chemPot T (a n) (N n)) ψ →
        ∀ (t : ℝ),
          0 ≤ t →
            ∀ (i : Fin 3),
              |((∫ (x : Fin 3 → ℝ), x i ^ 2 * ‖ψ t x‖ ^ 2) /
                      ∫ (x : Fin 3 → ℝ),
                        x i ^ 2 *
                          PhyslibColdAtoms.TimeOfFlight.expandingDensity T
                            (PhyslibColdAtoms.ThomasFermi.coupling T (a n))
                            (PhyslibColdAtoms.ThomasFermi.chemPot T (a n) (N n)) b x t) -
                    1| <
                ε
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hN : ∀ (i : ι), 0 < N i`
- `ha : ∀ (i : ι), 0 < a i`
- `hl : Filter.Tendsto (fun i => N i * a i / PhyslibColdAtoms.ThomasFermi.oscLength T) l Filter.atTop`
- `hε : 0 < ε`

### `PhyslibColdAtoms.TimeOfFlight.aspectRatio_inverts`

**The aspect ratio inverts, quantum pressure included.** Let the trap be tighter along `i` than along
`j`. There are times `s < t₂` such that for `N a/a_ho` large enough every released condensate is shorter
along `i` until `s` and longer along `i` at all times after `t₂`, measured by the mean square. The times
depend only on the trap.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.aspectRatio_inverts.{u_1} {T : PhyslibColdAtoms.HarmonicTrap 3}
  {b v : ℝ → Fin 3 → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v) {ι : Type u_1}
  {l : Filter ι} {N a : ι → ℝ} (hN : ∀ (i : ι), 0 < N i) (ha : ∀ (i : ι), 0 < a i)
  (hl :
    Filter.Tendsto (fun i => N i * a i / PhyslibColdAtoms.ThomasFermi.oscLength T) l Filter.atTop)
  {i j : Fin 3} (hij : T.ω j < T.ω i) :
  ∃ s t₂,
    0 < s ∧
      s < t₂ ∧
        ∀ᶠ (n : ι) in l,
          ∀ (ψ : ℝ → (Fin 3 → ℝ) → ℂ),
            PhyslibColdAtoms.TimeOfFlight.IsRelease T
                (PhyslibColdAtoms.ThomasFermi.coupling T (a n))
                (PhyslibColdAtoms.ThomasFermi.chemPot T (a n) (N n)) ψ →
              (∀ t ∈ Set.Icc 0 s,
                  ∫ (x : Fin 3 → ℝ), x i ^ 2 * ‖ψ t x‖ ^ 2 <
                    ∫ (x : Fin 3 → ℝ), x j ^ 2 * ‖ψ t x‖ ^ 2) ∧
                ∀ (t : ℝ),
                  t₂ ≤ t →
                    ∫ (x : Fin 3 → ℝ), x j ^ 2 * ‖ψ t x‖ ^ 2 <
                      ∫ (x : Fin 3 → ℝ), x i ^ 2 * ‖ψ t x‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling T.ω b v`
- `hN : ∀ (i : ι), 0 < N i`
- `ha : ∀ (i : ι), 0 < a i`
- `hl : Filter.Tendsto (fun i => N i * a i / PhyslibColdAtoms.ThomasFermi.oscLength T) l Filter.atTop`
- `hij : T.ω j < T.ω i`
