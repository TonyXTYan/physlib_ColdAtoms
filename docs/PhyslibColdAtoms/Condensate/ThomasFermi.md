# Thomas-Fermi profile of a trapped condensate

Module `PhyslibColdAtoms.Condensate.ThomasFermi`, source [`PhyslibColdAtoms/Condensate/ThomasFermi.lean`](../../../PhyslibColdAtoms/Condensate/ThomasFermi.lean).

## Overview

A condensate at rest has the Gross-Pitaevskii energy. For many atoms with repulsion `g > 0` the
kinetic term is small, and dropping it leaves `𝓔[n] = ∫ (V n + ½ g n²)` for the density `n ≥ 0`.
The functional without the kinetic term is the starting point of this file, for the anisotropic trap
`V = ½ m ∑ ωᵢ² xᵢ²` in space. The error made by dropping the kinetic term is bounded in
`PhyslibColdAtoms.Condensate.ThomasFermiError`.

## Key results

* `density` : `n(x) = max 0 (μ - V(x)) / g`, with `V + g n = μ` inside the cloud
  (`potential_add_density`) and edge at `radius i = √(2μ/m)/ωᵢ` along axis `i`.
* `energy_ge` : this density has the lowest energy among all with the same number of atoms, and any
  other pays at least `½ g ∫ (n - n_TF)²`; `ae_eq_of_energy_le` : so it is the only minimiser.
* `integral_density` : `N = (8π/15) (μ/g) R₁R₂R₃`.
* `chemicalPotential_eq` : with `g = 4πħ²a/m`, `μ = (ħω̄/2) (15 N a / a_ho)^{2/5}`.
* `energy_density` : `𝓔 = (5/7) μ N`, of which `3/7` is trap energy and `2/7` interaction.

## A. Integrals of functions of an ellipsoidal radius

### `PhyslibColdAtoms.ThomasFermi.radiusSq`

`ρ² = ∑ (xᵢ/Rᵢ)²`.

```lean
def PhyslibColdAtoms.ThomasFermi.radiusSq (R x : Fin 3 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def radiusSq (R x : Fin 3 → ℝ) : ℝ := ∑ i, (x i / R i) ^ 2
```

### `PhyslibColdAtoms.ThomasFermi.radiusSq_nonneg`

```lean
theorem PhyslibColdAtoms.ThomasFermi.radiusSq_nonneg (R x : Fin 3 → ℝ) :
  0 ≤ PhyslibColdAtoms.ThomasFermi.radiusSq R x
```

### `PhyslibColdAtoms.ThomasFermi.integral_ellipsoid`

A function of `ρ` integrates over space to `4π R₁R₂R₃ ∫₀^∞ ρ² F(ρ) dρ`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.integral_ellipsoid {R : Fin 3 → ℝ} (hR : ∀ (i : Fin 3), 0 < R i)
  (F : ℝ → ℝ) :
  ∫ (x : Fin 3 → ℝ), F √(PhyslibColdAtoms.ThomasFermi.radiusSq R x) =
    4 * Real.pi * (R 0 * R 1 * R 2) * ∫ (r : ℝ) in Set.Ioi 0, r ^ 2 * F r
```

Hypotheses:

- `hR : ∀ (i : Fin 3), 0 < R i`

### `PhyslibColdAtoms.ThomasFermi.integral_Ioi_eq`

Radial integrals that stop at `ρ = 1`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.integral_Ioi_eq {p q : ℝ → ℝ} (h1 : ∀ (r : ℝ), 1 < r → p r = 0)
  (h2 : ∀ (r : ℝ), 0 < r → r ≤ 1 → p r = q r) : ∫ (r : ℝ) in Set.Ioi 0, p r = ∫ (r : ℝ) in 0..1, q r
```

Hypotheses:

- `h1 : ∀ (r : ℝ), 1 < r → p r = 0`
- `h2 : ∀ (r : ℝ), 0 < r → r ≤ 1 → p r = q r`

## B. The profile

### `PhyslibColdAtoms.ThomasFermi.potential`

The trap potential `V = ½ m ∑ ωᵢ² xᵢ²`.

```lean
def PhyslibColdAtoms.ThomasFermi.potential (T : PhyslibColdAtoms.HarmonicTrap 3) (x : Fin 3 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def potential (x : Fin 3 → ℝ) : ℝ := T.m / 2 * ∑ i, T.ω i ^ 2 * x i ^ 2
```

### `PhyslibColdAtoms.ThomasFermi.density`

The Thomas-Fermi density `max 0 (μ - V) / g`.

```lean
def PhyslibColdAtoms.ThomasFermi.density (T : PhyslibColdAtoms.HarmonicTrap 3) (g μ : ℝ)
  (x : Fin 3 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def density (x : Fin 3 → ℝ) : ℝ := max 0 (μ - potential T x) / g
```

### `PhyslibColdAtoms.ThomasFermi.radius`

Half length of the cloud along axis `i`, `Rᵢ = √(2μ/m) / ωᵢ`.

```lean
def PhyslibColdAtoms.ThomasFermi.radius (T : PhyslibColdAtoms.HarmonicTrap 3) (μ : ℝ) (i : Fin 3) : ℝ
```

Definition:

```lean
noncomputable def radius (i : Fin 3) : ℝ := √(2 * μ / T.m) / T.ω i
```

### `PhyslibColdAtoms.ThomasFermi.potential_nonneg`

```lean
theorem PhyslibColdAtoms.ThomasFermi.potential_nonneg (T : PhyslibColdAtoms.HarmonicTrap 3)
  (x : Fin 3 → ℝ) : 0 ≤ PhyslibColdAtoms.ThomasFermi.potential T x
```

### `PhyslibColdAtoms.ThomasFermi.density_nonneg`

```lean
theorem PhyslibColdAtoms.ThomasFermi.density_nonneg (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  (hg : 0 < g) (x : Fin 3 → ℝ) : 0 ≤ PhyslibColdAtoms.ThomasFermi.density T g μ x
```

Hypotheses:

- `hg : 0 < g`

### `PhyslibColdAtoms.ThomasFermi.potential_add_density`

**Local balance**: inside the cloud trap and interaction energy add up to `μ`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.potential_add_density (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  (hg : 0 < g) {x : Fin 3 → ℝ} (hx : PhyslibColdAtoms.ThomasFermi.potential T x ≤ μ) :
  PhyslibColdAtoms.ThomasFermi.potential T x + g * PhyslibColdAtoms.ThomasFermi.density T g μ x = μ
```

Hypotheses:

- `hg : 0 < g`
- `hx : PhyslibColdAtoms.ThomasFermi.potential T x ≤ μ`

### `PhyslibColdAtoms.ThomasFermi.density_eq_zero`

Outside the surface `V = μ` there are no atoms.

```lean
theorem PhyslibColdAtoms.ThomasFermi.density_eq_zero (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  {x : Fin 3 → ℝ} (hx : μ ≤ PhyslibColdAtoms.ThomasFermi.potential T x) :
  PhyslibColdAtoms.ThomasFermi.density T g μ x = 0
```

Hypotheses:

- `hx : μ ≤ PhyslibColdAtoms.ThomasFermi.potential T x`

### `PhyslibColdAtoms.ThomasFermi.radius_pos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.radius_pos (T : PhyslibColdAtoms.HarmonicTrap 3) {μ : ℝ} (hμ : 0 < μ)
  (i : Fin 3) : 0 < PhyslibColdAtoms.ThomasFermi.radius T μ i
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.potential_eq`

`V = μ ρ²`, so the edge is the ellipsoid with half axes `Rᵢ`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.potential_eq (T : PhyslibColdAtoms.HarmonicTrap 3) {μ : ℝ} (hμ : 0 < μ)
  (x : Fin 3 → ℝ) :
  PhyslibColdAtoms.ThomasFermi.potential T x =
    μ * PhyslibColdAtoms.ThomasFermi.radiusSq (PhyslibColdAtoms.ThomasFermi.radius T μ) x
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.density_eq`

```lean
theorem PhyslibColdAtoms.ThomasFermi.density_eq (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ} (hμ : 0 < μ)
  (x : Fin 3 → ℝ) :
  PhyslibColdAtoms.ThomasFermi.density T g μ x =
    μ / g *
      max 0
        (1 -
          √(PhyslibColdAtoms.ThomasFermi.radiusSq (PhyslibColdAtoms.ThomasFermi.radius T μ) x) ^ 2)
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.integral_density`

**Number of atoms**: `N = (8π/15) (μ/g) R₁R₂R₃`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.integral_density (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  (hμ : 0 < μ) :
  ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x =
    8 * Real.pi / 15 * (μ / g) *
      (PhyslibColdAtoms.ThomasFermi.radius T μ 0 * PhyslibColdAtoms.ThomasFermi.radius T μ 1 *
        PhyslibColdAtoms.ThomasFermi.radius T μ 2)
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.integral_density_sq`

`∫ n² = (32π/105) (μ/g)² R₁R₂R₃`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.integral_density_sq (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  (hμ : 0 < μ) :
  ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x ^ 2 =
    32 * Real.pi / 105 * (μ / g) ^ 2 *
      (PhyslibColdAtoms.ThomasFermi.radius T μ 0 * PhyslibColdAtoms.ThomasFermi.radius T μ 1 *
        PhyslibColdAtoms.ThomasFermi.radius T μ 2)
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.integral_potential_mul_density`

`∫ V n = (8π/35) (μ²/g) R₁R₂R₃`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.integral_potential_mul_density (T : PhyslibColdAtoms.HarmonicTrap 3)
  {g μ : ℝ} (hμ : 0 < μ) :
  ∫ (x : Fin 3 → ℝ),
      PhyslibColdAtoms.ThomasFermi.potential T x * PhyslibColdAtoms.ThomasFermi.density T g μ x =
    8 * Real.pi / 35 * (μ ^ 2 / g) *
      (PhyslibColdAtoms.ThomasFermi.radius T μ 0 * PhyslibColdAtoms.ThomasFermi.radius T μ 1 *
        PhyslibColdAtoms.ThomasFermi.radius T μ 2)
```

Hypotheses:

- `hμ : 0 < μ`

## C. Energy

### `PhyslibColdAtoms.ThomasFermi.energy`

The energy without its kinetic term, `𝓔[n] = ∫ (V n + ½ g n²)`.

```lean
def PhyslibColdAtoms.ThomasFermi.energy (T : PhyslibColdAtoms.HarmonicTrap 3) (g : ℝ)
  (n : (Fin 3 → ℝ) → ℝ) : ℝ
```

Definition:

```lean
noncomputable def energy (g : ℝ) (n : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ x, (potential T x * n x + g / 2 * n x ^ 2)
```

### `PhyslibColdAtoms.ThomasFermi.integrable_density`

```lean
theorem PhyslibColdAtoms.ThomasFermi.integrable_density (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) :
  MeasureTheory.Integrable (PhyslibColdAtoms.ThomasFermi.density T g μ) MeasureTheory.volume
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.integrable_density_sq`

```lean
theorem PhyslibColdAtoms.ThomasFermi.integrable_density_sq (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) :
  MeasureTheory.Integrable (fun x => PhyslibColdAtoms.ThomasFermi.density T g μ x ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.integrable_potential_mul_density`

```lean
theorem PhyslibColdAtoms.ThomasFermi.integrable_potential_mul_density (T : PhyslibColdAtoms.HarmonicTrap 3)
  {g μ : ℝ} (hg : 0 < g) (hμ : 0 < μ) :
  MeasureTheory.Integrable
    (fun x =>
      PhyslibColdAtoms.ThomasFermi.potential T x * PhyslibColdAtoms.ThomasFermi.density T g μ x)
    MeasureTheory.volume
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.energy_density`

**Energy of the cloud**: `𝓔 = (5/7) μ N`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.energy_density (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) :
  PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ) =
    5 / 7 * μ * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.energy_parts`

Trap energy is `(3/7) μ N`, interaction energy `(2/7) μ N`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.energy_parts (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) :
  ∫ (x : Fin 3 → ℝ),
        PhyslibColdAtoms.ThomasFermi.potential T x * PhyslibColdAtoms.ThomasFermi.density T g μ x =
      3 / 7 * μ * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x ∧
    g / 2 * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x ^ 2 =
      2 / 7 * μ * ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.energy_ge`

**The Thomas-Fermi density has the lowest energy.** Let `n ≥ 0` hold the same number of atoms.
Then `𝓔[n] ≥ 𝓔[n_TF] + ½ g ∫ (n - n_TF)²`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.energy_ge (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ} (hg : 0 < g)
  (hμ : 0 < μ) {n : (Fin 3 → ℝ) → ℝ} (hn : ∀ (x : Fin 3 → ℝ), 0 ≤ n x)
  (h1 : MeasureTheory.Integrable n MeasureTheory.volume)
  (h2 : MeasureTheory.Integrable (fun x => n x ^ 2) MeasureTheory.volume)
  (hV :
    MeasureTheory.Integrable (fun x => PhyslibColdAtoms.ThomasFermi.potential T x * n x)
      MeasureTheory.volume)
  (hN : ∫ (x : Fin 3 → ℝ), n x = ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) :
  PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ) +
      g / 2 * ∫ (x : Fin 3 → ℝ), (n x - PhyslibColdAtoms.ThomasFermi.density T g μ x) ^ 2 ≤
    PhyslibColdAtoms.ThomasFermi.energy T g n
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `hn : ∀ (x : Fin 3 → ℝ), 0 ≤ n x`
- `h1 : MeasureTheory.Integrable n MeasureTheory.volume`
- `h2 : MeasureTheory.Integrable (fun x => n x ^ 2) MeasureTheory.volume`
- `hV : MeasureTheory.Integrable (fun x => PhyslibColdAtoms.ThomasFermi.potential T x * n x) MeasureTheory.volume`
- `hN : ∫ (x : Fin 3 → ℝ), n x = ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x`

### `PhyslibColdAtoms.ThomasFermi.ae_eq_of_energy_le`

**It is the only one**: a density with the same number of atoms and no more energy is the
Thomas-Fermi density almost everywhere.

```lean
theorem PhyslibColdAtoms.ThomasFermi.ae_eq_of_energy_le (T : PhyslibColdAtoms.HarmonicTrap 3) {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) {n : (Fin 3 → ℝ) → ℝ} (hn : ∀ (x : Fin 3 → ℝ), 0 ≤ n x)
  (h1 : MeasureTheory.Integrable n MeasureTheory.volume)
  (h2 : MeasureTheory.Integrable (fun x => n x ^ 2) MeasureTheory.volume)
  (hV :
    MeasureTheory.Integrable (fun x => PhyslibColdAtoms.ThomasFermi.potential T x * n x)
      MeasureTheory.volume)
  (hN : ∫ (x : Fin 3 → ℝ), n x = ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x)
  (hE :
    PhyslibColdAtoms.ThomasFermi.energy T g n ≤
      PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ)) :
  n =ᵐ[MeasureTheory.volume] PhyslibColdAtoms.ThomasFermi.density T g μ
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `hn : ∀ (x : Fin 3 → ℝ), 0 ≤ n x`
- `h1 : MeasureTheory.Integrable n MeasureTheory.volume`
- `h2 : MeasureTheory.Integrable (fun x => n x ^ 2) MeasureTheory.volume`
- `hV : MeasureTheory.Integrable (fun x => PhyslibColdAtoms.ThomasFermi.potential T x * n x) MeasureTheory.volume`
- `hN : ∫ (x : Fin 3 → ℝ), n x = ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x`
- `hE : PhyslibColdAtoms.ThomasFermi.energy T g n ≤ PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ)`

## D. The chemical potential from the number of atoms

### `PhyslibColdAtoms.ThomasFermi.coupling`

Contact interaction for scattering length `a`: `g = 4πħ²a/m`. It is derived from two atoms with
a short-range potential in `Scattering/Coupling.lean` and `Scattering/PairLevels.lean`.

```lean
def PhyslibColdAtoms.ThomasFermi.coupling (T : PhyslibColdAtoms.HarmonicTrap 3) (a : ℝ) : ℝ
```

Definition:

```lean
noncomputable def coupling (a : ℝ) : ℝ := 4 * Real.pi * ℏ ^ 2 * a / T.m
```

### `PhyslibColdAtoms.ThomasFermi.chemicalPotential_pow`

`(2μ)⁵ = (15 N a)² ħ⁴ m (ω₁ω₂ω₃)²`, with no roots.

```lean
theorem PhyslibColdAtoms.ThomasFermi.chemicalPotential_pow (T : PhyslibColdAtoms.HarmonicTrap 3) {μ a : ℝ}
  (ha : 0 < a) (hμ : 0 < μ) :
  (2 * μ) ^ 5 =
    ((15 *
                ∫ (x : Fin 3 → ℝ),
                  PhyslibColdAtoms.ThomasFermi.density T (PhyslibColdAtoms.ThomasFermi.coupling T a)
                    μ x) *
              a) ^
            2 *
          ↑Constants.ℏ ^ 4 *
        T.m *
      (T.ω 0 * T.ω 1 * T.ω 2) ^ 2
```

Hypotheses:

- `ha : 0 < a`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.chemicalPotential_eq`

**Chemical potential of the cloud**: `μ = (ħω̄/2) (15 N a / a_ho)^{2/5}`, where
`ω̄ = (ω₁ω₂ω₃)^{1/3}` and `a_ho = √(ħ/mω̄)`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.chemicalPotential_eq (T : PhyslibColdAtoms.HarmonicTrap 3) {μ a : ℝ}
  (ha : 0 < a) (hμ : 0 < μ) :
  have ωbar := (T.ω 0 * T.ω 1 * T.ω 2) ^ 3⁻¹;
  have aho := √(↑Constants.ℏ / (T.m * ωbar));
  μ =
    ↑Constants.ℏ * ωbar / 2 *
      ((15 *
              ∫ (x : Fin 3 → ℝ),
                PhyslibColdAtoms.ThomasFermi.density T (PhyslibColdAtoms.ThomasFermi.coupling T a) μ
                  x) *
            a /
          aho) ^
        (2 / 5)
```

Hypotheses:

- `ha : 0 < a`
- `hμ : 0 < μ`
