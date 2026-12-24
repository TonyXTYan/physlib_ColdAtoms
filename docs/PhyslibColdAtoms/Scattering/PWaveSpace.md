# The p-wave in space

Module `PhyslibColdAtoms.Scattering.PWaveSpace`, source [`PhyslibColdAtoms/Scattering/PWaveSpace.lean`](../../../PhyslibColdAtoms/Scattering/PWaveSpace.lean).

## Overview

`PWave.lean` solves the radial equation `(r⁴v')' = r⁴(U - k²)v`. Here `ψ(x) = (x·e) v(|x|)` is
shown to solve the Schrödinger equation of two atoms in space, for any two masses, and to change
sign when the atoms are exchanged, as the wave of two identical fermions must.

## Key results

* `laplacian_inner_mul_radial` : `Δ((x·e) g(|x|)) = (x·e)(g'' + 4g'/r)` in three dimensions.
* `ShortRange.laplacian_pWave` : `Δψ = (U - k²)ψ`.
* `ShortRange.p_wave_equation` : two atoms with total momentum `ħK` in this wave have the energy
  `ħ²K²/2M + ħ²k²/2m_r`.
* `ShortRange.pairPWave_swap` : for equal masses the wave changes sign under exchange.

### `PhyslibColdAtoms.Scattering.laplacian_inner_mul_radial`

**`(x·e) g(|x|)`** is twice differentiable where `g` is, and
`Δ((x·e) g(|x|)) = (x·e)(g'' + 4g'/r)` in three dimensions.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_inner_mul_radial (e : PhyslibColdAtoms.Scattering.Space3)
  {g g' : ℝ → ℝ} {g'' : ℝ} {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ≠ 0)
  (hg : ∀ᶠ (r : ℝ) in nhds ‖x‖, HasDerivAt g (g' r) r) (hg' : HasDerivAt g' g'' ‖x‖) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (fun y => inner ℝ e y * g ‖y‖) x ∧
    Laplacian.laplacian (fun y => inner ℝ e y * g ‖y‖) x = inner ℝ e x * (g'' + 4 / ‖x‖ * g' ‖x‖)
```

Hypotheses:

- `hx : x ≠ 0`
- `hg : ∀ᶠ (r : ℝ) in nhds ‖x‖, HasDerivAt g (g' r) r`
- `hg' : HasDerivAt g' g'' ‖x‖`

### `PhyslibColdAtoms.Scattering.ShortRange.laplacian_pWave`

**The p-wave solves the equation of the relative motion**: `Δψ = (U - k²)ψ` for
`ψ = (x·e)v(|x|)`, at every point outside the core where the potential is continuous.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.laplacian_pWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (e : PhyslibColdAtoms.Scattering.Space3) (k : ℝ) {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ≠ 0) (hcx : S.core < ‖x‖) (hc : ContinuousAt S.U ‖x‖) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (fun y => inner ℝ e y * S.pWave k ‖y‖) x ∧
    Laplacian.laplacian (fun y => inner ℝ e y * S.pWave k ‖y‖) x =
      S.coeff k ‖x‖ * (inner ℝ e x * S.pWave k ‖x‖)
```

Hypotheses:

- `hx : x ≠ 0`
- `hcx : S.core < ‖x‖`
- `hc : ContinuousAt S.U ‖x‖`

### `PhyslibColdAtoms.Scattering.ShortRange.pairPWave`

The wave `e^{iK·X} (x·e) v(|x|)` of two atoms with total momentum `ħK` and one unit of relative
angular momentum.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.pairPWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (m₁ m₂ : ℝ) (K e : PhyslibColdAtoms.Scattering.Space3) (k : ℝ)
  (x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def pairPWave (m₁ m₂ : ℝ) (K e : Space3) (k : ℝ) (x₁ x₂ : Space3) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ K (centre m₁ m₂ x₁ x₂) : ℝ)) *
    (inner ℝ e (x₁ - x₂) * S.pWave k ‖x₁ - x₂‖ : ℝ)
```

### `PhyslibColdAtoms.Scattering.ShortRange.pairPWave_swap`

**For two atoms of equal mass the p-wave changes sign under exchange**: it is a wave of
identical fermions.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pairPWave_swap (S : PhyslibColdAtoms.Scattering.ShortRange)
  (m : ℝ) (K e : PhyslibColdAtoms.Scattering.Space3) (k : ℝ)
  (x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) :
  S.pairPWave m m K e k x₂ x₁ = -S.pairPWave m m K e k x₁ x₂
```

### `PhyslibColdAtoms.Scattering.ShortRange.p_wave_equation`

**The Schrödinger equation of two atoms in the p-wave**, for any two masses:
`(-ħ²Δ₁/2m₁ - ħ²Δ₂/2m₂ + V)Ψ = (ħ²K²/2M + ħ²k²/2m_r)Ψ`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.p_wave_equation (S : PhyslibColdAtoms.Scattering.ShortRange)
  {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (K e : PhyslibColdAtoms.Scattering.Space3) (k : ℝ)
  {x₁ x₂ : PhyslibColdAtoms.Scattering.Space3} (hx : x₁ ≠ x₂) (hcx : S.core < ‖x₁ - x₂‖)
  (hc : ContinuousAt S.U ‖x₁ - x₂‖) :
  -↑(↑Constants.ℏ ^ 2 / (2 * m₁)) * Laplacian.laplacian (fun y => S.pairPWave m₁ m₂ K e k y x₂) x₁ -
        ↑(↑Constants.ℏ ^ 2 / (2 * m₂)) *
          Laplacian.laplacian (fun y => S.pairPWave m₁ m₂ K e k x₁ y) x₂ +
      ↑(S.speciesPotential m₁ m₂ ‖x₁ - x₂‖) * S.pairPWave m₁ m₂ K e k x₁ x₂ =
    ↑(↑Constants.ℏ ^ 2 * ‖K‖ ^ 2 / (2 * (m₁ + m₂)) +
          ↑Constants.ℏ ^ 2 * k ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)) *
      S.pairPWave m₁ m₂ K e k x₁ x₂
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hx : x₁ ≠ x₂`
- `hcx : S.core < ‖x₁ - x₂‖`
- `hc : ContinuousAt S.U ‖x₁ - x₂‖`
