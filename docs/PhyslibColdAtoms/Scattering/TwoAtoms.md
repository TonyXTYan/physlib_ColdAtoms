# From two atoms in space to the radial equation

Module `PhyslibColdAtoms.Scattering.TwoAtoms`, source [`PhyslibColdAtoms/Scattering/TwoAtoms.lean`](../../../PhyslibColdAtoms/Scattering/TwoAtoms.lean).

## Overview

Two atoms of mass `m` interact through `V(|x₁ - x₂|)`. When their centre of mass is at rest the wave
is a function of `x₁ - x₂` alone, and for no relative angular momentum it is `u(r)/r`. This file
shows that such a wave solves the two-atom Schrödinger equation in three dimensions when `u` solves
the radial equation `u'' = (mV/ħ² - k²) u`.

## Key results

* `laplacian_radial` : `Δ f(|x|) = f'' + 2f'/r` in three dimensions.
* `laplacian_radialWave` : `Δ (u(r)/r) = W u/r` for a radial wave.
* `ShortRange.potential` : the potential energy `V = ħ²U/m` for atoms of mass `m`.
* `ShortRange.two_atom_equation` : `Ψ(x₁, x₂) = u(r)/r` with `r = |x₁ - x₂|` obeys
  `-ħ²/2m (Δ₁ + Δ₂)Ψ + VΨ = (ħ²k²/m) Ψ` at each point outside the core where `V` is continuous.

### `PhyslibColdAtoms.Scattering.Space3`

Physical space.

```lean
abbrev PhyslibColdAtoms.Scattering.Space3 : Type
```

Definition:

```lean
abbrev Space3 := EuclideanSpace ℝ (Fin 3)
```

## A. The Laplacian of a radial function

### `PhyslibColdAtoms.Scattering.hasFDerivAt_norm`

```lean
theorem PhyslibColdAtoms.Scattering.hasFDerivAt_norm {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ≠ 0) :
  HasFDerivAt (fun y => ‖y‖) (‖x‖⁻¹ • (innerSL ℝ) x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.laplacian_radial`

**Laplacian of a radial function** in three dimensions: `f'' + 2f'/r`.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_radial {f f' : ℝ → ℝ} {f'' : ℝ}
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ≠ 0)
  (hf : ∀ᶠ (r : ℝ) in nhds ‖x‖, HasDerivAt f (f' r) r) (hf' : HasDerivAt f' f'' ‖x‖) :
  Laplacian.laplacian (fun y => f ‖y‖) x = f'' + 2 / ‖x‖ * f' ‖x‖
```

Hypotheses:

- `hx : x ≠ 0`
- `hf : ∀ᶠ (r : ℝ) in nhds ‖x‖, HasDerivAt f (f' r) r`
- `hf' : HasDerivAt f' f'' ‖x‖`

### `PhyslibColdAtoms.Scattering.laplacian_radialWave`

**The radial equation is the Schrödinger equation**: for a radial wave `u'' = W u`, the function
`u(|x|)/|x|` in space has Laplacian `W(|x|) u(|x|)/|x|`.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_radialWave {W u p : ℝ → ℝ} {M : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ≠ 0) (hc : ContinuousAt W ‖x‖) :
  Laplacian.laplacian (fun y => u ‖y‖ / ‖y‖) x = W ‖x‖ * (u ‖x‖ / ‖x‖)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hx : x ≠ 0`
- `hc : ContinuousAt W ‖x‖`

## B. Two atoms

### `PhyslibColdAtoms.Scattering.ShortRange.potential`

The potential energy `V = ħ²U/m` of two atoms of mass `m` at distance `r`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.potential (S : PhyslibColdAtoms.Scattering.ShortRange)
  (m r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def potential (m r : ℝ) : ℝ := ℏ ^ 2 / m * S.U r
```

### `PhyslibColdAtoms.Scattering.ShortRange.twoAtomWave`

The wave of two atoms with centre of mass at rest and no relative angular momentum:
`Ψ(x₁, x₂) = u(r)/r` with `r = |x₁ - x₂|`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.twoAtomWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) (x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def twoAtomWave (k : ℝ) (x₁ x₂ : Space3) : ℝ :=
  S.u k ‖x₁ - x₂‖ / ‖x₁ - x₂‖
```

### `PhyslibColdAtoms.Scattering.ShortRange.twoAtomWave_symm`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.twoAtomWave_symm (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) (x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) :
  S.twoAtomWave k x₁ x₂ = S.twoAtomWave k x₂ x₁
```

### `PhyslibColdAtoms.Scattering.ShortRange.laplacian_shift`

Shifting a function shifts its Laplacian.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.laplacian_shift (g : PhyslibColdAtoms.Scattering.Space3 → ℝ)
  (a x : PhyslibColdAtoms.Scattering.Space3) :
  Laplacian.laplacian (fun y => g (y - a)) x = Laplacian.laplacian g (x - a)
```

### `PhyslibColdAtoms.Scattering.ShortRange.laplacian_twoAtomWave`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.laplacian_twoAtomWave
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) {x₁ x₂ : PhyslibColdAtoms.Scattering.Space3}
  (hx : x₁ ≠ x₂) (hc : ContinuousAt S.U ‖x₁ - x₂‖) :
  Laplacian.laplacian (fun y => S.twoAtomWave k y x₂) x₁ =
    (S.U ‖x₁ - x₂‖ - k ^ 2) * S.twoAtomWave k x₁ x₂
```

Hypotheses:

- `hx : x₁ ≠ x₂`
- `hc : ContinuousAt S.U ‖x₁ - x₂‖`

### `PhyslibColdAtoms.Scattering.ShortRange.two_atom_equation`

**The two-atom Schrödinger equation.** With energy `ħ²k²/m`,
`-ħ²/2m (Δ₁ + Δ₂)Ψ + V(|x₁ - x₂|)Ψ = (ħ²k²/m) Ψ` at every pair of positions outside the core where
`V` is continuous. At the core `Ψ = 0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.two_atom_equation
  (S : PhyslibColdAtoms.Scattering.ShortRange) {m : ℝ} (hm : m ≠ 0) (k : ℝ)
  {x₁ x₂ : PhyslibColdAtoms.Scattering.Space3} (hx : x₁ ≠ x₂) (hc : ContinuousAt S.U ‖x₁ - x₂‖) :
  -(↑Constants.ℏ ^ 2 / (2 * m)) *
        (Laplacian.laplacian (fun y => S.twoAtomWave k y x₂) x₁ +
          Laplacian.laplacian (fun y => S.twoAtomWave k x₁ y) x₂) +
      S.potential m ‖x₁ - x₂‖ * S.twoAtomWave k x₁ x₂ =
    ↑Constants.ℏ ^ 2 * k ^ 2 / m * S.twoAtomWave k x₁ x₂
```

Hypotheses:

- `hm : m ≠ 0`
- `hx : x₁ ≠ x₂`
- `hc : ContinuousAt S.U ‖x₁ - x₂‖`

### `PhyslibColdAtoms.Scattering.ShortRange.twoAtomWave_core`

The two-atom wave vanishes where the hard cores touch.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.twoAtomWave_core (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) {x₁ x₂ : PhyslibColdAtoms.Scattering.Space3} (h : ‖x₁ - x₂‖ = S.core) :
  S.twoAtomWave k x₁ x₂ = 0
```

Hypotheses:

- `h : ‖x₁ - x₂‖ = S.core`
