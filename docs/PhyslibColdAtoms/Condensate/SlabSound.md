# Sound in a flat condensate

Module `PhyslibColdAtoms.Condensate.SlabSound`, source [`PhyslibColdAtoms/Condensate/SlabSound.lean`](../../../PhyslibColdAtoms/Condensate/SlabSound.lean).

## Overview

For an axial wave `χ` in a slab of thickness `H`, put `ρ = |χ|²` and normalise its
integral to one. Projecting a contact interaction of strength `g` onto this single
mode gives the planar coupling `g₂ = g ∫ ρ²`. At fixed number of atoms per area
`n`, the energy entering the Bogoliubov dispersion is `g₂ n`.

## Key results

* `coupling_uniform` gives `g/H` for a uniform periodic slab.
* `coupling_sine` gives `3g/(2H)` for a frozen hard-wall sine profile.
* `scale_uniform` shows that scaling thickness and interaction together preserves
  both the speed of sound and the whole planar spectrum.

## What is assumed

The calculation starts from the single-mode projection and the planar Bogoliubov
dispersion. It compares fixed slabs. It does not model moving walls or prove that
an interacting cloud retains the non-interacting hard-wall profile.

### `PhyslibColdAtoms.SlabSound.coupling`

Planar coupling in the single-mode approximation, with axial probability density `ρ`.

```lean
def PhyslibColdAtoms.SlabSound.coupling (H g : ℝ) (ρ : ℝ → ℝ) : ℝ
```

Definition:

```lean
noncomputable def coupling (H g : ℝ) (ρ : ℝ → ℝ) : ℝ := g * ∫ z in (0 : ℝ)..H, ρ z ^ 2
```

### `PhyslibColdAtoms.SlabSound.sineDensity`

Density of the lowest hard-wall mode on `[0,H]`.

```lean
def PhyslibColdAtoms.SlabSound.sineDensity (H z : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sineDensity (H z : ℝ) : ℝ := (2 / H) * sin (π / H * z) ^ 2
```

### `PhyslibColdAtoms.SlabSound.integral_uniform`

```lean
theorem PhyslibColdAtoms.SlabSound.integral_uniform {H : ℝ} (hH : 0 < H) : ∫ (x : ℝ) in 0..H, 1 / H = 1
```

Hypotheses:

- `hH : 0 < H`

### `PhyslibColdAtoms.SlabSound.coupling_uniform`

A uniform axial mode dilutes the interaction in inverse proportion to the thickness.

```lean
theorem PhyslibColdAtoms.SlabSound.coupling_uniform {H : ℝ} (hH : 0 < H) (g : ℝ) :
  (PhyslibColdAtoms.SlabSound.coupling H g fun x => 1 / H) = g / H
```

Hypotheses:

- `hH : 0 < H`

### `PhyslibColdAtoms.SlabSound.integral_sineDensity`

The frozen sine has the same integrated density as the uniform slab.

```lean
theorem PhyslibColdAtoms.SlabSound.integral_sineDensity {H : ℝ} (hH : 0 < H) :
  ∫ (z : ℝ) in 0..H, PhyslibColdAtoms.SlabSound.sineDensity H z = 1
```

Hypotheses:

- `hH : 0 < H`

### `PhyslibColdAtoms.SlabSound.coupling_sine`

Concentrating the same atoms near the centre increases the projected coupling
by a factor of three halves.

```lean
theorem PhyslibColdAtoms.SlabSound.coupling_sine {H : ℝ} (hH : 0 < H) (g : ℝ) :
  PhyslibColdAtoms.SlabSound.coupling H g (PhyslibColdAtoms.SlabSound.sineDensity H) =
    3 * g / (2 * H)
```

Hypotheses:

- `hH : 0 < H`

### `PhyslibColdAtoms.SlabSound.scale_uniform`

At fixed areal density `n`, scaling `H` and `g` together keeps the projected
interaction energy, the sound speed and the excitation energy at every wave number.

```lean
theorem PhyslibColdAtoms.SlabSound.scale_uniform {H : ℝ} (hH : 0 < H) {s : ℝ} (hs : 0 < s) (g n m : ℝ) :
  have G := (PhyslibColdAtoms.SlabSound.coupling H g fun x => 1 / H) * n;
  have G' := (PhyslibColdAtoms.SlabSound.coupling (s * H) (s * g) fun x => 1 / (s * H)) * n;
  G' = G ∧
    PhyslibColdAtoms.Bogoliubov.soundSpeed m G' = PhyslibColdAtoms.Bogoliubov.soundSpeed m G ∧
      ∀ (k : ℝ),
        PhyslibColdAtoms.Bogoliubov.energy m G' k = PhyslibColdAtoms.Bogoliubov.energy m G k
```

Hypotheses:

- `hH : 0 < H`
- `hs : 0 < s`
