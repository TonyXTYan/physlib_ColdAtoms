# Vacuum waves for the photon momenta of a Bragg pulse

Module `PhyslibColdAtoms.Scattering.VacuumPhotons`, source [`PhyslibColdAtoms/Scattering/VacuumPhotons.lean`](../../../PhyslibColdAtoms/Scattering/VacuumPhotons.lean).

## Overview

The two lasers give an atom the kick `p' - p`. Their photon momenta are `q` and `q - (p' - p)`.
For each nonzero momentum choose coordinates with the local positive x-axis along it.
Physlib's monochromatic vacuum wave then has the electric phase
`ωt - ⟪q, X⟫/ħ + φ` at the point `X` in the atom's coordinates.

## Key results

* `vacuumPhoton_iff` matches the angular frequency and momentum of a vacuum wave.
* `FlyingAtom.Dispersion.vacuumLight` matches both lasers and every field mode.
* `FlyingAtom.exists_vacuumLight` gives these waves for fast enough light.

## Hypotheses

The speed of light is `𝓕.c` in the specified free space. The coefficient `FlyingAtom.c` in the
kinetic energy is separate. Use `v = 𝓕.c / ħ` and a positive reduced Planck constant `ħ`.
The relation between photon momentum and wave number is the model's input. Each carrier
has its own frame. The model's beam envelopes and quantum couplings are prescribed separately.

### `PhyslibColdAtoms.Scattering.VacuumPhoton`

A monochromatic carrier with photon momentum `q` and angular frequency `ω`.
The isometry `R` gives the local frame in the atom's coordinates. In that frame the potential
solves the vacuum equations and propagates along positive x for all transverse amplitudes
and phases. Its electric phase uses the point `R x` in the atom's coordinates.

```lean
def PhyslibColdAtoms.Scattering.VacuumPhoton (𝓕 : Electromagnetism.FreeSpace) (hbar : ℝ)
  (q : PhyslibColdAtoms.Scattering.Space3) (ω : ℝ) : Prop
```

Definition:

```lean
def VacuumPhoton (𝓕 : FreeSpace) (hbar : ℝ) (q : Space3) (ω : ℝ) : Prop :=
  0 < hbar ∧ ∃ (R : Space 3 ≃ₗᵢ[ℝ] Space3) (k : ℝ), 0 < k ∧
    q = (hbar * k) • R (Space.basis 0) ∧ ω = 𝓕.c.val * k ∧
    ∀ E₀ φ : Fin 2 → ℝ,
      IsExtrema 𝓕 (harmonicWaveX 𝓕 k E₀ φ) 0 ∧
      IsPlaneWave 𝓕 (harmonicWaveX 𝓕 k E₀ φ) ⟨Space.basis 0, by simp⟩ ∧
      ∀ (t : Time) (x : Space 3) (i : Fin 2),
        (harmonicWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x i.succ =
          E₀ i * Real.cos (ω * t.val - ⟪q, R x⟫_ℝ / hbar + φ i)
```

### `PhyslibColdAtoms.Scattering.vacuumPhoton_iff`

With positive `ħ` a carrier exists exactly at the positive angular frequency `c‖q‖/ħ`.
In particular the zero momentum admitted by the scalar dispersion equation is excluded.

```lean
theorem PhyslibColdAtoms.Scattering.vacuumPhoton_iff {𝓕 : Electromagnetism.FreeSpace} {hbar ω : ℝ}
  {q : PhyslibColdAtoms.Scattering.Space3} :
  PhyslibColdAtoms.Scattering.VacuumPhoton 𝓕 hbar q ω ↔ 0 < hbar ∧ 0 < ω ∧ ω = 𝓕.c.val / hbar * ‖q‖
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.VacuumLight`

Both laser carriers and every field mode at the frequencies of `FlyingAtom.Dispersion`.
The second photon momentum is the first minus the kick. The difference in angular
frequencies is the signed Bragg frequency `A.freq`.

```lean
structure PhyslibColdAtoms.Scattering.FlyingAtom.VacuumLight {K : Type}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (M : PhyslibColdAtoms.Scattering.FieldModes K)
  (photon : PhyslibColdAtoms.Scattering.Space3) (𝓕 : Electromagnetism.FreeSpace) (hbar k₀ D : ℝ) :
  Prop
```

Definition:

```lean
structure FlyingAtom.VacuumLight {K : Type} (A : FlyingAtom) (M : FieldModes K)
    (photon : Space3) (𝓕 : FreeSpace) (hbar k₀ D : ℝ) : Prop
    extends A.Dispersion M photon (𝓕.c.val / hbar) k₀ D where
  firstWave : VacuumPhoton 𝓕 hbar photon (𝓕.c.val / hbar * k₀ + D)
  secondWave : VacuumPhoton 𝓕 hbar (photon - (A.p' - A.p)) (𝓕.c.val / hbar * k₀ + D - A.freq)
  modeWave : ∀ j, VacuumPhoton 𝓕 hbar (M.momentum j) (𝓕.c.val / hbar * k₀ + M.offset j)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.Dispersion.vacuumLight`

For any fixed light speed and `ħ > 0`, dispersion gives a vacuum carrier for each
beam and mode provided all their angular frequencies are strictly positive.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.Dispersion.vacuumLight {K : Type}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {photon : PhyslibColdAtoms.Scattering.Space3} {𝓕 : Electromagnetism.FreeSpace} {hbar k₀ D : ℝ}
  (h : A.Dispersion M photon (𝓕.c.val / hbar) k₀ D) (hh : 0 < hbar)
  (h₁ : 0 < 𝓕.c.val / hbar * k₀ + D) (h₂ : 0 < 𝓕.c.val / hbar * k₀ + D - A.freq)
  (hm : ∀ (j : K), 0 < 𝓕.c.val / hbar * k₀ + M.offset j) : A.VacuumLight M photon 𝓕 hbar k₀ D
```

Hypotheses:

- `h : A.Dispersion M photon (𝓕.c.val / hbar) k₀ D`
- `hh : 0 < hbar`
- `h₁ : 0 < 𝓕.c.val / hbar * k₀ + D`
- `h₂ : 0 < 𝓕.c.val / hbar * k₀ + D - A.freq`
- `hm : ∀ (j : K), 0 < 𝓕.c.val / hbar * k₀ + M.offset j`

### `PhyslibColdAtoms.Scattering.FlyingAtom.exists_vacuumLight`

For `0 < ‖p' - p‖ < 2k₀` and `ħ > 0`, sufficiently fast light admits two vacuum
carriers with the required kick and frequency difference. The modes may have arbitrary
couplings, bounded offsets and prescribed unit directions. Every mode momentum is a
strictly positive multiple of its direction.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.exists_vacuumLight
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) {k₀ hbar : ℝ} (D b : ℝ) (hh : 0 < hbar)
  (hd : A.p ≠ A.p') (hk : ‖A.p' - A.p‖ < 2 * k₀) :
  ∃ c₀ > 0,
    ∀ (𝓕 : Electromagnetism.FreeSpace),
      c₀ ≤ 𝓕.c.val →
        ∀ {K : Type} (g : K → ℂ) (offset : K → ℝ) (n : K → PhyslibColdAtoms.Scattering.Space3),
          (∀ (j : K), |offset j| ≤ b) →
            (∀ (j : K), ‖n j‖ = 1) →
              ∃ M photon,
                A.VacuumLight M photon 𝓕 hbar k₀ D ∧
                  M.g = g ∧ M.offset = offset ∧ ∀ (j : K), ∃ r, 0 < r ∧ M.momentum j = r • n j
```

Hypotheses:

- `hh : 0 < hbar`
- `hd : A.p ≠ A.p'`
- `hk : ‖A.p' - A.p‖ < 2 * k₀`
