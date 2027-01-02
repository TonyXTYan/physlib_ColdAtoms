# The energy of a dilute gas is that of the coupling `4πħ²a/m`

Module `PhyslibColdAtoms.DiluteGas.GasLimit`, source [`PhyslibColdAtoms/DiluteGas/GasLimit.lean`](../../../PhyslibColdAtoms/DiluteGas/GasLimit.lean).

## Overview

For `N` bosons in a cube of side `L`, let `ρ = N/L³` and `g = 4πħ²a/m`. For every `ε > 0`
the lowest energy obeys `|E₀/(ρN) - g/2| ≤ ε` for sufficiently small positive density and
sufficiently many atoms. With no condition at the walls, one lower bound on `N` works for
all these densities. The bosons repel each
other by a potential of short range and any strength, or with a hard core. This is the theorem of Lieb and
Yngvason (1998). The bound from below is in `GasEnergy`, and the bound from above uses the wave of
`GasTrial`. Nothing is assumed about the state of the atoms.

For waves that vanish at the walls, first fix a sufficiently small positive density and then
take enough atoms. The required number can depend on that density. The simultaneous limit along
arbitrary sequences with `N → ∞` and `ρ → 0` is proved only without a wall condition.

## Key results

* `boxGround_dilute_le` : the bound from above, for any number of atoms, one density for all of them.
* `dilute_gas_energy` : **both bounds, for walls that put no condition on the wave.**
* `tendsto_dilute_gas` : the same along any sequence of gases with `N → ∞` and `ρ → 0`.
* `wallGround`, `dilute_gas_energy_walls` : **both bounds, for waves that vanish at the walls.**

## What is not proved

That the energy per atom has a limit for `N → ∞` at one fixed density: it is only shown to stay as close to
`(g/2)ρ` as one likes. The rate at which the error vanishes with the density is not given either. The
potential is bounded outside the hard core and vanishes beyond a finite range.

## References

* F. J. Dyson, Phys. Rev. 106, 20 (1957).
* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998).

## A. How small the density has to be

### `PhyslibColdAtoms.DiluteGas.pairPrice`

What the pairs cost per atom and per density in the wave of the gas, when an atom finds at least the
share `β` of the cube without the others.

```lean
def PhyslibColdAtoms.DiluteGas.pairPrice (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange)
  (η β ρ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairPrice (m : ℝ) (S : ShortRange) (η β ρ : ℝ) : ℝ :=
  ℏ ^ 2 / (2 * m) * ((1 + η) * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) /
    (β - ρ * pairVolume S η) + ρ * (slopeMass S η / (β - ρ * pairVolume S η)) ^ 2))
```

### `PhyslibColdAtoms.DiluteGas.exists_pairPrice_le`

For a dilute gas the price is `g/2`.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_pairPrice_le (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange)
  {ε : ℝ} (hε : 0 < ε) :
  ∃ η,
    0 < η ∧
      4 * η < 1 ∧
        ∃ ρ₀ > 0,
          ∀ (ρ : ℝ),
            0 ≤ ρ →
              ρ ≤ ρ₀ →
                ρ * PhyslibColdAtoms.DiluteGas.pairVolume S η < (1 - 2 * η) ^ 3 ∧
                  PhyslibColdAtoms.DiluteGas.pairPrice m S η ((1 - 2 * η) ^ 3) ρ ≤
                    PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 + ε
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.gasPrice_eq`

`gasPrice` in terms of the density.

```lean
theorem PhyslibColdAtoms.DiluteGas.gasPrice_eq {S : PhyslibColdAtoms.Scattering.ShortRange}
  {m η D β ρ N L : ℝ} (hL : 0 < L) (hN : N = ρ * L ^ 3)
  (hβ : 0 < β - ρ * PhyslibColdAtoms.DiluteGas.pairVolume S η) :
  ↑Constants.ℏ ^ 2 / (2 * m) *
      PhyslibColdAtoms.DiluteGas.gasPrice S η η D
        (L ^ 3 * (β - ρ * PhyslibColdAtoms.DiluteGas.pairVolume S η)) N =
    ↑Constants.ℏ ^ 2 / (2 * m) *
        ((1 + η⁻¹) * (D / (L ^ 3 * (β - ρ * PhyslibColdAtoms.DiluteGas.pairVolume S η)))) +
      ρ * PhyslibColdAtoms.DiluteGas.pairPrice m S η β ρ
```

Hypotheses:

- `hL : 0 < L`
- `hN : N = ρ * L ^ 3`
- `hβ : 0 < β - ρ * PhyslibColdAtoms.DiluteGas.pairVolume S η`

### `PhyslibColdAtoms.DiluteGas.exists_gasWave_energy`

**A wave of one atom gives a bound on the energy of the gas.**

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_gasWave_energy {S : PhyslibColdAtoms.Scattering.ShortRange}
  {m : ℝ} {N : ℕ} {L η β D : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hm : 0 < m)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1) (hχ : ContDiff ℝ 1 χ)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) (hL : 0 < L)
  (hI :
    β * L ^ 3 ≤
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube L, χ x ^ 2)
  (hD :
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube L,
        PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(χ y)) x ≤
      D)
  (hβ : ↑N / L ^ 3 * PhyslibColdAtoms.DiluteGas.pairVolume S η < β) :
  0 <
      ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) in
        PhyslibColdAtoms.DiluteGas.boxes (Fin N) L,
        ‖PhyslibColdAtoms.DiluteGas.gasWave S η χ X‖ ^ 2 ∧
    PhyslibColdAtoms.DiluteGas.boxEnergy m S L (PhyslibColdAtoms.DiluteGas.gasWave S η χ) /
        ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) in
          PhyslibColdAtoms.DiluteGas.boxes (Fin N) L,
          ‖PhyslibColdAtoms.DiluteGas.gasWave S η χ X‖ ^ 2 ≤
      ↑N *
        (↑Constants.ℏ ^ 2 / (2 * m) *
            ((1 + η⁻¹) *
              (D / (L ^ 3 * (β - ↑N / L ^ 3 * PhyslibColdAtoms.DiluteGas.pairVolume S η)))) +
          ↑N / L ^ 3 * PhyslibColdAtoms.DiluteGas.pairPrice m S η β (↑N / L ^ 3))
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hχ : ContDiff ℝ 1 χ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`
- `hL : 0 < L`
- `hI : β * L ^ 3 ≤ ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube L, χ x ^ 2`
- `hD : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube L, PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(χ y)) x ≤ D`
- `hβ : ↑N / L ^ 3 * PhyslibColdAtoms.DiluteGas.pairVolume S η < β`

## B. Walls that put no condition on the wave

### `PhyslibColdAtoms.DiluteGas.gradSq_const`

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_const (c : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun x => ↑c) x = 0
```

### `PhyslibColdAtoms.DiluteGas.boxGround_dilute_le`

**The bound from above.** For every `ε > 0` there is a density `ρ₀` such that the lowest energy of `N`
bosons at a density `ρ = N/L³ ≤ ρ₀` is at most `(g/2 + ε) ρ N`, for every number of atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.boxGround_dilute_le {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
  ∃ ρ₀ > 0,
    ∀ (N : ℕ) (L : ℝ),
      0 < L →
        ↑N / L ^ 3 ≤ ρ₀ →
          (PhyslibColdAtoms.DiluteGas.boxEnergies m S N L).Nonempty ∧
            PhyslibColdAtoms.DiluteGas.boxGround m S N L ≤
              (PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 + ε) * (↑N / L ^ 3 * ↑N)
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.boxGround_dilute_ge`

The bound from below, for the lowest energy.

```lean
theorem PhyslibColdAtoms.DiluteGas.boxGround_dilute_ge {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
  ∃ ρ₀ > 0,
    ∃ N₀,
      ∀ N ≥ N₀,
        ∀ (L : ℝ),
          0 < L →
            ↑N / L ^ 3 ≤ ρ₀ →
              (PhyslibColdAtoms.DiluteGas.boxEnergies m S N L).Nonempty →
                (PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 - ε) * (↑N / L ^ 3 * ↑N) ≤
                  PhyslibColdAtoms.DiluteGas.boxGround m S N L
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.dilute_gas_energy`

**The energy of a dilute Bose gas** (Lieb and Yngvason 1998). For every repulsive potential of short
range, of any strength and with or without a hard core, and every `ε > 0`, there is a density `ρ₀` such
that the lowest energy `E₀` of `N` bosons in a cube at a density `ρ = N/L³ ≤ ρ₀` obeys
`|E₀/(ρN) - g/2| ≤ ε` with `g = 4πħ²a/m`. The density `ρ₀` does not depend on the number of atoms, which
only has to be larger than some `N₀`.

```lean
theorem PhyslibColdAtoms.DiluteGas.dilute_gas_energy {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
  ∃ ρ₀ > 0,
    ∃ N₀,
      ∀ N ≥ N₀,
        ∀ (L : ℝ),
          0 < L →
            ↑N / L ^ 3 ≤ ρ₀ →
              |PhyslibColdAtoms.DiluteGas.boxGround m S N L / (↑N / L ^ 3 * ↑N) -
                    PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2| ≤
                ε
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.tendsto_dilute_gas`

**The same as a limit**: along any sequence of gases with more and more atoms and a density that tends
to zero, `E₀/(ρN) → g/2`.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_dilute_gas {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {N : ℕ → ℕ} {L : ℕ → ℝ}
  (hN : Filter.Tendsto N Filter.atTop Filter.atTop) (hL : ∀ (k : ℕ), 0 < L k)
  (hρ : Filter.Tendsto (fun k => ↑(N k) / L k ^ 3) Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun k => PhyslibColdAtoms.DiluteGas.boxGround m S (N k) (L k) / (↑(N k) / L k ^ 3 * ↑(N k)))
    Filter.atTop (nhds (PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2))
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hN : Filter.Tendsto N Filter.atTop Filter.atTop`
- `hL : ∀ (k : ℕ), 0 < L k`
- `hρ : Filter.Tendsto (fun k => ↑(N k) / L k ^ 3) Filter.atTop (nhds 0)`

## C. Waves that vanish at the walls

### `PhyslibColdAtoms.DiluteGas.openCube`

The cube without its walls.

```lean
def PhyslibColdAtoms.DiluteGas.openCube (ℓ : ℝ) : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)
```

Definition:

```lean
def openCube (ℓ : ℝ) : Set (Pos 3) := Set.univ.pi fun _ => Set.Ioo 0 ℓ
```

### `PhyslibColdAtoms.DiluteGas.wallEnergies`

The energies of `N` bosons in the cube of side `ℓ` in waves that are zero as soon as one atom is at a
wall or outside.

```lean
def PhyslibColdAtoms.DiluteGas.wallEnergies (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange) (N : ℕ)
  (ℓ : ℝ) : Set ℝ
```

Definition:

```lean
def wallEnergies (m : ℝ) (S : ShortRange) (N : ℕ) (ℓ : ℝ) : Set ℝ :=
  {E | ∃ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ ∧ (∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X) ∧
    (∀ X i, X i ∉ openCube ℓ → Ψ X = 0) ∧ ∫ X in boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2 = 1 ∧ boxEnergy m S ℓ Ψ = E}
```

### `PhyslibColdAtoms.DiluteGas.wallGround`

**The lowest energy of `N` bosons in a cube with hard walls**, as an infimum.

```lean
def PhyslibColdAtoms.DiluteGas.wallGround (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange) (N : ℕ)
  (ℓ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def wallGround (m : ℝ) (S : ShortRange) (N : ℕ) (ℓ : ℝ) : ℝ := sInf (wallEnergies m S N ℓ)
```

### `PhyslibColdAtoms.DiluteGas.wallEnergies_subset`

```lean
theorem PhyslibColdAtoms.DiluteGas.wallEnergies_subset (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange)
  (N : ℕ) (ℓ : ℝ) :
  PhyslibColdAtoms.DiluteGas.wallEnergies m S N ℓ ⊆ PhyslibColdAtoms.DiluteGas.boxEnergies m S N ℓ
```

### `PhyslibColdAtoms.DiluteGas.boxGround_le_wallGround`

Hard walls cost energy.

```lean
theorem PhyslibColdAtoms.DiluteGas.boxGround_le_wallGround {S : PhyslibColdAtoms.Scattering.ShortRange}
  {m : ℝ} {N : ℕ} {ℓ : ℝ} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  (hne : (PhyslibColdAtoms.DiluteGas.wallEnergies m S N ℓ).Nonempty) :
  PhyslibColdAtoms.DiluteGas.boxGround m S N ℓ ≤ PhyslibColdAtoms.DiluteGas.wallGround m S N ℓ
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hne : (PhyslibColdAtoms.DiluteGas.wallEnergies m S N ℓ).Nonempty`

### `PhyslibColdAtoms.DiluteGas.exists_wallWave`

A wave of one atom in a cube of side one that vanishes at the walls and is one farther than `η` from
them.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_wallWave {η : ℝ} (hη : 0 < η) :
  ∃ χ,
    ContDiff ℝ 1 χ ∧
      (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x) ∧
        (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) ∧
          (∀ x ∉ PhyslibColdAtoms.DiluteGas.openCube 1, χ x = 0) ∧
            ∀ x ∈ Set.univ.pi fun x => Set.Icc η (1 - η), χ x = 1
```

Hypotheses:

- `hη : 0 < η`

### `PhyslibColdAtoms.DiluteGas.gradSq_stretch`

The gradient of a wave that is stretched by the factor `L`.

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_stretch {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hχ : ContDiff ℝ 1 χ) (L : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(χ (L⁻¹ • y))) x =
    L⁻¹ ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(χ y)) (L⁻¹ • x)
```

Hypotheses:

- `hχ : ContDiff ℝ 1 χ`

### `PhyslibColdAtoms.DiluteGas.wallGround_dilute_le`

**The bound from above with hard walls.** Here the number of atoms has to be large, and how large
depends on the density: the walls cost each atom an energy of the order `ħ²/mL²`.

```lean
theorem PhyslibColdAtoms.DiluteGas.wallGround_dilute_le {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
  ∃ ρ₀ > 0,
    ∀ (ρ : ℝ),
      0 < ρ →
        ρ ≤ ρ₀ →
          ∃ N₀,
            ∀ N ≥ N₀,
              ∀ (L : ℝ),
                0 < L →
                  ↑N / L ^ 3 = ρ →
                    (PhyslibColdAtoms.DiluteGas.wallEnergies m S N L).Nonempty ∧
                      PhyslibColdAtoms.DiluteGas.wallGround m S N L ≤
                        (PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 + ε) * (ρ * ↑N)
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.dilute_gas_energy_walls`

**The energy of a dilute Bose gas with hard walls.** For every `ε > 0` there is a density `ρ₀` such
that at every density `ρ ≤ ρ₀` a large enough gas has `|E₀/(ρN) - g/2| ≤ ε`, with `g = 4πħ²a/m`, where
`E₀` is the lowest energy in waves that vanish at the walls. The required number of atoms can depend on `ρ`.

```lean
theorem PhyslibColdAtoms.DiluteGas.dilute_gas_energy_walls {S : PhyslibColdAtoms.Scattering.ShortRange}
  {m : ℝ} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
  ∃ ρ₀ > 0,
    ∀ (ρ : ℝ),
      0 < ρ →
        ρ ≤ ρ₀ →
          ∃ N₀,
            ∀ N ≥ N₀,
              ∀ (L : ℝ),
                0 < L →
                  ↑N / L ^ 3 = ρ →
                    |PhyslibColdAtoms.DiluteGas.wallGround m S N L / (ρ * ↑N) -
                          PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2| ≤
                      ε
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hε : 0 < ε`
