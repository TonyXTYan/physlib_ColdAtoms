# Bounds for many quantum fields at once

Module `PhyslibColdAtoms.Scattering.BoundedField`, source [`PhyslibColdAtoms/Scattering/BoundedField.lean`](../../../PhyslibColdAtoms/Scattering/BoundedField.lean).

## Overview

The number of the light that is good enough, or of the flight that is long enough, should not depend on every detail of the light. This file collects what the proofs need: one number `q` that bounds the momenta of the photons, their distance from the resonance and the rate of the emission. The energies of the atom and its couplings
then have bounds that hold for all such light at once.

## Key results

* `FieldModes.Within` : the light is within `q`. `FieldModes.exists_within` : each light has such a number.
* `FieldModes.Within.emit_le` : the coupling to the modes between any two states of the photons is at most `q √(N + 1)`.
* `FieldModes.exists_energy_le`, `FieldModes.exists_kick_le` : **one bound for the energies of all light within `q`**, and one for how fast they differ with the momentum of the atom.

## Hypotheses

A finite number of modes, and at most `N` photons in each. `q` compares numbers with different units, so it has a meaning only once units are chosen.

### `PhyslibColdAtoms.Scattering.FieldModes.Within`

**One number `q` bounds the light**: the momentum of a photon of the first beam, those of the photons of all modes, how far their frequencies are from the resonance, and the rate of the emission.

```lean
structure PhyslibColdAtoms.Scattering.FieldModes.Within {K : Type} [Fintype K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (photon : PhyslibColdAtoms.Scattering.Space3)
  (q : ℝ) : Prop
```

Definition:

```lean
structure Within (M : FieldModes K) (photon : Space3) (q : ℝ) : Prop where
  photon_le : ‖photon‖ ≤ q
  momentum_le : ∀ k, ‖M.momentum k‖ ≤ q
  offset_le : ∀ k, |M.offset k| ≤ q
  rate_le : M.rate ≤ q
```

### `PhyslibColdAtoms.Scattering.FieldModes.exists_within`

Every light with finitely many modes has such a number.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.exists_within {K : Type} [Fintype K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (photon : PhyslibColdAtoms.Scattering.Space3) :
  ∃ q, M.Within photon q
```

### `PhyslibColdAtoms.Scattering.FieldModes.Within.nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.Within.nonneg {K : Type} [Fintype K]
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
  {q : ℝ} (h : M.Within photon q) : 0 ≤ q
```

Hypotheses:

- `h : M.Within photon q`

### `PhyslibColdAtoms.Scattering.FieldModes.Within.mono`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.Within.mono {K : Type} [Fintype K]
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
  {q : ℝ} (h : M.Within photon q) {q' : ℝ} (hq : q ≤ q') : M.Within photon q'
```

Hypotheses:

- `h : M.Within photon q`
- `hq : q ≤ q'`

### `PhyslibColdAtoms.Scattering.FieldModes.Within.emit_le`

**The rate into any state of the photons.**

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.Within.emit_le {K : Type} [Fintype K]
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
  {q : ℝ} [DecidableEq K] {N : ℕ} (h : M.Within photon q)
  (n n' : PhyslibColdAtoms.Scattering.Photons K N) : ‖M.emit n n'‖ ≤ q * √(↑N + 1)
```

Hypotheses:

- `h : M.Within photon q`

### `PhyslibColdAtoms.Scattering.FieldModes.exists_energy_le`

**The energies of all light within `q`** have one bound, for the momenta in a ball. The frequency of the light is taken out.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.exists_energy_le.{u_1} {K : Type} [Fintype K] {N : ℕ}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (D R q : ℝ) {ι : Type u_1} [Finite ι]
  (L : ι → PhyslibColdAtoms.Scattering.Level K N) :
  ∃ k₀,
    ∀ (M : PhyslibColdAtoms.Scattering.FieldModes K) (photon : PhyslibColdAtoms.Scattering.Space3),
      M.Within photon q →
        ∀ (i : ι) (κ : PhyslibColdAtoms.Scattering.Space3),
          ‖κ‖ ≤ R → |M.levelEnergy A photon D 0 (L i) κ| ≤ k₀
```

Hypotheses:

- `[Finite ι]`

### `PhyslibColdAtoms.Scattering.FieldModes.exists_kick_le`

**And their energies differ by slopes with one bound.**

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.exists_kick_le.{u_1} {K : Type} [Fintype K] {N : ℕ}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (D q : ℝ) {ι : Type u_1} [Finite ι]
  (L : ι → PhyslibColdAtoms.Scattering.Level K N) :
  ∃ s,
    0 ≤ s ∧
      ∀ (M : PhyslibColdAtoms.Scattering.FieldModes K)
        (photon : PhyslibColdAtoms.Scattering.Space3),
        M.Within photon q →
          ∀ (i j : ι) (κ κ' : PhyslibColdAtoms.Scattering.Space3),
            |M.levelEnergy A photon D 0 (L i) κ - M.levelEnergy A photon D 0 (L j) κ -
                  (M.levelEnergy A photon D 0 (L i) κ' - M.levelEnergy A photon D 0 (L j) κ')| ≤
              2 * A.c * s * ‖κ - κ'‖
```

Hypotheses:

- `[Finite ι]`
