# Norm of the contact interaction for a distinguishable pair

Module `PhyslibColdAtoms.Mixtures.ContactNorm`, source [`PhyslibColdAtoms/Mixtures/ContactNorm.lean`](../../../PhyslibColdAtoms/Mixtures/ContactNorm.lean).

## Overview

In a box of volume Ω the contact interaction connects two pairs of modes
with matrix element g/Ω if their total momenta agree. For d modes of each
species and distinct wave vectors of the first species, each row has at most
d nonzero entries. The bound on the full one-pair sector is therefore d|g/Ω|.

For d positive, if all the pairs with matching indices have the same total
momentum, their equal superposition attains this bound. This includes every
finite set of transfers, with the incident pair counted once.

## Key results

* `norm_onPair_le` bounds the operator norm on arbitrary superpositions.
* `norm_onPair_eq` proves equality when the matched pairs have common momentum.
* `norm_onPair_transfers` counts the modes for a finite transfer set.
* `pairRemainder_eq` evaluates the bound on the first-order Dyson remainder.

## Hypotheses

There is one boson and one fermion in a positive volume, with a real coupling.
The estimate concerns the mixed interaction alone. The free kinetic energy
does not enter the norm.

### `PhyslibColdAtoms.Mixtures.Contact.norm_onPair_le`

**Bound on the full one-pair sector.** Fixing a total momentum and the
fermion mode leaves at most one boson mode, hence at most d entries per row.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.norm_onPair_le {d : ℕ} (P K : Fin d → Fin 3 → ℤ) (g : ℝ) {Ω : ℝ}
  (hΩ : 0 < Ω) (hP : Function.Injective P) :
  ‖(PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).onSector 1 1‖ ≤ ↑d * |g / Ω|
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hP : Function.Injective P`

### `PhyslibColdAtoms.Mixtures.Contact.norm_onPair_eq`

**Sharp norm at a common total momentum.** The d matched pairs form a
constant block. For d positive their equal superposition attains the upper bound.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.norm_onPair_eq {d : ℕ} (P K : Fin d → Fin 3 → ℤ) (g : ℝ) {Ω : ℝ}
  (hΩ : 0 < Ω) (hP : Function.Injective P) (hdiag : ∀ (i j : Fin d), P i + K i = P j + K j) :
  ‖(PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).onSector 1 1‖ = ↑d * |g / Ω|
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hP : Function.Injective P`
- `hdiag : ∀ (i j : Fin d), P i + K i = P j + K j`

### `PhyslibColdAtoms.Mixtures.Contact.pairNorm`

Operator norm on the one-pair sector for the modes specified by the
incoming labels p, i and the finite transfer set S.

```lean
def PhyslibColdAtoms.Mixtures.Contact.pairNorm (L g : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
def pairNorm (L g : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let P := fun j => p + labelAt S j
  let K := fun j => i - labelAt S j
  ‖(interaction P K g (L ^ 3)).onSector 1 1‖
```

### `PhyslibColdAtoms.Mixtures.Contact.norm_onPair_transfers`

**Exact interaction norm for any transfer set.** Adding a transfer to
one incoming label and subtracting it from the other keeps the total fixed.
The incident pair is included whether or not S contains zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.norm_onPair_transfers {L : ℝ} (hL : 0 < L) (g : ℝ)
  (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.pairNorm L g p i S = ↑(insert 0 S).card * |g / L ^ 3|
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibColdAtoms.Mixtures.Contact.pairRemainder_eq`

**Explicit first-order remainder bound.** The norm entering the bound
depends only on the number of included modes and the matrix element g/L³.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairRemainder_eq {L : ℝ} (hL : 0 < L) (g t : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S =
    (t * (↑(insert 0 S).card * |g / L ^ 3|) / ↑Constants.ℏ) ^ 2 / 2
```

Hypotheses:

- `hL : 0 < L`
