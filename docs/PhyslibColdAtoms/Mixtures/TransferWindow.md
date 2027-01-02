# Energy gaps in a range of momentum transfers

Module `PhyslibColdAtoms.Mixtures.TransferWindow`, source [`PhyslibColdAtoms/Mixtures/TransferWindow.lean`](../../../PhyslibColdAtoms/Mixtures/TransferWindow.lean).

## Overview

For incident relative wave vector K the kinetic energy change has a term
linear in the transfer and another quadratic in it. The linear terms
cancel for two opposite transfers. Thus at least one of the two nearest
sites on any axis has a positive energy gap.

Outside a cube through R the quadratic term dominates when R is at least
four times the incident wave number. Within the cube through Q/4 the
transfer has length at most Q if the spacing is small enough. The two
estimates bound the gaps on the difference of these cubes.

## Key results

* `transferGap_outer_lower` gives a positive lower bound outside the cube
  through R.
* `transferGap_inner_upper` bounds the gap by a multiple of Q² inside the
  cube through Q/4.
* `transferGap_add_neg` evaluates the sum of two opposite gaps.
* `exists_pos_transferGap_of_covers` finds a retained transfer of positive
  gap even at zero incident momentum.

## Hypotheses

The gap estimates use positive reduced mass μ and lattice spacing h.
The lower bound requires R > 0 and 4‖K‖ ≤ R. The upper bound uses h ≤ Q/4
and ‖K‖ ≤ Q. For existence it suffices to cover every nonzero transfer of
length at most Q with Q ≥ h.

### `PhyslibColdAtoms.Mixtures.Contact.transferGap_outer_lower`

At sites outside the rounded cube through R the gap is at least half
the kinetic energy at wave number R.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.transferGap_outer_lower {μ h R : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} {q : Fin 3 → ℤ} (hμ : 0 < μ) (hh : 0 < h) (hR : 0 < R)
  (hK : 4 * ‖K‖ ≤ R) (hq : q ∉ PhyslibColdAtoms.BoxSum.cutoffCube h R) :
  ↑Constants.ℏ ^ 2 * R ^ 2 / (4 * μ) ≤ PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h q
```

Hypotheses:

- `hμ : 0 < μ`
- `hh : 0 < h`
- `hR : 0 < R`
- `hK : 4 * ‖K‖ ≤ R`
- `hq : q ∉ PhyslibColdAtoms.BoxSum.cutoffCube h R`

### `PhyslibColdAtoms.Mixtures.Contact.transferGap_inner_upper`

Inside the rounded cube through Q/4 the final wave number is at most
2Q if the initial wave number is at most Q.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.transferGap_inner_upper {μ h Q : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} {q : Fin 3 → ℤ} (hμ : 0 < μ) (hh : 0 < h)
  (hmesh : h ≤ Q / 4) (hK : ‖K‖ ≤ Q) (hq : q ∈ PhyslibColdAtoms.BoxSum.cutoffCube h (Q / 4)) :
  PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h q ≤ 2 * ↑Constants.ℏ ^ 2 / μ * Q ^ 2
```

Hypotheses:

- `hμ : 0 < μ`
- `hh : 0 < h`
- `hmesh : h ≤ Q / 4`
- `hK : ‖K‖ ≤ Q`
- `hq : q ∈ PhyslibColdAtoms.BoxSum.cutoffCube h (Q / 4)`

### `PhyslibColdAtoms.Mixtures.Contact.transferGap_add_neg`

**Opposite transfers.** Their energy gaps add to twice the kinetic
energy of the transfer, independently of the incident motion.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.transferGap_add_neg (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (h : ℝ) (q : Fin 3 → ℤ) :
  PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h q +
      PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h (-q) =
    ↑Constants.ℏ ^ 2 * ‖PhyslibColdAtoms.BoxSum.point h q‖ ^ 2 / μ
```

### `PhyslibColdAtoms.Mixtures.Contact.exists_pos_transferGap_of_covers`

Covering just the first shell of axial neighbours already gives a
transfer of strictly positive gap for any incident relative wave vector.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_pos_transferGap_of_covers {μ h Q : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} {S : Finset (Fin 3 → ℤ)} (hμ : 0 < μ) (hh : 0 < h)
  (hQ : h ≤ Q) (hS : PhyslibColdAtoms.BoxSum.Covers h Q S) :
  ∃ q ∈ S, 0 < PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h q
```

Hypotheses:

- `hμ : 0 < μ`
- `hh : 0 < h`
- `hQ : h ≤ Q`
- `hS : PhyslibColdAtoms.BoxSum.Covers h Q S`
