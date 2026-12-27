# The share of the settling error in a transverse ball

Module `PhyslibColdAtoms.Scattering.BallSymmetry`, source [`PhyslibColdAtoms/Scattering/BallSymmetry.lean`](../../../PhyslibColdAtoms/Scattering/BallSymmetry.lean).

## Overview

The shell beam, its measured momenta and its freely propagated outgoing state
are invariant under every orthogonal change of frame. Each rotated copy of the
selected ball therefore carries the same integral of the squared error. If
48 such balls are disjoint, at most one forty-eighth of the full squared
error lies in the selected ball.

## Key results

* `sphereMeasurement_invariant` gives invariance at every time, including
  during the collision.
* `radial_restriction_bound` bounds the error in the first transverse region
  using a packing of congruent balls.

## Hypotheses

The incident packet is `shellBeam` and the scatterer is a unit hard sphere.
The estimate assumes a family of 48 orthogonal maps whose images of
`transverseRegion` are pairwise disjoint.

### `PhyslibColdAtoms.Scattering.sphereMeasurement_invariant`

All orthogonal changes of frame preserve the measured momentum amplitudes
of the radial input, up to a null set for each map and time.

```lean
theorem PhyslibColdAtoms.Scattering.sphereMeasurement_invariant (t : ℝ)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3) :
  ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
    ↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput)
        (T K) =
      ↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput) K
```

### `PhyslibColdAtoms.Scattering.integral_disjoint_copies`

A nonnegative integrable density invariant under orthogonal maps
has the same integral over each image. Summing over finitely many
disjoint copies bounds their total contribution by the full integral.

```lean
theorem PhyslibColdAtoms.Scattering.integral_disjoint_copies.{u_1} {ι : Type u_1} [Fintype ι]
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hi : MeasureTheory.Integrable g MeasureTheory.volume)
  (hp : ∀ (K : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g K)
  (he :
    ∀ (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3),
      ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3), g (T K) = g K)
  {A : Set PhyslibColdAtoms.Scattering.Space3} (ha : MeasurableSet A)
  (T : ι → PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (h : Set.univ.PairwiseDisjoint fun i => ⇑(T i) '' A) :
  ↑(Fintype.card ι) * ∫ (K : PhyslibColdAtoms.Scattering.Space3) in A, g K ≤
    ∫ (K : PhyslibColdAtoms.Scattering.Space3), g K
```

Hypotheses:

- `hi : MeasureTheory.Integrable g MeasureTheory.volume`
- `hp : ∀ (K : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g K`
- `he : ∀ (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3), ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3), g (T K) = g K`
- `ha : MeasurableSet A`
- `h : Set.univ.PairwiseDisjoint fun i => ⇑(T i) '' A`

### `PhyslibColdAtoms.Scattering.radial_restriction_bound`

If 48 orthogonal images of the transverse ball are disjoint, its squared
error is at most the full squared error divided by 48.

```lean
theorem PhyslibColdAtoms.Scattering.radial_restriction_bound (t : ℝ)
  (T : Fin 48 → PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (h : Set.univ.PairwiseDisjoint fun i => ⇑(T i) '' PhyslibColdAtoms.Scattering.transverseRegion) :
  have S := PhyslibColdAtoms.Scattering.hardSphere 1 ⋯;
  have L := PhyslibColdAtoms.Scattering.LongTail.ofShortRange S;
  ∫ (K : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.transverseRegion,
      ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput)
              K -
            PhyslibColdAtoms.Scattering.energyPhase 1 t ‖K‖ *
              L.outMomenta PhyslibColdAtoms.Scattering.shellBeam K‖ ^
        2 ≤
    PhyslibColdAtoms.Scattering.shellDistance t ^ 2 / 48
```

Hypotheses:

- `h : Set.univ.PairwiseDisjoint fun i => ⇑(T i) '' PhyslibColdAtoms.Scattering.transverseRegion`
