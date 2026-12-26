# A collision keeps the angular momentum, so its wave is smooth across the angles

Module `PhyslibColdAtoms.Scattering.AngularMomentum`, source [`PhyslibColdAtoms/Scattering/AngularMomentum.lean`](../../../PhyslibColdAtoms/Scattering/AngularMomentum.lean).

## Overview

The potential depends only on the distance, so a turned beam scatters into the turned final momenta. This is the conservation of the
angular momentum. If a small turn changes the beam by little, it changes the final momenta by little. No sum over partial waves with a power of `l`
is needed, which a slope of each `P_l` would bring in. Together with the slopes along each ray (`MomentaSlopes`) the final momenta of a smooth beam change
by at most `C M |K - K'|` between any two momenta.

## Key results

* `LongTail.outMomenta_turn` : **a turned beam gives the turned final momenta**.
* `exists_turn_to` : a turn that takes one direction to another and moves no other direction by more than four times as much.
* `LongTail.exists_outMomenta_le` : the final momenta are at most a constant times the largest amplitude of the beam.
* `LongTail.exists_outMomenta_lipschitz` : **the final momenta of a smooth beam change by at most `C M |K - K'|`**.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on, and the beam has wave numbers from `k₁ > 0` to `k₂`. The constants are
shown to exist. They aren't worked out as numbers.

## A. Small turns

### `PhyslibColdAtoms.Scattering.halfTurn_apply`

The turn by a half around the line of a unit vector.

```lean
theorem PhyslibColdAtoms.Scattering.halfTurn_apply {m : PhyslibColdAtoms.Scattering.Space3} (hm : ‖m‖ = 1)
  (x : PhyslibColdAtoms.Scattering.Space3) : (ℝ ∙ m).reflection x = (2 * inner ℝ m x) • m - x
```

Hypotheses:

- `hm : ‖m‖ = 1`

### `PhyslibColdAtoms.Scattering.exists_turn_to`

**A small turn from one direction to another** moves every vector by little.

```lean
theorem PhyslibColdAtoms.Scattering.exists_turn_to (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∃ T, T ↑n = ↑n' ∧ ∀ (x : PhyslibColdAtoms.Scattering.Space3), ‖T x - x‖ ≤ 4 * ‖↑n - ↑n'‖ * ‖x‖
```

## B. A turned beam

### `PhyslibColdAtoms.Scattering.IsPacket.turned`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.turned {k₁ k₂ : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ fun K => φ (T K)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.IsPacket.sub`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.sub {k₁ k₂ : ℝ} {φ χ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ fun K => φ K - χ K
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ`

### `PhyslibColdAtoms.Scattering.LongTail.ampAt_turn`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.ampAt_turn (L : PhyslibColdAtoms.Scattering.LongTail)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3) (k : ℝ)
  (e x : PhyslibColdAtoms.Scattering.Space3) : L.ampAt k (T e) (T x) = L.ampAt k e x
```

### `PhyslibColdAtoms.Scattering.LongTail.outMomenta_turn`

**A turned beam gives the turned final momenta**: the collision keeps the angular momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.outMomenta_turn (L : PhyslibColdAtoms.Scattering.LongTail)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (K : PhyslibColdAtoms.Scattering.Space3) :
  L.outMomenta (fun K => φ (T K)) K = L.outMomenta φ (T K)
```

### `PhyslibColdAtoms.Scattering.LongTail.outMomenta_sub`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.outMomenta_sub {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  {φ χ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : Continuous φ) (h' : Continuous χ)
  (K : PhyslibColdAtoms.Scattering.Space3) :
  L.outMomenta (fun K => φ K - χ K) K = L.outMomenta φ K - L.outMomenta χ K
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : Continuous φ`
- `h' : Continuous χ`

### `PhyslibColdAtoms.Scattering.LongTail.exists_outMomenta_le`

The final momenta are at most a constant times the largest amplitude of the beam.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_outMomenta_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {B : ℝ},
        PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ →
          (∀ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖ ≤ B) →
            ∀ (K : PhyslibColdAtoms.Scattering.Space3), ‖L.outMomenta φ K‖ ≤ C * B
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

## C. Between any two momenta

### `PhyslibColdAtoms.Scattering.LongTail.exists_outMomenta_lipschitz`

**The final momenta of a smooth beam are smooth in all directions.** `M` bounds the beam, its two slopes along each ray, and how much it changes between two momenta.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_outMomenta_lipschitz
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M : ℝ},
        PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ →
          PhyslibColdAtoms.Scattering.RayBounds M φ →
            (∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖φ K - φ K'‖ ≤ M * ‖K - K'‖) →
              ∀ (K K' : PhyslibColdAtoms.Scattering.Space3),
                ‖L.outMomenta φ K - L.outMomenta φ K'‖ ≤ C * M * ‖K - K'‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
