# A Bell measurement during the settling of a collision

Module `PhyslibColdAtoms.Scattering.CollisionClock`, source [`PhyslibColdAtoms/Scattering/CollisionClock.lean`](../../../PhyslibColdAtoms/Scattering/CollisionClock.lean).

## Overview

At a finite time, take the Fourier transform of the actual interacting wave.
Group the momenta `K` and `-K` into pairs labelled by the positive half-space.
Their free phases agree, even when the wave number varies. The distance from
the asymptotic packet in the freely rotating frame therefore controls the Bell
measurement on the uncorrected momentum amplitudes.

## Key results

* `LongTail.measuredFlight_comparison` restores the free phase on the target packet.
* `LongTail.oppositeTrialS_of_settled` transfers the norm tolerance to the
  laboratory momentum measurement.
* `LongTail.collision_trial` gives a sufficient time in terms of the scattering
  rate, two radial derivatives, and the incoming norm. The incoming packet
  may differ from the nominal one by up to `1/56` in relative norm.
* `LongTail.even_beam_trial` applies the result to a smooth even incoming beam.

## Hypotheses

A single pair at fixed total momentum with a square-integrable relative packet.
The nominal final packet is even. The analysers mix opposite momenta with the
same settings throughout, with independent equal detection efficiency of 85%
and missed atoms assigned `+1`. These are ideal momentum measurements. A
laser sequence or a finite detector response time would need a separate model.

### `PhyslibColdAtoms.Scattering.LongTail.measuredFlight`

The relative momentum state measured at time `t`. No free phase is removed.

```lean
def PhyslibColdAtoms.Scattering.LongTail.measuredFlight {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R c : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) : PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def measuredFlight (t : ℝ) (g : SquareIntegrable) : SquareIntegrable :=
  (memLp_momenta (Lp.memLp (flight hR hD hc t g))).toLp _
```

### `PhyslibColdAtoms.Scattering.LongTail.measuredFlight_comparison`

Restoring the free phase to a comparison packet preserves its norm and
turns the error in the rotating frame into the laboratory momentum error.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.measuredFlight_comparison
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R c : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hθ : MeasureTheory.MemLp θ 2 MeasureTheory.volume) (t : ℝ) :
  have F := fun k => PhyslibColdAtoms.Scattering.energyPhase c t ‖k‖ * θ k;
  ∃ (hm : MeasureTheory.MemLp F 2 MeasureTheory.volume),
    ‖MeasureTheory.MemLp.toLp F hm‖ = ‖MeasureTheory.MemLp.toLp θ hθ‖ ∧
      ‖PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g -
            MeasureTheory.MemLp.toLp F hm‖ =
        ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t g - MeasureTheory.MemLp.toLp θ hθ‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hθ : MeasureTheory.MemLp θ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.LongTail.oppositeTrialS_of_settled`

The finite-time momentum measurement violates the CHSH bound when the
settled state is within one seventh of an even, nonzero reference packet.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.oppositeTrialS_of_settled
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R c t : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hθ : MeasureTheory.MemLp θ 2 MeasureTheory.volume)
  (he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), θ (-k) = θ k)
  (hp : 0 < ‖MeasureTheory.MemLp.toLp θ hθ‖)
  (h :
    ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t g - MeasureTheory.MemLp.toLp θ hθ‖ ≤
      ‖MeasureTheory.MemLp.toLp θ hθ‖ / 7) :
  0 < ‖PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g‖ ∧
    2 <
      PhyslibColdAtoms.Scattering.oppositeTrialS
        (PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hθ : MeasureTheory.MemLp θ 2 MeasureTheory.volume`
- `he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), θ (-k) = θ k`
- `hp : 0 < ‖MeasureTheory.MemLp.toLp θ hθ‖`
- `h : ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t g - MeasureTheory.MemLp.toLp θ hθ‖ ≤ ‖MeasureTheory.MemLp.toLp θ hθ‖ / 7`

### `PhyslibColdAtoms.Scattering.LongTail.collision_trial`

A time threshold for a collision and a neighbourhood of its incoming state.
The actual state `g` can be asymmetric. Only the final state of the nominal input
`f` needs to be even.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.collision_trial {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R c k₁ k₂ M t : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  {f g : PhyslibColdAtoms.Scattering.SquareIntegrable} {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hθ : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (hm : PhyslibColdAtoms.Scattering.RayBounds M θ)
  (he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), θ (-k) = θ k)
  (hf :
    (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f =
      MeasureTheory.MemLp.toLp θ ⋯)
  (hn : 0 < ‖f‖) (hg : ‖g - f‖ ≤ ‖f‖ / 56) (ht : 0 < t)
  (hT : 8 * L.settlingRate R D c k₁ k₂ * M ≤ t * ‖f‖) :
  ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f -
          (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f‖ ≤
      ‖f‖ / 8 ∧
    0 < ‖PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g‖ ∧
      2 <
        PhyslibColdAtoms.Scattering.oppositeTrialS
          (PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hθ : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hm : PhyslibColdAtoms.Scattering.RayBounds M θ`
- `he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), θ (-k) = θ k`
- `hf : (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f = MeasureTheory.MemLp.toLp θ ⋯`
- `hn : 0 < ‖f‖`
- `hg : ‖g - f‖ ≤ ‖f‖ / 56`
- `ht : 0 < t`
- `hT : 8 * L.settlingRate R D c k₁ k₂ * M ≤ t * ‖f‖`

### `PhyslibColdAtoms.Scattering.LongTail.even_beam_trial`

For a smooth even incoming beam, the asymptotic state is even as well.
Here the coefficient and derivative bound use the outgoing amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.even_beam_trial {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R c k₁ k₂ M t : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hφ : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hm : PhyslibColdAtoms.Scattering.RayBounds M (L.outMomenta φ))
  (he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), φ (-k) = φ k)
  (hn : 0 < ‖MeasureTheory.MemLp.toLp φ ⋯‖) (ht : 0 < t)
  (hT : 8 * L.settlingRate R D c k₁ k₂ * M ≤ t * ‖MeasureTheory.MemLp.toLp φ ⋯‖) :
  2 <
    PhyslibColdAtoms.Scattering.oppositeTrialS
      (PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t
        (MeasureTheory.MemLp.toLp φ ⋯))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hφ : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hm : PhyslibColdAtoms.Scattering.RayBounds M (L.outMomenta φ)`
- `he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), φ (-k) = φ k`
- `hn : 0 < ‖MeasureTheory.MemLp.toLp φ ⋯‖`
- `ht : 0 < t`
- `hT : 8 * L.settlingRate R D c k₁ k₂ * M ≤ t * ‖MeasureTheory.MemLp.toLp φ ⋯‖`
