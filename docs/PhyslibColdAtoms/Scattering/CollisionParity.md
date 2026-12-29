# Opposite momenta throughout a collision

Module `PhyslibColdAtoms.Scattering.CollisionParity`, source [`PhyslibColdAtoms/Scattering/CollisionParity.lean`](../../../PhyslibColdAtoms/Scattering/CollisionParity.lean).

## Overview

A central potential respects every rotation and reflection. This holds at each time for
the wave in space and its measured momentum amplitudes. In particular an even incoming
amplitude gives equal amplitudes at opposite momenta throughout the collision. This
symmetry can hold long before the momentum distribution settles.

## Key results

* `LongTail.flight_turn` and `LongTail.measuredFlight_turn` give the transformation laws
  in space and momentum for any square-integrable input.
* `LongTail.measuredFlight_even_ae` gives parity at each time for an almost everywhere
  even input. `LongTail.measuredFlight_even` specialises this to continuous packets.
* `LongTail.norm_measuredFlight` shows that the measured amplitudes retain the full
  L² norm of the incident state. `LongTail.norm_measuredFlight_sub` gives the distance
  between the measurements of any two states.
* `LongTail.even_trial_all_times` gives a violation at 85% efficiency for every input
  within a seventh of the norm of a nonzero even input.

## Hypotheses

A central potential bounded outside its core, with `|U(r)| ≤ D/r⁶` beyond some radius,
and a positive kinetic coefficient. The conclusions concern each time separately.
Equalities of L² representatives hold up to a set of measure zero.

### `PhyslibColdAtoms.Scattering.LongTail.waveInSpace_turn`

The two directions in each partial wave enter only through their relative angle.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.waveInSpace_turn (L : PhyslibColdAtoms.Scattering.LongTail)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3) (k : ℝ)
  (e x : PhyslibColdAtoms.Scattering.Space3) : L.waveInSpace k (T e) (T x) = L.waveInSpace k e x
```

### `PhyslibColdAtoms.Scattering.LongTail.wholePacket_turn`

Simultaneously turning every incident momentum turns the entire wave, including
the region where it vanishes inside the hard core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.wholePacket_turn (L : PhyslibColdAtoms.Scattering.LongTail)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  L.wholePacket (fun K => φ (T K)) c t x = L.wholePacket φ c t (T x)
```

### `PhyslibColdAtoms.Scattering.LongTail.flight_turn`

The full collision in space commutes with any orthogonal change of frame.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.flight_turn {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R c : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  (PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t)
      ((PhyslibColdAtoms.Scattering.turnedOp T) g) =
    (PhyslibColdAtoms.Scattering.turnedOp T)
      ((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) g)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.measuredFlight_turn`

A change of frame acts on the measured amplitudes at every time.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.measuredFlight_turn {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R c : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t
      ((PhyslibColdAtoms.Scattering.turnedOp T) g) =
    (PhyslibColdAtoms.Scattering.turnedOp T)
      (PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.measuredFlight_even_ae`

An even square-integrable beam has even measured momentum amplitudes at every time.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.measuredFlight_even_ae
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R c : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (he : ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3), ↑↑g (-K) = ↑↑g K) :
  ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
    ↑↑(PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g) (-K) =
      ↑↑(PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g) K
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `he : ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3), ↑↑g (-K) = ↑↑g K`

### `PhyslibColdAtoms.Scattering.LongTail.measuredFlight_even`

Pointwise parity of a continuous packet suffices for parity of the measurement.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.measuredFlight_even {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R c k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (t : ℝ) {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (he : ∀ (K : PhyslibColdAtoms.Scattering.Space3), φ (-K) = φ K) :
  ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
    ↑↑(PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t
              (MeasureTheory.MemLp.toLp φ ⋯))
        (-K) =
      ↑↑(PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t
              (MeasureTheory.MemLp.toLp φ ⋯))
        K
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `he : ∀ (K : PhyslibColdAtoms.Scattering.Space3), φ (-K) = φ K`

### `PhyslibColdAtoms.Scattering.LongTail.norm_measuredFlight`

Measuring all relative momenta preserves the incident norm throughout the flight.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_measuredFlight {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R c : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ‖PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g‖ = ‖g‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.norm_measuredFlight_sub`

The momentum measurement retains the distance between two incident states.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_measuredFlight_sub
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R c : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f g : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ‖PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t f -
        PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g‖ =
    ‖f - g‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.even_trial_all_times`

An even input already supplies the two equal branches at every time.
A nearby input need not itself be even.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.even_trial_all_times {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R c : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  {f g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (he : ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3), ↑↑f (-K) = ↑↑f K) (hn : 0 < ‖f‖)
  (hg : ‖g - f‖ ≤ ‖f‖ / 7) :
  2 <
    PhyslibColdAtoms.Scattering.oppositeTrialS
      (PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `he : ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3), ↑↑f (-K) = ↑↑f K`
- `hn : 0 < ‖f‖`
- `hg : ‖g - f‖ ≤ ‖f‖ / 7`
