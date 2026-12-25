# A Gaussian packet in a collision

Module `PhyslibColdAtoms.Scattering.GaussianPacket`, source [`PhyslibColdAtoms/Scattering/GaussianPacket.lean`](../../../PhyslibColdAtoms/Scattering/GaussianPacket.lean).

## Overview

A Gaussian packet `φ(K) = e^{-s²|K - K₀|²} e^{-iK·x₀}` has wave numbers down to zero and up to any size, so it
is not one of the packets on a range of energies. It is square integrable, and the results for all
square-integrable amplitudes hold for it, with the same formulas.

## Key results

* `freeFlight_ae_eq` : the free packet of a continuous, integrable and square-integrable amplitude is the
  integral `∫ φ(K) e^{iK·x} e^{-ic|K|²t} dK`.
* `gaussianPacket`, `gaussianPacket_facts` : the Gaussian amplitude is continuous, integrable and square integrable.
* `LongTail.gaussian_after` : **a Gaussian packet after a collision**: the free packet with the amplitudes
  `φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`.
* `LongTail.IsFlight.eq_of_gaussian_start` : **no other solution starts as this Gaussian packet**.

## Hypotheses

Those of `AllPackets` for the potential: a core with the wave zero on it, a bounded potential, and
`|U| ≤ D/r⁶` from some distance on. The width `s` is positive.

### `PhyslibColdAtoms.Scattering.freeFlight_ae_eq`

**The free packet is given by its integral** for a continuous amplitude that is integrable and square
integrable.

```lean
theorem PhyslibColdAtoms.Scattering.freeFlight_ae_eq {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hφ : Continuous φ) (h1 : MeasureTheory.Integrable φ MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) (c t : ℝ) :
  ↑↑((PhyslibColdAtoms.Scattering.freeFlight c t)
          (MeasureTheory.MemLp.toLp φ h2)) =ᵐ[MeasureTheory.volume]
    PhyslibColdAtoms.Scattering.freePacket φ c t
```

Hypotheses:

- `hφ : Continuous φ`
- `h1 : MeasureTheory.Integrable φ MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.gaussianPacket`

**A Gaussian packet** about the wave vector `K₀` and the place `x₀`, with the width `s` in space.

```lean
def PhyslibColdAtoms.Scattering.gaussianPacket (s : ℝ) (K₀ x₀ K : PhyslibColdAtoms.Scattering.Space3) :
  ℂ
```

Definition:

```lean
noncomputable def gaussianPacket (s : ℝ) (K₀ x₀ K : Space3) : ℂ :=
  Real.exp (-(s ^ 2 * ‖K - K₀‖ ^ 2)) * Complex.exp (-(Complex.I * (inner ℝ K x₀ : ℝ)))
```

### `PhyslibColdAtoms.Scattering.gaussianPacket_facts`

It is continuous, integrable and square integrable.

```lean
theorem PhyslibColdAtoms.Scattering.gaussianPacket_facts {s : ℝ} (hs : 0 < s)
  (K₀ x₀ : PhyslibColdAtoms.Scattering.Space3) :
  Continuous (PhyslibColdAtoms.Scattering.gaussianPacket s K₀ x₀) ∧
    MeasureTheory.Integrable (PhyslibColdAtoms.Scattering.gaussianPacket s K₀ x₀)
        MeasureTheory.volume ∧
      MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.gaussianPacket s K₀ x₀) 2
        MeasureTheory.volume
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibColdAtoms.Scattering.gaussian`

The Gaussian packet among the square-integrable amplitudes.

```lean
def PhyslibColdAtoms.Scattering.gaussian {s : ℝ} (hs : 0 < s)
  (K₀ x₀ : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def gaussian {s : ℝ} (hs : 0 < s) (K₀ x₀ : Space3) : SquareIntegrable :=
  (gaussianPacket_facts hs K₀ x₀).2.2.toLp _
```

### `PhyslibColdAtoms.Scattering.LongTail.gaussian_after`

**A Gaussian packet after a collision** has the amplitudes `φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`:
the colliding packet approaches the free packet with these amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.gaussian_after {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R s : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (hs : 0 < s) (K₀ x₀ : PhyslibColdAtoms.Scattering.Space3) :
  ∃ θ,
    ↑↑θ =ᵐ[MeasureTheory.volume] L.outMomenta (PhyslibColdAtoms.Scattering.gaussianPacket s K₀ x₀) ∧
      Filter.Tendsto
        (fun t =>
          ‖(PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t)
                (PhyslibColdAtoms.Scattering.gaussian hs K₀ x₀) -
              (PhyslibColdAtoms.Scattering.freeFlight c t) θ‖)
        Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hs : 0 < s`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_gaussian_start`

**No other solution starts as this Gaussian packet**: a solution that approaches the free Gaussian packet
long before the collision is the colliding packet with these amplitudes at every time.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_gaussian_start
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R s : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΨ : L.IsFlight c Ψ) (hc : 0 < c) (hs : 0 < s) (K₀ x₀ : PhyslibColdAtoms.Scattering.Space3)
  (h0 :
    Filter.Tendsto
      (fun t =>
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
          ‖Ψ t x -
                PhyslibColdAtoms.Scattering.freePacket
                  (PhyslibColdAtoms.Scattering.gaussianPacket s K₀ x₀) c t x‖ ^
            2)
      Filter.atBot (nhds 0))
  (t : ℝ) :
  ∀ᵐ (x : PhyslibColdAtoms.Scattering.Space3),
    L.core < ‖x‖ →
      Ψ t x =
        ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t)
                (PhyslibColdAtoms.Scattering.gaussian hs K₀ x₀))
          x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hΨ : L.IsFlight c Ψ`
- `hc : 0 < c`
- `hs : 0 < s`
- `h0 : Filter.Tendsto (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - PhyslibColdAtoms.Scattering.freePacket (PhyslibColdAtoms.Scattering.gaussianPacket s K₀ x₀) c t x‖ ^ 2) Filter.atBot (nhds 0)`
