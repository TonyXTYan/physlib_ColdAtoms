# How fast the wave of a collision settles

Module `PhyslibColdAtoms.Scattering.SettlingRate`, source [`PhyslibColdAtoms/Scattering/SettlingRate.lean`](../../../PhyslibColdAtoms/Scattering/SettlingRate.lean).

## Overview

After a collision the momenta settle to those that the scattering operator gives. Here is how fast. The free packet with the
final momenta, set to zero near the core, solves the equation of motion of the two atoms up to a source that falls like
`1/t²` (`CutPacket`). From the time `t` on the source adds up to at most `C M/t`, and this bounds the distance of the exact
wave from its final momenta (`SourcedMotion`).

## Key results

* `LongTail.cutWave` : the free packet, set to zero near the core.
* `LongTail.norm_settled_sub_le` gives the coefficient `LongTail.settlingRate` explicitly in terms
  of the weighted cutoff derivatives, the potential bounds, the wave number interval and the free dispersion.
  The cutoff and both derivative bounds are explicit functions of the radii.
* `LongTail.norm_settled_sub_le_add` allows the final momenta to differ from this packet.
* `LongTail.exists_settling_rate` : **the momenta settle at least as fast as `1/t`**.
* `LongTail.exists_settling_rate_add` : the same for final momenta that come close to such a packet.

## Hypotheses

A core with the wave zero on it, a bounded potential, and `|U| ≤ D/r⁶` from some distance on. The final momenta have wave numbers
from `k₁ > 0` to `k₂` and two bounded slopes along each ray, `RayBounds`. `MomentaSlopes` shows
that a beam with two such slopes gives such momenta.

## A. The free packet, set to zero near the core

### `PhyslibColdAtoms.Scattering.LongTail.memLp_cut_mul`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_cut_mul {a b : ℝ} (ha : 0 < a) (hab : a < b)
  {f : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
  MeasureTheory.MemLp (fun x => PhyslibColdAtoms.Scattering.coreCut ha hab x * f x) 2
    MeasureTheory.volume
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
- `hf : MeasureTheory.MemLp f 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.LongTail.cutWave`

**The free packet, set to zero near the core**, as a wave of the two atoms.

```lean
def PhyslibColdAtoms.Scattering.LongTail.cutWave {a b k₁ k₂ : ℝ} (ha : 0 < a) (hab : a < b)
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (L : PhyslibColdAtoms.Scattering.LongTail) (c t : ℝ) : PhyslibColdAtoms.Scattering.Waves L.core
```

Definition:

```lean
noncomputable def cutWave (L : LongTail) (c t : ℝ) : Waves L.core :=
  (memLp_beyond (memLp_cut_mul ha hab (memLp_freePacket (c := c) h t)) L.core).toLp _
```

### `PhyslibColdAtoms.Scattering.LongTail.norm_toLp_beyond_le`

The norm of a wave from the integral over all of space.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_toLp_beyond_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {f g : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : MeasureTheory.MemLp f 2 (PhyslibColdAtoms.Scattering.beyondCore L.core))
  (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume)
  (hfg : ∀ (x : PhyslibColdAtoms.Scattering.Space3), ‖f x‖ ≤ ‖g x‖) {B : ℝ} (B0 : 0 ≤ B)
  (hB : ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖g x‖ ^ 2 ≤ B ^ 2) :
  ‖MeasureTheory.MemLp.toLp f hf‖ ≤ B
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 (PhyslibColdAtoms.Scattering.beyondCore L.core)`
- `hg : MeasureTheory.MemLp g 2 MeasureTheory.volume`
- `hfg : ∀ (x : PhyslibColdAtoms.Scattering.Space3), ‖f x‖ ≤ ‖g x‖`
- `B0 : 0 ≤ B`
- `hB : ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖g x‖ ^ 2 ≤ B ^ 2`

### `PhyslibColdAtoms.Scattering.LongTail.hasDerivAt_cutWave`

Its slope in time.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.hasDerivAt_cutWave {L : PhyslibColdAtoms.Scattering.LongTail}
  {a b c k₁ k₂ : ℝ} (ha : 0 < a) (hab : a < b) {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) (hc : 0 < c) (t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.LongTail.cutWave ha hab h L c)
    (-(Complex.I * ↑c) •
      MeasureTheory.MemLp.toLp
        (fun x =>
          PhyslibColdAtoms.Scattering.coreCut ha hab x *
            PhyslibColdAtoms.Scattering.freePacket (PhyslibColdAtoms.Scattering.energyAmp θ) c t x)
        ⋯)
    t
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.memLp_laplacian_freePacket`

The curvature of the free packet is square integrable.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_laplacian_freePacket {c k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (t : ℝ) :
  MeasureTheory.MemLp (Laplacian.laplacian (PhyslibColdAtoms.Scattering.freePacket θ c t)) 2
    MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.LongTail.cutWave_eq_resolvent`

The energy of the cut packet.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.cutWave_eq_resolvent {L : PhyslibColdAtoms.Scattering.LongTail}
  {a b c k₁ k₂ : ℝ} (ha : 0 < a) (hab : a < b) {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) (hca : L.core < a) (t : ℝ) :
  ∃ g,
    PhyslibColdAtoms.Scattering.LongTail.cutWave ha hab h L c t = L.energyOn.resolvent g ∧
      ↑↑g =ᵐ[PhyslibColdAtoms.Scattering.beyondCore L.core] fun x =>
        PhyslibColdAtoms.Scattering.coreCut ha hab x *
              PhyslibColdAtoms.Scattering.energyOf L.lifted
                (PhyslibColdAtoms.Scattering.freePacket θ c t) x -
            2 *
              ∑ i,
                (fderiv ℝ (PhyslibColdAtoms.Scattering.coreCut ha hab) x)
                    (PhyslibColdAtoms.Scattering.axis i) *
                  (fderiv ℝ (PhyslibColdAtoms.Scattering.freePacket θ c t) x)
                    (PhyslibColdAtoms.Scattering.axis i) -
          Laplacian.laplacian (PhyslibColdAtoms.Scattering.coreCut ha hab) x *
            PhyslibColdAtoms.Scattering.freePacket θ c t x
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hca : L.core < a`

## B. The rate

### `PhyslibColdAtoms.Scattering.LongTail.flightBound`

The source estimate integrated over the rest of the flight uses the norm of `farOut`
outside the core. The error from cutting off the free packet uses its norm in all of space.
The cut runs from one unit to two units beyond the core.

```lean
def PhyslibColdAtoms.Scattering.LongTail.flightBound (L : PhyslibColdAtoms.Scattering.LongTail)
  (R D c k₁ k₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def flightBound (L : LongTail) (R D c k₁ k₂ : ℝ) : ℝ :=
  let B := L.sourceBound R D c k₁ k₂ (a := L.core + 1) (b := L.core + 2)
    (by linarith [L.core_nonneg]) (by linarith)
  let mr : MemLp farOut 2 (beyondCore L.core) := memLp_farOut.mono_measure Measure.restrict_le_self
  |c| * B * ‖mr.toLp farOut‖ + B * ‖memLp_farOut.toLp farOut‖
```

### `PhyslibColdAtoms.Scattering.LongTail.flightBound_nonneg`

The spatial comparison coefficient is nonnegative.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.flightBound_nonneg (L : PhyslibColdAtoms.Scattering.LongTail)
  (R D c k₁ k₂ : ℝ) : 0 ≤ L.flightBound R D c k₁ k₂
```

### `PhyslibColdAtoms.Scattering.LongTail.settlingRate`

The coefficient of `M/t` for the distance to the final momenta. For `t ≥ 1` both
terms of the flight bound fall at least as fast as `1/t`. The volume term also covers
`0 < t < 1`. The only cutoff data needed are the explicit bounds in `coreCutBound`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.settlingRate (L : PhyslibColdAtoms.Scattering.LongTail)
  (R D c k₁ k₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def settlingRate (L : LongTail) (R D c k₁ k₂ : ℝ) : ℝ :=
  2 * L.flightBound R D c k₁ k₂ / waveNorm + 2 * √(volume.real (shell k₁ k₂))
```

### `PhyslibColdAtoms.Scattering.LongTail.settlingRate_nonneg`

The momentum comparison coefficient is nonnegative.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.settlingRate_nonneg (L : PhyslibColdAtoms.Scattering.LongTail)
  (R D c k₁ k₂ : ℝ) : 0 ≤ L.settlingRate R D c k₁ k₂
```

### `PhyslibColdAtoms.Scattering.LongTail.norm_settled_sub_packet`

The distance of the momenta from their final values is the one of the wave from the free packet with these.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_settled_sub_packet
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) :
  ‖(PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f -
        MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.freePacket θ c t) ⋯‖ =
    PhyslibColdAtoms.Scattering.waveNorm *
      ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f - MeasureTheory.MemLp.toLp θ ⋯‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.LongTail.norm_settled_sub_le`

The distance to the final momenta at every positive time, with the coefficient
given by `settlingRate` for the specified potential bounds and wave number interval.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_settled_sub_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M t : ℝ}
  {f : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (hθ : PhyslibColdAtoms.Scattering.RayBounds M θ) (ht : 0 < t)
  (hf :
    (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f =
      MeasureTheory.MemLp.toLp θ ⋯) :
  ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f -
        (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f‖ ≤
    L.settlingRate R D c k₁ k₂ * M / t
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hθ : PhyslibColdAtoms.Scattering.RayBounds M θ`
- `ht : 0 < t`
- `hf : (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f = MeasureTheory.MemLp.toLp θ ⋯`

### `PhyslibColdAtoms.Scattering.LongTail.exists_settling_rate`

**How fast a collision settles.** At the time `t` the momenta are within `C M/t` of the final ones. `C` depends on the potential and the
range of the wave numbers, and `M` bounds the final amplitude and its two slopes along each ray.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_settling_rate {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M t : ℝ}
        {f : PhyslibColdAtoms.Scattering.SquareIntegrable}
        (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ),
        PhyslibColdAtoms.Scattering.RayBounds M θ →
          0 < t →
            (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f =
                MeasureTheory.MemLp.toLp θ ⋯ →
              ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f -
                    (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f‖ ≤
                C * M / t
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.norm_settled_sub_le_add`

For an approximate final packet, the error of approximation enters twice.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_settled_sub_le_add
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M t : ℝ}
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (hθ : PhyslibColdAtoms.Scattering.RayBounds M θ) (ht : 0 < t) :
  ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f -
        (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f‖ ≤
    L.settlingRate R D c k₁ k₂ * M / t +
      2 *
        ‖(PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f -
            MeasureTheory.MemLp.toLp θ ⋯‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hθ : PhyslibColdAtoms.Scattering.RayBounds M θ`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.LongTail.exists_settling_rate_add`

The same for final momenta that come close to such a packet: the rest counts twice at most.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_settling_rate_add
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M t : ℝ}
        (f : PhyslibColdAtoms.Scattering.SquareIntegrable)
        (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ),
        PhyslibColdAtoms.Scattering.RayBounds M θ →
          0 < t →
            ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f -
                  (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f‖ ≤
              C * M / t +
                2 *
                  ‖(PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f -
                      MeasureTheory.MemLp.toLp θ ⋯‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
