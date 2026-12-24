# A packet of outgoing waves

Module `PhyslibColdAtoms.Scattering.RadialPacket`, source [`PhyslibColdAtoms/Scattering/RadialPacket.lean`](../../../PhyslibColdAtoms/Scattering/RadialPacket.lean).

## Overview

The packet `∫ e^{i(kr - ck²t)} A(k) dk` of outgoing waves with wave numbers from `k₁ > 0` to `k₂` flies
towards larger `r`. Its whole probability is `2π ∫ |A|² dk` at every time. At late times all of it is
beyond any distance, and at early times none of it.

## Key results

* `integral_outPacket` : Plancherel's theorem for the packet.
* `tendsto_outPacket_behind` : **nothing stays behind**. Smooth amplitudes by one integration by parts,
  all others because the probability is conserved.
* `tendsto_outPacket_late`, `tendsto_outPacket_early` : the probability beyond a distance.

## Hypotheses

`A` is continuous on `[k₁, k₂]`, with `0 < k₁`, and `c > 0`.

### `PhyslibColdAtoms.Scattering.outPacket`

The packet `∫ e^{i(kr - ck²t)} A(k) dk` of outgoing waves with wave numbers from `k₁` to `k₂`.

```lean
def PhyslibColdAtoms.Scattering.outPacket (c k₁ k₂ : ℝ) (A : ℝ → ℂ) (t r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def outPacket (c k₁ k₂ : ℝ) (A : ℝ → ℂ) (t r : ℝ) : ℂ :=
  ∫ k in k₁..k₂, energyPhase c t k * (Complex.exp (Complex.I * (k * r : ℝ)) * A k)
```

### `PhyslibColdAtoms.Scattering.outPacket_sub`

```lean
theorem PhyslibColdAtoms.Scattering.outPacket_sub {c k₁ k₂ : ℝ} {A B : ℝ → ℂ} (hk : k₁ ≤ k₂)
  (hA : ContinuousOn A (Set.Icc k₁ k₂)) (hB : ContinuousOn B (Set.Icc k₁ k₂)) (t r : ℝ) :
  PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ (fun k => A k - B k) t r =
    PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t r -
      PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ B t r
```

Hypotheses:

- `hk : k₁ ≤ k₂`
- `hA : ContinuousOn A (Set.Icc k₁ k₂)`
- `hB : ContinuousOn B (Set.Icc k₁ k₂)`

### `PhyslibColdAtoms.Scattering.integral_outPacket`

**Plancherel for the packet**: the probability is `2π ∫ |A|² dk` at every time.

```lean
theorem PhyslibColdAtoms.Scattering.integral_outPacket {c k₁ k₂ : ℝ} {A : ℝ → ℂ} (hk : k₁ ≤ k₂)
  (hA : ContinuousOn A (Set.Icc k₁ k₂)) (t : ℝ) :
  MeasureTheory.Integrable (fun r => ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t r‖ ^ 2)
      MeasureTheory.volume ∧
    ∫ (r : ℝ), ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t r‖ ^ 2 =
      2 * Real.pi * ∫ (k : ℝ) in k₁..k₂, ‖A k‖ ^ 2
```

Hypotheses:

- `hk : k₁ ≤ k₂`
- `hA : ContinuousOn A (Set.Icc k₁ k₂)`

### `PhyslibColdAtoms.Scattering.tendsto_outPacket_behind`

**Nothing stays behind**: at late times the packet has left every region `r ≤ -a`, here with
`s = -r`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_outPacket_behind {c k₁ k₂ : ℝ} {A : ℝ → ℂ} (hk₁ : 0 < k₁)
  (hk : k₁ ≤ k₂) (hc : 0 < c) (hA : ContinuousOn A (Set.Icc k₁ k₂)) (a : ℝ) :
  Filter.Tendsto
    (fun t => ∫ (s : ℝ) in Set.Ioi a, ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t (-s)‖ ^ 2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hk₁ : 0 < k₁`
- `hk : k₁ ≤ k₂`
- `hc : 0 < c`
- `hA : ContinuousOn A (Set.Icc k₁ k₂)`

### `PhyslibColdAtoms.Scattering.tendsto_outPacket_late`

At late times the packet is beyond any distance, with its whole probability.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_outPacket_late {c k₁ k₂ : ℝ} {A : ℝ → ℂ} (hk₁ : 0 < k₁)
  (hk : k₁ ≤ k₂) (hc : 0 < c) (hA : ContinuousOn A (Set.Icc k₁ k₂)) (b : ℝ) :
  Filter.Tendsto
    (fun t => ∫ (r : ℝ) in Set.Ioi b, ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t r‖ ^ 2)
    Filter.atTop (nhds (2 * Real.pi * ∫ (k : ℝ) in k₁..k₂, ‖A k‖ ^ 2))
```

Hypotheses:

- `hk₁ : 0 < k₁`
- `hk : k₁ ≤ k₂`
- `hc : 0 < c`
- `hA : ContinuousOn A (Set.Icc k₁ k₂)`

### `PhyslibColdAtoms.Scattering.tendsto_outPacket_early`

At early times there is nothing beyond any distance.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_outPacket_early {c k₁ k₂ : ℝ} {A : ℝ → ℂ} (hk₁ : 0 < k₁)
  (hk : k₁ ≤ k₂) (hc : 0 < c) (hA : ContinuousOn A (Set.Icc k₁ k₂)) (b : ℝ) :
  Filter.Tendsto
    (fun t => ∫ (r : ℝ) in Set.Ioi b, ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t r‖ ^ 2)
    Filter.atBot (nhds 0)
```

Hypotheses:

- `hk₁ : 0 < k₁`
- `hk : k₁ ≤ k₂`
- `hc : 0 < c`
- `hA : ContinuousOn A (Set.Icc k₁ k₂)`
