# The scattering waves of a range of energies

Module `PhyslibColdAtoms.Scattering.WavesOfARange`, source [`PhyslibColdAtoms/Scattering/WavesOfARange.lean`](../../../PhyslibColdAtoms/Scattering/WavesOfARange.lean).

## Overview

A wave packet holds many energies, so the form of the scattering wave far away is needed for all of
them at once. For the wave numbers `k₁ ≤ k ≤ k₂` the wave is

`ψ = e^{ik·x} + f e^{ikr}/r + rest`, `|rest| ≤ H (1+r)^{-5/8}/r`,

with one number `H` for all these energies, all beams and all directions, from the core on. The square
of `(1+r)^{-5/8}` has a finite integral, which is what a packet needs.

## Key results

* `LongTail.exists_wave_bounds` : one summable bound for all partial waves of the range.
* `LongTail.exists_range_bound` : **the form far away for a range of energies**.
* `LongTail.continuousOn_ampAt` : the amplitude `f` is continuous in the energy, the beam and the
  direction together.
* `LongTail.continuousOn_rest`, `LongTail.continuousOn_rest_place` : the rest is continuous.

## Hypotheses

Those of `WaveFarAway`: the potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on.

### `PhyslibColdAtoms.Scattering.LongTail.exists_wave_bounds`

**One set of bounds for all energies of a range**: `b_l` bounds the amplitude of the wave `l`, and
`b_l (1+r)^{-5/8}` its distance to the final form, and `Σ (2l+1) b_l < ∞`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_wave_bounds {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂) :
  ∃ b,
    (∀ (l : ℕ), 0 ≤ b l) ∧
      (∀ (l : ℕ),
          ∀ k ∈ Set.Icc k₁ k₂,
            ‖L.partialAmplitude l k‖ ≤ b l ∧
              ∀ (r : ℝ),
                L.core < r →
                  ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ b l * (1 + r) ^ (-(5 / 8))) ∧
        Summable fun l => (2 * ↑l + 1) * b l
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`

## B. The three parts of the wave

### `PhyslibColdAtoms.Scattering.LongTail.ampAt`

The amplitude `f` in the direction of `x`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.ampAt (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ)
  (e x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def ampAt (k : ℝ) (e x : Space3) : ℂ :=
  ∑' l : ℕ, (2 * l + 1) * L.partialAmplitude l k * (legendre l (cosAngle e x) : ℝ)
```

### `PhyslibColdAtoms.Scattering.LongTail.outgoing`

**The outgoing wave** `f e^{ikr}/r`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.outgoing (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ)
  (e x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def outgoing (k : ℝ) (e x : Space3) : ℂ :=
  L.ampAt k e x * Complex.exp (Complex.I * (k * ‖x‖ : ℝ)) / ‖x‖
```

### `PhyslibColdAtoms.Scattering.LongTail.rest`

What is left of the exact wave after the plane wave and the outgoing one.

```lean
def PhyslibColdAtoms.Scattering.LongTail.rest (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ)
  (e x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def rest (k : ℝ) (e x : Space3) : ℂ :=
  L.waveInSpace k e x - Complex.exp (Complex.I * (inner ℝ (k • e) x : ℝ)) - L.outgoing k e x
```

### `PhyslibColdAtoms.Scattering.LongTail.ampAt_smul`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.ampAt_smul {L : PhyslibColdAtoms.Scattering.LongTail} (k : ℝ)
  (e : PhyslibColdAtoms.Scattering.Space3) (n : ↑PhyslibColdAtoms.Scattering.Direction) {r : ℝ}
  (hr : 0 < r) : L.ampAt k e (r • ↑n) = L.fullAmplitude k e n
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.LongTail.rest_eq`

The rest as a series.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.rest_eq {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e x : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) (hx : L.core < ‖x‖) :
  L.rest k e x =
    Complex.exp (Complex.I * ↑(k * ‖x‖)) / ↑‖x‖ *
      ∑' (l : ℕ),
        (2 * ↑l + 1) * (L.scatteredPart l k ‖x‖ - L.partialAmplitude l k) *
          ↑(PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e x))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `he : ‖e‖ = 1`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.shell_facts`

The wave numbers of a range, as vectors.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.shell_facts {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
  {K : PhyslibColdAtoms.Scattering.Space3} (hK : ‖K‖ ∈ Set.Icc k₁ k₂) : 0 < ‖K‖ ∧ ‖‖K‖⁻¹ • K‖ = 1
```

Hypotheses:

- `hk₁ : 0 < k₁`
- `hK : ‖K‖ ∈ Set.Icc k₁ k₂`

### `PhyslibColdAtoms.Scattering.LongTail.exists_range_bound`

**The exact wave is the plane wave plus the outgoing wave, up to a rest of the size
`r^{-1}(1+r)^{-5/8}`**, with one constant for all energies of a range, all beams and all directions.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_range_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂) :
  ∃ H,
    0 ≤ H ∧
      ∀ k ∈ Set.Icc k₁ k₂,
        ∀ (e : PhyslibColdAtoms.Scattering.Space3),
          ‖e‖ = 1 →
            ∀ (x : PhyslibColdAtoms.Scattering.Space3),
              ‖L.ampAt k e x‖ ≤ H ∧
                (L.core < ‖x‖ → ‖L.rest k e x‖ ≤ H * (1 + ‖x‖) ^ (-(5 / 8)) / ‖x‖)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_ampAt`

The amplitude is continuous in the wave vector and the direction together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_ampAt {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂) :
  ContinuousOn (fun y => L.ampAt ‖y.1‖ (‖y.1‖⁻¹ • y.1) y.2)
    ({K | ‖K‖ ∈ Set.Icc k₁ k₂} ×ˢ {x | x ≠ 0})
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_rest`

At any place the rest is continuous in the wave vector.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_rest {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂) {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) :
  ContinuousOn (fun K => L.rest ‖K‖ (‖K‖⁻¹ • K) x) {K | ‖K‖ ∈ Set.Icc k₁ k₂}
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_rest_place`

For any wave vector the rest is continuous beyond the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_rest_place
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁) (hk₂ : k₁ ≤ k₂)
  {K : PhyslibColdAtoms.Scattering.Space3} (hK : ‖K‖ ∈ Set.Icc k₁ k₂) :
  ContinuousOn (L.rest ‖K‖ (‖K‖⁻¹ • K)) {x | L.core < ‖x‖}
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`
- `hK : ‖K‖ ∈ Set.Icc k₁ k₂`
