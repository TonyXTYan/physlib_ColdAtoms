# All partial waves together

Module `PhyslibColdAtoms.Scattering.HigherWaves`, source [`PhyslibColdAtoms/Scattering/HigherWaves.lean`](../../../PhyslibColdAtoms/Scattering/HigherWaves.lean).

## Overview

The amplitude of a potential that depends on the distance only is the partial-wave series
`f(n) = ∑ (2l+1) f_l P_l(cos ϑ)`, with `ϑ` the angle to the beam. `PartialWaves` bounds each term
whose wave grows at the edge of the potential and `EdgeGrowth` says when that is so. Here the terms
are added up.

The result does not contain the strength of the potential, so it holds for the steep repulsive core
of two real atoms as well as for a hard sphere. It replaces, for sharp momenta, the bound of
`PacketScattering`, which grows with the potential.

## Key results

* `ShortRange.norm_waves_beyond_le` : everything beyond the wave `m` is at most
  `(9/8) R (kR)² ((kR)²/9)^m`, in every direction: **`(9/8) R (kR)²` beyond the s-wave**, and
  `R (kR)⁴/8` beyond the p-wave (`norm_sub_sWave_le`, `norm_sub_spWave_le`).
* `ShortRange.halo_visibility_ge`, `ShortRange.halo_chsh_ge` : the contrast and the CHSH value of
  two directions on the collision halo, `S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)` with `ε = (9/8) R (kR)²`;
  `ShortRange.tendsto_halo_chsh` : `S → 2√2` at low energy, for either sign of `a`.
* `ShortRange.crossSection_fermions_le` : identical fermions have `σ ≤ (81π/8) R² (kR)⁴`.
* `ShortRange.tendsto_crossSection_all_waves` : with **every** wave included, `σ → 4πa²` for
  different atoms, `8πa²` for identical bosons and `σ/k⁴ → 24πV_p²` for identical fermions.
* `ShortRange.halo_chsh_ge_of_pWave`, `ShortRange.halo_chsh_ge_of_scatteringLength` : the Bell result
  from the p-wave at one energy, or from the scattering length alone.

## Hypotheses

The finite-energy CHSH bound requires `ε < |f₀|` so the selected amplitudes are nonzero.
The formula compares any two directions. A Bell test uses two distinct momentum modes, ideal
local splitters and correlations conditioned on the selected coincidences.

The waves with `l ≥ 1` grow at the edge, which `EdgeGrowth` reduces to one wave without a zero. For a
potential with bound states in the higher waves it has to be checked wave by wave, until one has no
zero; `NodeCount` does this from two energies. The potential has a finite range; `TailAllWaves` adds
a `1/r⁶` tail. The amplitude is defined here as the partial-wave series; `WaveInSpace` and
`WaveFarAway` show that this series is the scattering wave of the two atoms in space.

## A. The series

### `PhyslibColdAtoms.Scattering.ShortRange.waveOf`

The term `(2l+1) f_l P_l(cos ϑ)` in the direction `n`, for a beam along `e`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.waveOf (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ)
  (e : PhyslibColdAtoms.Scattering.Space3) (l : ℕ) (n : ↑PhyslibColdAtoms.Scattering.Direction) : ℂ
```

Definition:

```lean
noncomputable def waveOf (k : ℝ) (e : Space3) (l : ℕ) (n : Direction) : ℂ :=
  (2 * l + 1) * S.partialAmplitude l k * (legendre l (inner ℝ (n : Space3) e) : ℝ)
```

### `PhyslibColdAtoms.Scattering.ShortRange.fullAmplitude`

**The amplitude with all partial waves.**

```lean
def PhyslibColdAtoms.Scattering.ShortRange.fullAmplitude (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) (e : PhyslibColdAtoms.Scattering.Space3) (n : ↑PhyslibColdAtoms.Scattering.Direction) : ℂ
```

Definition:

```lean
noncomputable def fullAmplitude (k : ℝ) (e : Space3) (n : Direction) : ℂ :=
  ∑' l, S.waveOf k e l n
```

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_waveOf`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_waveOf
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) (e : PhyslibColdAtoms.Scattering.Space3)
  (l : ℕ) : Continuous (S.waveOf k e l)
```

### `PhyslibColdAtoms.Scattering.ShortRange.nine_pow_le`

`9^l ≤ ((2l+1)!!)²`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.nine_pow_le (l : ℕ) :
  9 ^ l ≤ ↑(2 * l + 1).doubleFactorial ^ 2
```

### `PhyslibColdAtoms.Scattering.ShortRange.norm_waveOf_le`

One term, for `l + 1` in place of `l`: at most `R (kR)² ((kR)²/9)^{l-1}`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.norm_waveOf_le {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : 0 < k) (hR : 0 < S.range) (hkR : k * S.range ≤ 1)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {l : ℕ} (h : S.GrowsAtEdge (l + 1) k)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖S.waveOf k e (l + 1) n‖ ≤ S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2 / 9) ^ l
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `h : S.GrowsAtEdge (l + 1) k`

### `PhyslibColdAtoms.Scattering.ShortRange.hasSum_bound`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasSum_bound {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : 0 < k) (hR : 0 < S.range) (hkR : k * S.range ≤ 1) (m : ℕ) :
  HasSum (fun j => S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2 / 9) ^ (m + j))
    (S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2 / 9) ^ m * (1 - (k * S.range) ^ 2 / 9)⁻¹)
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`

### `PhyslibColdAtoms.Scattering.ShortRange.summable_waveOf`

The series converges when all waves from some `l` on grow at the edge.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.summable_waveOf {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : 0 < k) (hR : 0 < S.range) (hkR : k * S.range ≤ 1)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {m : ℕ}
  (h : ∀ (l : ℕ), m < l → S.GrowsAtEdge l k) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  Summable fun l => S.waveOf k e l n
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `h : ∀ (l : ℕ), m < l → S.GrowsAtEdge l k`

### `PhyslibColdAtoms.Scattering.ShortRange.norm_waves_beyond_le`

**Everything beyond the wave `m`**, in every direction, is at most
`(9/8) R (kR)² ((kR)²/9)^m`, if those waves grow at the edge. The strength of the potential does not
occur.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.norm_waves_beyond_le
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range)
  (hkR : k * S.range ≤ 1) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {m : ℕ}
  (h : ∀ (l : ℕ), m < l → S.GrowsAtEdge l k) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖S.fullAmplitude k e n - ∑ l ∈ Finset.range (m + 1), S.waveOf k e l n‖ ≤
    9 / 8 * (S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2 / 9) ^ m)
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `h : ∀ (l : ℕ), m < l → S.GrowsAtEdge l k`

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_fullAmplitude`

It is continuous in the direction.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_fullAmplitude
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range)
  (hkR : k * S.range ≤ 1) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {m : ℕ}
  (h : ∀ (l : ℕ), m < l → S.GrowsAtEdge l k) : Continuous (S.fullAmplitude k e)
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `h : ∀ (l : ℕ), m < l → S.GrowsAtEdge l k`

## B. The s-wave and the p-wave

### `PhyslibColdAtoms.Scattering.ShortRange.partialAmplitude_zero`

The first term is the s-wave of `LowEnergy`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.partialAmplitude_zero
  (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) :
  S.partialAmplitude 0 k = S.amplitude k
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.waveOf_zero`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.waveOf_zero (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) (e : PhyslibColdAtoms.Scattering.Space3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : S.waveOf k e 0 n = S.amplitude k
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.waveOf_one`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.waveOf_one (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) (e : PhyslibColdAtoms.Scattering.Space3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  S.waveOf k e 1 n = PhyslibColdAtoms.Scattering.pScattering e (S.pAmplitude k) n
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.norm_sub_sWave_le`

**Everything beyond the s-wave** is at most `(9/8) R (kR)²`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.norm_sub_sWave_le
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range)
  (hkR : k * S.range ≤ 1) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (h : ∀ (l : ℕ), 0 < l → S.GrowsAtEdge l k) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖S.fullAmplitude k e n - S.amplitude k‖ ≤ 9 / 8 * (S.range * (k * S.range) ^ 2)
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `h : ∀ (l : ℕ), 0 < l → S.GrowsAtEdge l k`

### `PhyslibColdAtoms.Scattering.ShortRange.norm_sub_spWave_le`

**Everything beyond the p-wave** is at most `R (kR)⁴/8`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.norm_sub_spWave_le
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range)
  (hkR : k * S.range ≤ 1) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (h : ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖S.fullAmplitude k e n -
        (S.amplitude k + PhyslibColdAtoms.Scattering.pScattering e (S.pAmplitude k) n)‖ ≤
    S.range * (k * S.range) ^ 4 / 8
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `h : ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k`

## C. The Bell test on the halo

### `PhyslibColdAtoms.Scattering.ShortRange.halo_visibility_ge`

**The contrast of two directions on the halo**: at least `1 - 2ε²/(|f₀| - ε)²`, with
`ε = (9/8) R (kR)²`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.halo_visibility_ge
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range)
  (hkR : k * S.range ≤ 1) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (h : ∀ (l : ℕ), 0 < l → S.GrowsAtEdge l k)
  (hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  1 -
      2 * (9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 /
        (‖S.amplitude k‖ - 9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 ≤
    PhyslibColdAtoms.Scattering.visibility (MeasureTheory.Measure.dirac ())
      (fun x => S.fullAmplitude k e n) fun x => S.fullAmplitude k e n'
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `h : ∀ (l : ℕ), 0 < l → S.GrowsAtEdge l k`
- `hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖`

### `PhyslibColdAtoms.Scattering.ShortRange.haloCHSH`

The CHSH value of the pairs in the directions `n` and `n'` (and their opposites), for the laser
phases that suit their amplitudes.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.haloCHSH (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ)
  (e : PhyslibColdAtoms.Scattering.Space3) (n n' : ↑PhyslibColdAtoms.Scattering.Direction) : ℝ
```

Definition:

```lean
noncomputable def haloCHSH (S : ShortRange) (k : ℝ) (e : Space3) (n n' : Direction) : ℝ :=
  directionCHSH (S.fullAmplitude k e) n n'
```

### `PhyslibColdAtoms.Scattering.ShortRange.halo_chsh_ge`

**The Bell test on the halo with every partial wave**:
`S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)` for any two directions, with `ε = (9/8) R (kR)²`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.halo_chsh_ge {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : 0 < k) (hR : 0 < S.range) (hkR : k * S.range ≤ 1)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) (h : ∀ (l : ℕ), 0 < l → S.GrowsAtEdge l k)
  (hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  2 * √2 *
      (1 -
        2 * (9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 /
          (‖S.amplitude k‖ - 9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2) ≤
    S.haloCHSH k e n n'
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `h : ∀ (l : ℕ), 0 < l → S.GrowsAtEdge l k`
- `hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖`

### `PhyslibColdAtoms.Scattering.ShortRange.halo_chsh_ge_of_scatteringLength`

**From the scattering length alone.** If the zero-energy s-wave has no zero up to the range and
`0 ≤ a < R`, the bound holds for all `kR ≤ 1` for which `|f₀| > ε`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.halo_chsh_ge_of_scatteringLength
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range)
  (hkR : k * S.range ≤ 1) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (hc : S.core < S.range) (hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.u 0 r)
  (ha : 0 ≤ S.scatteringLength) (ha' : S.scatteringLength < S.range)
  (hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  2 * √2 *
      (1 -
        2 * (9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 /
          (‖S.amplitude k‖ - 9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2) ≤
    S.haloCHSH k e n n'
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `hc : S.core < S.range`
- `hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.u 0 r`
- `ha : 0 ≤ S.scatteringLength`
- `ha' : S.scatteringLength < S.range`
- `hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖`

### `PhyslibColdAtoms.Scattering.ShortRange.halo_chsh_ge_of_pWave`

**One wave at one energy is enough**, for either sign of the scattering length and also when the
s-wave has a bound state. If the p-wave at the wave number `k₀` has no zero up to the range and
`u₁(R) ≤ R u₁'(R)`, the bound holds for all `0 < k ≤ k₀`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.halo_chsh_ge_of_pWave
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hR : 0 < S.range) (hkR : k * S.range ≤ 1)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) (hc : S.core < S.range) {k₀ : ℝ}
  (hk : 0 < k) (hk₀ : k ≤ k₀) (hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.radial 1 k₀ r)
  (hg : S.radial 1 k₀ S.range ≤ S.range * S.radialSlope 1 k₀ S.range)
  (hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  2 * √2 *
      (1 -
        2 * (9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 /
          (‖S.amplitude k‖ - 9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2) ≤
    S.haloCHSH k e n n'
```

Hypotheses:

- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `hc : S.core < S.range`
- `hk : 0 < k`
- `hk₀ : k ≤ k₀`
- `hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.radial 1 k₀ r`
- `hg : S.radial 1 k₀ S.range ≤ S.range * S.radialSlope 1 k₀ S.range`
- `hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖`

## D. Cross-sections

### `PhyslibColdAtoms.Scattering.ShortRange.crossSection_fermions_le`

**Identical fermions, every wave included**: `σ ≤ (81π/8) R² (kR)⁴`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.crossSection_fermions_le
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range)
  (hkR : k * S.range ≤ 1) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (h : ∀ (l : ℕ), 0 < l → S.GrowsAtEdge l k) :
  PhyslibColdAtoms.Scattering.identicalCrossSection (-1) (S.fullAmplitude k e) ≤
    81 * Real.pi / 8 * (S.range ^ 2 * (k * S.range) ^ 4)
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `he : ‖e‖ = 1`
- `h : ∀ (l : ℕ), 0 < l → S.GrowsAtEdge l k`

## E. The limit of low energy, every wave included

### `PhyslibColdAtoms.Scattering.ShortRange.eventually_small`

Small wave numbers.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eventually_small {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hR : 0 < S.range) : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), 0 < k ∧ k * S.range ≤ 1
```

Hypotheses:

- `hR : 0 < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.eventually_grows_of_scatteringLength`

The condition from the scattering length.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eventually_grows_of_scatteringLength
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hc : S.core < S.range)
  (hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.u 0 r) (ha : 0 ≤ S.scatteringLength)
  (ha' : S.scatteringLength < S.range) :
  ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k
```

Hypotheses:

- `hc : S.core < S.range`
- `hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.u 0 r`
- `ha : 0 ≤ S.scatteringLength`
- `ha' : S.scatteringLength < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.eventually_grows_of_scatteringVolume`

The condition from the scattering volume, for either sign of the scattering length.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eventually_grows_of_scatteringVolume
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hc : S.core < S.range)
  (hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.pWave 0 r) (hA : S.pFar ≠ 0)
  (hV : -(S.range ^ 3 / 6) ≤ S.scatteringVolume) (hV' : S.scatteringVolume < S.range ^ 3 / 3) :
  ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k
```

Hypotheses:

- `hc : S.core < S.range`
- `hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.pWave 0 r`
- `hA : S.pFar ≠ 0`
- `hV : -(S.range ^ 3 / 6) ≤ S.scatteringVolume`
- `hV' : S.scatteringVolume < S.range ^ 3 / 3`

### `PhyslibColdAtoms.Scattering.ShortRange.eventually_close`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eventually_close {S : PhyslibColdAtoms.Scattering.ShortRange}
  {e : PhyslibColdAtoms.Scattering.Space3} (hR : 0 < S.range) (he : ‖e‖ = 1)
  (hg : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k) :
  ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0),
    Continuous (S.fullAmplitude k e) ∧
      ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
        ‖S.fullAmplitude k e n -
              (S.amplitude k + PhyslibColdAtoms.Scattering.pScattering e (S.pAmplitude k) n)‖ ≤
          S.range ^ 4 / 8 * k ^ 3
```

Hypotheses:

- `hR : 0 < S.range`
- `he : ‖e‖ = 1`
- `hg : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_all_waves`

**Low-energy cross-sections with every partial wave**: `4πa²` for different atoms, `8πa²` for
identical bosons, and `24πV_p² k⁴` for identical fermions.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_all_waves
  {S : PhyslibColdAtoms.Scattering.ShortRange} {e : PhyslibColdAtoms.Scattering.Space3}
  (hR : 0 < S.range) (he : ‖e‖ = 1)
  (hg : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k)
  (hp : S.p 0 S.range ≠ 0) (hA : S.pFar ≠ 0) :
  Filter.Tendsto (fun k => PhyslibColdAtoms.Scattering.totalCrossSection (S.fullAmplitude k e))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * S.scatteringLength ^ 2)) ∧
    Filter.Tendsto
        (fun k => PhyslibColdAtoms.Scattering.identicalCrossSection 1 (S.fullAmplitude k e))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 * Real.pi * S.scatteringLength ^ 2)) ∧
      Filter.Tendsto
        (fun k =>
          PhyslibColdAtoms.Scattering.identicalCrossSection (-1) (S.fullAmplitude k e) / k ^ 4)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (24 * Real.pi * S.scatteringVolume ^ 2))
```

Hypotheses:

- `hR : 0 < S.range`
- `he : ‖e‖ = 1`
- `hg : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k`
- `hp : S.p 0 S.range ≠ 0`
- `hA : S.pFar ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_halo_chsh`

**At low energy the halo violates the CHSH inequality as much as quantum mechanics allows**, with
every partial wave and for any two directions: `S → 2√2`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_halo_chsh
  {S : PhyslibColdAtoms.Scattering.ShortRange} {e : PhyslibColdAtoms.Scattering.Space3}
  (hR : 0 < S.range) (he : ‖e‖ = 1)
  (hg : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k)
  (hp : S.p 0 S.range ≠ 0) (hA : S.pFar ≠ 0) (ha : S.scatteringLength ≠ 0)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  Filter.Tendsto (fun k => S.haloCHSH k e n n') (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * √2))
```

Hypotheses:

- `hR : 0 < S.range`
- `he : ‖e‖ = 1`
- `hg : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k`
- `hp : S.p 0 S.range ≠ 0`
- `hA : S.pFar ≠ 0`
- `ha : S.scatteringLength ≠ 0`
