# All partial waves of a potential with a `1/r⁶` tail

Module `PhyslibColdAtoms.Scattering.TailAllWaves`, source [`PhyslibColdAtoms/Scattering/TailAllWaves.lean`](../../../PhyslibColdAtoms/Scattering/TailAllWaves.lean).

## Overview

Two atoms attract each other as `-C₆/r⁶` at every distance. `HigherWaves` adds up all partial waves
of a potential cut off at `R`; here the whole tail beyond `R` is included. By `AmplitudeFlow` it
changes the wave `l` by at most `D k² (nearC l/R + farC l k)`, with `|U| ≤ D/r⁶`, and these numbers
can be summed over all `l`.

## Key results

* `SixTail.norm_partialAmplitude_sub_le` : what the tail beyond any `a ≥ R` does to the wave `l`.
* `SixTail.norm_sub_sWave_le` : **everything beyond the s-wave**, in every direction, is at most
  `ε = (9/8) R (kR)² + D k² (75/(32R) + 680 k)`.
* `SixTail.norm_sub_spWave_le` : everything beyond the p-wave is at most `R (kR)⁴/8 + 683 D k³`. A
  `1/r⁶` tail gives the higher waves an amplitude of third order, not a higher one as for a finite
  range.
* `SixTail.halo_chsh_ge`, `SixTail.tendsto_halo_chsh` : **the Bell test on the halo with the whole
  tail**: `S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)`, and `S → 2√2` at low energy.
* `SixTail.tendsto_scatteringVolume`, `SixTail.tendsto_partialAmplitude_one` : a `1/r⁶` tail has a
  scattering volume, and `f₁/k² → -V_p`.
* `SixTail.tendsto_crossSection_all_waves` : `4πa²`, `8πa²` and `24πV_p² k⁴`.

## Hypotheses

The finite-energy CHSH bound requires `ε < |f₀|` so the selected amplitudes are nonzero.
The formula compares any two directions. A Bell test uses two distinct momentum modes, ideal
local splitters and correlations conditioned on the selected coincidences.

`R` is outside the core, `4D ≤ R⁴` (the tail is weaker than `1/(4r²)`), and the waves `l ≥ 1` of the
potential cut at `R` grow at the edge for all `k ≤ κ ≤ 1/R`. `SixTail.of_pWave` gets the last one
from one p-wave without a zero, `SixTail.of_scatteringLength` from the scattering length of the cut
potential, `SixTail.of_nonneg` from repulsion inside `R`; `NodeCount` treats waves with zeros. The constants `680` and `683` are not
sharp. The amplitude is defined here as the partial-wave series; `WaveInSpace` and `WaveFarAway` show
that this series is the scattering wave of the two atoms in space, without the conditions on growth.

## A. Two sums over the angular momentum

### `PhyslibColdAtoms.Scattering.mul_nearC_le`

`(2l+1) nearC l ≤ (25/12)/9^{l-1}`.

```lean
theorem PhyslibColdAtoms.Scattering.mul_nearC_le (j : ℕ) :
  (2 * ↑j + 3) * PhyslibColdAtoms.Scattering.TailWave.nearC (j + 1) ≤ 25 / 12 * (1 / 9) ^ j
```

### `PhyslibColdAtoms.Scattering.hasSum_near`

```lean
theorem PhyslibColdAtoms.Scattering.hasSum_near : HasSum (fun j => 25 / 12 * (1 / 9) ^ j) (75 / 32)
```

### `PhyslibColdAtoms.Scattering.mul_farC_le`

`(2l+1) farC l ≤ 680/(l(l+1))`.

```lean
theorem PhyslibColdAtoms.Scattering.mul_farC_le (j : ℕ) :
  (2 * ↑j + 3) * PhyslibColdAtoms.Scattering.TailWave.farC (j + 1) ≤
    680 * (1 / ((↑j + 1) * (↑j + 2)))
```

### `PhyslibColdAtoms.Scattering.hasSum_far`

```lean
theorem PhyslibColdAtoms.Scattering.hasSum_far : HasSum (fun j => 680 * (1 / ((↑j + 1) * (↑j + 2)))) 680
```

## B. The amplitude

### `PhyslibColdAtoms.Scattering.LongTail.waveOf`

The term `(2l+1) f_l P_l(cos ϑ)`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.waveOf (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ)
  (e : PhyslibColdAtoms.Scattering.Space3) (l : ℕ) (n : ↑PhyslibColdAtoms.Scattering.Direction) : ℂ
```

Definition:

```lean
noncomputable def waveOf (L : LongTail) (k : ℝ) (e : Space3) (l : ℕ) (n : Direction) : ℂ :=
  (2 * l + 1) * L.partialAmplitude l k * (legendre l (inner ℝ (n : Space3) e) : ℝ)
```

### `PhyslibColdAtoms.Scattering.LongTail.fullAmplitude`

**The amplitude with all partial waves**, for the potential with its tail.

```lean
def PhyslibColdAtoms.Scattering.LongTail.fullAmplitude (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) (e : PhyslibColdAtoms.Scattering.Space3) (n : ↑PhyslibColdAtoms.Scattering.Direction) : ℂ
```

Definition:

```lean
noncomputable def fullAmplitude (L : LongTail) (k : ℝ) (e : Space3) (n : Direction) : ℂ :=
  ∑' l, L.waveOf k e l n
```

### `PhyslibColdAtoms.Scattering.LongTail.continuous_waveOf`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_waveOf (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) (e : PhyslibColdAtoms.Scattering.Space3) (l : ℕ) : Continuous (L.waveOf k e l)
```

### `PhyslibColdAtoms.Scattering.LongTail.waveOf_one`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.waveOf_one (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ)
  (e : PhyslibColdAtoms.Scattering.Space3) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  L.waveOf k e 1 n = PhyslibColdAtoms.Scattering.pScattering e (L.partialAmplitude 1 k) n
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteringVolume`

**The scattering volume of a potential with a tail**: the limit for the cut potentials.

```lean
def PhyslibColdAtoms.Scattering.LongTail.scatteringVolume (L : PhyslibColdAtoms.Scattering.LongTail) : ℝ
```

Definition:

```lean
noncomputable def scatteringVolume (L : LongTail) : ℝ :=
  limUnder atTop fun ρ => (L.cut (max ρ L.core) (le_max_right _ _)).scatteringVolume
```

### `PhyslibColdAtoms.Scattering.SixTail`

The conditions on the potential: a tail `|U| ≤ D/r⁶` beyond `R`, weaker than `1/(4r²)`, and
waves `l ≥ 1` that grow at `R` for all wave numbers up to `κ`.

```lean
structure PhyslibColdAtoms.Scattering.SixTail (L : PhyslibColdAtoms.Scattering.LongTail) (D R κ : ℝ) : Prop
```

Definition:

```lean
structure SixTail (L : LongTail) (D R κ : ℝ) : Prop where
  core_lt : L.core < R
  tail_le : ∀ r, R < r → |L.U r| ≤ D / r ^ 6
  weak : 4 * D ≤ R ^ 4
  κ_pos : 0 < κ
  κ_le : κ * R ≤ 1
  grows : ∀ l, 1 ≤ l → ∀ k, 0 ≤ k → k ≤ κ → (L.cut R core_lt.le).GrowsAtEdge l k
```

### `PhyslibColdAtoms.Scattering.SixTail.of_pWave`

**From one p-wave**: it has no zero between the core and `R` at the wave number `κ`, and
`u₁(R) ≤ R u₁'(R)` there.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.of_pWave {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (hc : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hw : 4 * D ≤ R ^ 4) (hκ : 0 < κ)
  (hκR : κ * R ≤ 1) (hu : ∀ r ∈ Set.Ioc L.core R, 0 < L.radial 1 κ r)
  (hg : L.radial 1 κ R ≤ R * L.radialSlope 1 κ R) : PhyslibColdAtoms.Scattering.SixTail L D R κ
```

Hypotheses:

- `hc : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hw : 4 * D ≤ R ^ 4`
- `hκ : 0 < κ`
- `hκR : κ * R ≤ 1`
- `hu : ∀ r ∈ Set.Ioc L.core R, 0 < L.radial 1 κ r`
- `hg : L.radial 1 κ R ≤ R * L.radialSlope 1 κ R`

### `PhyslibColdAtoms.Scattering.SixTail.of_scatteringLength`

**From the scattering length of the cut potential**, up to `kR = 1`: the zero-energy s-wave has
no zero between the core and `R`, and `0 ≤ a_R < R`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.of_scatteringLength {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hc : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hw : 4 * D ≤ R ^ 4)
  (hu : ∀ r ∈ Set.Ioc L.core R, 0 < L.u 0 r) (ha : 0 ≤ (L.cut R ⋯).scatteringLength)
  (ha' : (L.cut R ⋯).scatteringLength < R) : PhyslibColdAtoms.Scattering.SixTail L D R (1 / R)
```

Hypotheses:

- `hc : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hw : 4 * D ≤ R ^ 4`
- `hu : ∀ r ∈ Set.Ioc L.core R, 0 < L.u 0 r`
- `ha : 0 ≤ (L.cut R ⋯).scatteringLength`
- `ha' : (L.cut R ⋯).scatteringLength < R`

### `PhyslibColdAtoms.Scattering.SixTail.of_nonneg`

**From repulsion inside `R`**, whatever the sign of the tail beyond: `U ≥ 0` between the core
and `R`, up to `kR = 1`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.of_nonneg {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ}
  (hc : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hw : 4 * D ≤ R ^ 4)
  (hU : ∀ r ∈ Set.Icc L.core R, 0 ≤ L.U r) : PhyslibColdAtoms.Scattering.SixTail L D R (1 / R)
```

Hypotheses:

- `hc : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hw : 4 * D ≤ R ^ 4`
- `hU : ∀ r ∈ Set.Icc L.core R, 0 ≤ L.U r`

### `PhyslibColdAtoms.Scattering.SixTail.R_pos`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.R_pos {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) : 0 < R
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`

### `PhyslibColdAtoms.Scattering.SixTail.D_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.D_nonneg {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) : 0 ≤ D
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`

### `PhyslibColdAtoms.Scattering.SixTail.grows'`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.grows' {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {l : ℕ} (hl : 1 ≤ l) {k : ℝ} (hk : 0 ≤ k)
  (hkκ : k ≤ κ) : L.radial l k R ^ 2 ≤ L.radial l k R * (R * L.radialSlope l k R)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hl : 1 ≤ l`
- `hk : 0 ≤ k`
- `hkκ : k ≤ κ`

## C. What the tail does to one wave

### `PhyslibColdAtoms.Scattering.SixTail.kR_le`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.kR_le {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hkκ : k ≤ κ) : k * R ≤ 1
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hkκ : k ≤ κ`

### `PhyslibColdAtoms.Scattering.SixTail.norm_partialAmplitude_sub_le`

**The tail beyond `a`** changes the wave `l ≥ 1` by at most `D k² (nearC l/a + farC l k)`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.norm_partialAmplitude_sub_le
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ) {l : ℕ}
  (hl : 1 ≤ l) {a : ℝ} (ha : R ≤ a) :
  ‖L.partialAmplitude l k - (L.cut a ⋯).partialAmplitude l k‖ ≤
    D * k ^ 2 *
      (PhyslibColdAtoms.Scattering.TailWave.nearC l / a +
        PhyslibColdAtoms.Scattering.TailWave.farC l * k)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `hl : 1 ≤ l`
- `ha : R ≤ a`

### `PhyslibColdAtoms.Scattering.SixTail.norm_partialAmplitude_sub_le_two`

For `l ≥ 2` the whole tail changes the wave by at most `D k³ (nearC l + farC l)`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.norm_partialAmplitude_sub_le_two
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ) {l : ℕ}
  (hl : 2 ≤ l) :
  ‖L.partialAmplitude l k - (L.cut R ⋯).partialAmplitude l k‖ ≤
    D * k ^ 3 *
      (PhyslibColdAtoms.Scattering.TailWave.nearC l + PhyslibColdAtoms.Scattering.TailWave.farC l)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `hl : 2 ≤ l`

## D. All waves

### `PhyslibColdAtoms.Scattering.SixTail.norm_term_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.norm_term_sub_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {k : ℝ} {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖L.waveOf k e l n - S.waveOf k e l n‖ ≤
    (2 * ↑l + 1) * ‖L.partialAmplitude l k - S.partialAmplitude l k‖
```

Hypotheses:

- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.SixTail.norm_waveOf_le`

The term `l + 1`: from the potential up to `R`, and from the tail.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.norm_waveOf_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) (j : ℕ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖L.waveOf k e (j + 1) n‖ ≤
    R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ (0 + j) +
      D * k ^ 2 * (25 / 12 * (1 / 9) ^ j / R + 680 * (1 / ((↑j + 1) * (↑j + 2))) * k)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.SixTail.norm_waveOf_le_two`

The term `l + 2`, with one more power of `k` from the tail.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.norm_waveOf_le_two {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) (j : ℕ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖L.waveOf k e (j + 2) n‖ ≤
    R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ (1 + j) +
      D * k ^ 3 * (25 / 12 * (1 / 9) ^ j + 680 * (1 / ((↑j + 1) * (↑j + 2))))
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.SixTail.hasSum_terms`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.hasSum_terms {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ) :
  HasSum
    (fun j =>
      R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ (0 + j) +
        D * k ^ 2 * (25 / 12 * (1 / 9) ^ j / R + 680 * (1 / ((↑j + 1) * (↑j + 2))) * k))
    (R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ 0 * (1 - (k * R) ^ 2 / 9)⁻¹ +
      D * k ^ 2 * (75 / 32 / R + 680 * k))
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`

### `PhyslibColdAtoms.Scattering.SixTail.summable_waveOf`

The series converges.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.summable_waveOf {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : Summable fun l => L.waveOf k e l n
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.SixTail.norm_sub_sWave_le`

**Everything beyond the s-wave**, with the whole tail and in every direction, is at most
`(9/8) R (kR)² + D k² (75/(32R) + 680 k)`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.norm_sub_sWave_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖L.fullAmplitude k e n - L.amplitude k‖ ≤
    9 / 8 * (R * (k * R) ^ 2) + D * k ^ 2 * (75 / 32 / R + 680 * k)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.SixTail.norm_sub_spWave_le`

**Everything beyond the p-wave** is at most `R (kR)⁴/8 + 683 D k³`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.norm_sub_spWave_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖L.fullAmplitude k e n -
        (L.amplitude k + PhyslibColdAtoms.Scattering.pScattering e (L.partialAmplitude 1 k) n)‖ ≤
    R * (k * R) ^ 4 / 8 + 683 * (D * k ^ 3)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.SixTail.continuous_fullAmplitude`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.continuous_fullAmplitude
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) : Continuous (L.fullAmplitude k e)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `he : ‖e‖ = 1`

## E. The Bell test on the halo

### `PhyslibColdAtoms.Scattering.SixTail.halo_chsh_ge`

**The Bell test on the halo with every partial wave and the whole tail**:
`S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)` for any two directions, where `|f₀| > ε`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.halo_chsh_ge {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {ε : ℝ}
  (hε : ε = 9 / 8 * (R * (k * R) ^ 2) + D * k ^ 2 * (75 / 32 / R + 680 * k))
  (hf : ε < ‖L.amplitude k‖) (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  2 * √2 * (1 - 2 * ε ^ 2 / (‖L.amplitude k‖ - ε) ^ 2) ≤
    PhyslibColdAtoms.Scattering.directionCHSH (L.fullAmplitude k e) n n'
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `he : ‖e‖ = 1`
- `hε : ε = 9 / 8 * (R * (k * R) ^ 2) + D * k ^ 2 * (75 / 32 / R + 680 * k)`
- `hf : ε < ‖L.amplitude k‖`

### `PhyslibColdAtoms.Scattering.SixTail.crossSection_fermions_le`

**Identical fermions**: `σ ≤ 8πε²`, with the same `ε`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.crossSection_fermions_le
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) :
  PhyslibColdAtoms.Scattering.identicalCrossSection (-1) (L.fullAmplitude k e) ≤
    8 * Real.pi * (9 / 8 * (R * (k * R) ^ 2) + D * k ^ 2 * (75 / 32 / R + 680 * k)) ^ 2
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hk : 0 < k`
- `hkκ : k ≤ κ`
- `he : ‖e‖ = 1`

## F. The scattering volume

### `PhyslibColdAtoms.Scattering.SixTail.pFar_ne_zero`

Each cut beyond `R` has a scattering volume: no resonance at zero energy.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.pFar_ne_zero {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {ρ : ℝ} (hρ : R ≤ ρ) :
  (L.cut ρ ⋯).pFar ≠ 0
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hρ : R ≤ ρ`

### `PhyslibColdAtoms.Scattering.SixTail.nhdsGT_le`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.nhdsGT_le : nhdsWithin 0 (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ
```

### `PhyslibColdAtoms.Scattering.SixTail.tendsto_cut_one`

The p-wave of a cut potential at low energy.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.tendsto_cut_one {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {ρ : ℝ} (hρ : R ≤ ρ) :
  Filter.Tendsto (fun k => (L.cut ρ ⋯).partialAmplitude 1 k / ↑k ^ 2) (nhdsWithin 0 (Set.Ioi 0))
    (nhds ↑(-(L.cut ρ ⋯).scatteringVolume))
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hρ : R ≤ ρ`

### `PhyslibColdAtoms.Scattering.SixTail.abs_volume_sub_le`

`|V(ρ') - V(ρ)| ≤ nearC 1 D/ρ`: the scattering volume converges like `1/ρ`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.abs_volume_sub_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {ρ ρ' : ℝ} (hρ : R ≤ ρ)
  (h : ρ ≤ ρ') :
  |(L.cut ρ' ⋯).scatteringVolume - (L.cut ρ ⋯).scatteringVolume| ≤
    D * PhyslibColdAtoms.Scattering.TailWave.nearC 1 / ρ
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hρ : R ≤ ρ`
- `h : ρ ≤ ρ'`

### `PhyslibColdAtoms.Scattering.SixTail.tendsto_scatteringVolume`

**A `1/r⁶` tail has a scattering volume**: those of the cut potentials converge.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.tendsto_scatteringVolume
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) :
  Filter.Tendsto (fun ρ => (L.cut (max ρ L.core) ⋯).scatteringVolume) Filter.atTop
    (nhds L.scatteringVolume)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`

### `PhyslibColdAtoms.Scattering.SixTail.abs_volume_sub_lim_le`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.abs_volume_sub_lim_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {ρ : ℝ} (hρ : R ≤ ρ) :
  |L.scatteringVolume - (L.cut ρ ⋯).scatteringVolume| ≤
    D * PhyslibColdAtoms.Scattering.TailWave.nearC 1 / ρ
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hρ : R ≤ ρ`

### `PhyslibColdAtoms.Scattering.SixTail.tendsto_partialAmplitude_one`

**Wigner's threshold law of the p-wave with a `1/r⁶` tail**: `f₁/k² → -V_p`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.tendsto_partialAmplitude_one
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) :
  Filter.Tendsto (fun k => L.partialAmplitude 1 k / ↑k ^ 2) (nhdsWithin 0 (Set.Ioi 0))
    (nhds ↑(-L.scatteringVolume))
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`

## G. Low energy, with every wave and the whole tail

### `PhyslibColdAtoms.Scattering.SixTail.eventually_close`

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.eventually_close {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) :
  ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0),
    Continuous (L.fullAmplitude k e) ∧
      ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
        ‖L.fullAmplitude k e n -
              (L.amplitude k +
                PhyslibColdAtoms.Scattering.pScattering e (L.partialAmplitude 1 k) n)‖ ≤
          (R ^ 4 / 8 + 683 * D) * k ^ 3
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.SixTail.tendsto_crossSection_all_waves`

**Low-energy cross-sections with every partial wave and the whole tail**: `4πa²` for different
atoms, `8πa²` for identical bosons, and `24πV_p² k⁴` for identical fermions.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.tendsto_crossSection_all_waves
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {e : PhyslibColdAtoms.Scattering.Space3}
  (he : ‖e‖ = 1) (h0 : L.outerSin 0 ≠ 0) :
  Filter.Tendsto (fun k => PhyslibColdAtoms.Scattering.totalCrossSection (L.fullAmplitude k e))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * L.scatteringLength ^ 2)) ∧
    Filter.Tendsto
        (fun k => PhyslibColdAtoms.Scattering.identicalCrossSection 1 (L.fullAmplitude k e))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 * Real.pi * L.scatteringLength ^ 2)) ∧
      Filter.Tendsto
        (fun k =>
          PhyslibColdAtoms.Scattering.identicalCrossSection (-1) (L.fullAmplitude k e) / k ^ 4)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (24 * Real.pi * L.scatteringVolume ^ 2))
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `he : ‖e‖ = 1`
- `h0 : L.outerSin 0 ≠ 0`

### `PhyslibColdAtoms.Scattering.SixTail.tendsto_halo_chsh`

**At low energy the halo violates the CHSH inequality as much as quantum mechanics allows**,
with every partial wave and the whole tail, for any two directions: `S → 2√2`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.tendsto_halo_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  Filter.Tendsto (fun k => PhyslibColdAtoms.Scattering.directionCHSH (L.fullAmplitude k e) n n')
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * √2))
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `he : ‖e‖ = 1`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
