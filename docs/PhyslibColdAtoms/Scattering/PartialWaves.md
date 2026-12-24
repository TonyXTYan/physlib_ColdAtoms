# Every partial wave, and a bound without the height of the core

Module `PhyslibColdAtoms.Scattering.PartialWaves`, source [`PhyslibColdAtoms/Scattering/PartialWaves.lean`](../../../PhyslibColdAtoms/Scattering/PartialWaves.lean).

## Overview

The partial wave with angular momentum `l` has the radial function `u_l = r^{l+1}v_l(r)`, where
`v_l` is the wave of `RegularSolution` with `d = 2l + 2`. Outside the range `R` it is
`C_l ŝ_l(kr) + D_l ĉ_l(kr)`, which is `sin(kr - lπ/2 + δ_l)` far away, with `tan δ_l = D_l/C_l`.

Everything the outside knows of the potential is one number at the edge, the growth
`q_l = R u_l'(R)/u_l(R)`. A free wave has `q_l ≈ l + 1`, and a wave that dies away outside has
`q_l ≈ -l`. When `q_l ≥ 1` and `kR ≤ 1` the phase shift is small,

`|tan δ_l| ≤ (kR)^{2l+1}/((2l+1)!!(2l-1)!!)`,

**however strong the potential is inside**: neither its depth nor the height of a core occurs.

## Key results

* `ShortRange.wave_outside`, `ShortRange.phase_far` : the wave outside and far away.
* `ShortRange.im_partialAmplitude`, `ShortRange.norm_partialAmplitude_le` : `Im f_l = k|f_l|²` and
  `|f_l| ≤ |tan δ_l|/k`; `partialAmplitude_one` : for `l = 1` this is the p-wave of `PWave`.
* `ShortRange.abs_waveSin_le`, `ShortRange.norm_partialAmplitude_le_of_grows` : the bound above.

## A. The radial function

### `PhyslibColdAtoms.Scattering.ShortRange.radial`

The radial function `u_l = r^{l+1} v_l(r)` of the partial wave `l`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.radial (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ)
  (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def radial (l : ℕ) (k r : ℝ) : ℝ := r ^ (l + 1) * S.regular (2 * l + 2) k r
```

### `PhyslibColdAtoms.Scattering.ShortRange.radialSlope`

Its slope.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.radialSlope (S : PhyslibColdAtoms.Scattering.ShortRange)
  (l : ℕ) (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def radialSlope (l : ℕ) (k r : ℝ) : ℝ :=
  (l + 1) * r ^ l * S.regular (2 * l + 2) k r + S.flux (2 * l + 2) k r / r ^ (l + 1)
```

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_radial`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_radial
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ) (k : ℝ) : Continuous (S.radial l k)
```

### `PhyslibColdAtoms.Scattering.ShortRange.continuousAt_radialSlope`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuousAt_radialSlope
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ) (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
  ContinuousAt (S.radialSlope l k) r
```

Hypotheses:

- `hr : r ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_radial`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_radial
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ) (k : ℝ) {r : ℝ} (hr0 : r ≠ 0)
  (hr : S.core ≤ r) : HasDerivAt (S.radial l k) (S.radialSlope l k r) r
```

Hypotheses:

- `hr0 : r ≠ 0`
- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivWithinAt_radialSlope_of`

The slope changes as `u'' = (l(l+1)/r² + κ) u` where the flux changes as `(rᵈv')' = rᵈ κ v`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivWithinAt_radialSlope_of
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ) (k : ℝ) {r κ : ℝ} {s : Set ℝ} (hr0 : r ≠ 0)
  (hr : S.core ≤ r)
  (h :
    HasDerivWithinAt (S.flux (2 * l + 2) k) (r ^ (2 * l + 2) * (κ * S.regular (2 * l + 2) k r)) s
      r) :
  HasDerivWithinAt (S.radialSlope l k) ((↑l * (↑l + 1) / r ^ 2 + κ) * S.radial l k r) s r
```

Hypotheses:

- `hr0 : r ≠ 0`
- `hr : S.core ≤ r`
- `h : HasDerivWithinAt (S.flux (2 * l + 2) k) (r ^ (2 * l + 2) * (κ * S.regular (2 * l + 2) k r)) s r`

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_radialSlope`

**The radial equation** `u'' = (l(l+1)/r² + U - k²) u`, where the potential is continuous.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_radialSlope
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ) (k : ℝ) {r : ℝ} (hr0 : r ≠ 0)
  (hr : S.core ≤ r) (hc : ContinuousAt S.U r) :
  HasDerivAt (S.radialSlope l k) ((↑l * (↑l + 1) / r ^ 2 + S.coeff k r) * S.radial l k r) r
```

Hypotheses:

- `hr0 : r ≠ 0`
- `hr : S.core ≤ r`
- `hc : ContinuousAt S.U r`

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivWithinAt_radialSlope`

Outside the range `u'' = (l(l+1)/r² - k²) u`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivWithinAt_radialSlope
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ) (k : ℝ) {r : ℝ} (hr0 : 0 < r)
  (hr : S.range ≤ r) :
  HasDerivWithinAt (S.radialSlope l k) ((↑l * (↑l + 1) / r ^ 2 - k ^ 2) * S.radial l k r)
    (Set.Ici r) r
```

Hypotheses:

- `hr0 : 0 < r`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.radial_ne_zero_or`

The wave and its slope never vanish together.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.radial_ne_zero_or
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ) (k : ℝ) {r : ℝ} (hr0 : 0 < r)
  (hr : S.core ≤ r) : S.radial l k r ≠ 0 ∨ S.radialSlope l k r ≠ 0
```

Hypotheses:

- `hr0 : 0 < r`
- `hr : S.core ≤ r`

## B. Outside the range

### `PhyslibColdAtoms.Scattering.ShortRange.matchWith`

The combination `(u' f(kr) - u k f'(kr))/k`, which does not depend on `r` outside.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.matchWith (S : PhyslibColdAtoms.Scattering.ShortRange)
  (l : ℕ) (f f' : ℝ → ℝ) (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def matchWith (l : ℕ) (f f' : ℝ → ℝ) (k r : ℝ) : ℝ :=
  (S.radialSlope l k r * f (k * r) - S.radial l k r * (k * f' (k * r))) / k
```

### `PhyslibColdAtoms.Scattering.ShortRange.matchWith_eq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.matchWith_eq {S : PhyslibColdAtoms.Scattering.ShortRange}
  {l : ℕ} {f f' : ℝ → ℝ} (h1 : ∀ (x : ℝ), x ≠ 0 → HasDerivAt f (f' x) x)
  (h2 : ∀ (x : ℝ), x ≠ 0 → HasDerivAt f' ((↑l * (↑l + 1) / x ^ 2 - 1) * f x) x) {k : ℝ} (hk : k ≠ 0)
  (hR : 0 < S.range) {r : ℝ} (hr : S.range ≤ r) :
  S.matchWith l f f' k r = S.matchWith l f f' k S.range
```

Hypotheses:

- `h1 : ∀ (x : ℝ), x ≠ 0 → HasDerivAt f (f' x) x`
- `h2 : ∀ (x : ℝ), x ≠ 0 → HasDerivAt f' ((↑l * (↑l + 1) / x ^ 2 - 1) * f x) x`
- `hk : k ≠ 0`
- `hR : 0 < S.range`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.waveCos`

The coefficient `C_l` of `ŝ_l(kr)` in the outside wave.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.waveCos (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def waveCos (l : ℕ) (k : ℝ) : ℝ := S.matchWith l (freeC l) (freeC' l) k S.range
```

### `PhyslibColdAtoms.Scattering.ShortRange.waveSin`

The coefficient `D_l` of `ĉ_l(kr)` in the outside wave.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.waveSin (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def waveSin (l : ℕ) (k : ℝ) : ℝ := -S.matchWith l (freeS l) (freeS' l) k S.range
```

### `PhyslibColdAtoms.Scattering.ShortRange.wave_outside`

**The partial wave outside the range**: `u_l = C_l ŝ_l(kr) + D_l ĉ_l(kr)`, with the slope to
match.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.wave_outside {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) (l : ℕ) {r : ℝ} (hr : S.range ≤ r) :
  S.radial l k r =
      S.waveCos l k * PhyslibColdAtoms.Scattering.freeS l (k * r) +
        S.waveSin l k * PhyslibColdAtoms.Scattering.freeC l (k * r) ∧
    S.radialSlope l k r =
      k *
        (S.waveCos l k * PhyslibColdAtoms.Scattering.freeS' l (k * r) +
          S.waveSin l k * PhyslibColdAtoms.Scattering.freeC' l (k * r))
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.waveCos_sq_add_pos`

The outside wave is never zero.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.waveCos_sq_add_pos
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) (l : ℕ) :
  0 < S.waveCos l k ^ 2 + S.waveSin l k ^ 2
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.phase_far`

**Far away** the wave is `C_l sin(kr - lπ/2) + D_l cos(kr - lπ/2)`: a shift of the phase by
`δ_l` with `tan δ_l = D_l/C_l`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.phase_far {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) (l : ℕ) (hk0 : 0 < k) :
  Filter.Tendsto
    (fun r =>
      S.radial l k r -
        (S.waveCos l k * Real.sin (k * r - ↑l * (Real.pi / 2)) +
          S.waveSin l k * Real.cos (k * r - ↑l * (Real.pi / 2))))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`
- `hk0 : 0 < k`

## C. The amplitude

### `PhyslibColdAtoms.Scattering.ShortRange.partialAmplitude`

**The partial amplitude** `f_l = (D/k)/(C - iD) = e^{iδ_l} sin δ_l/k`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.partialAmplitude (S : PhyslibColdAtoms.Scattering.ShortRange)
  (l : ℕ) (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def partialAmplitude (l : ℕ) (k : ℝ) : ℂ :=
  (S.waveSin l k / k : ℝ) / (S.waveCos l k - Complex.I * S.waveSin l k)
```

### `PhyslibColdAtoms.Scattering.ShortRange.norm_partialAmplitude_sq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.norm_partialAmplitude_sq
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ) (k : ℝ) :
  ‖S.partialAmplitude l k‖ ^ 2 = (S.waveSin l k / k) ^ 2 / (S.waveCos l k ^ 2 + S.waveSin l k ^ 2)
```

### `PhyslibColdAtoms.Scattering.ShortRange.im_partialAmplitude`

**The optical theorem of each wave**: `Im f_l = k|f_l|²`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.im_partialAmplitude
  (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) (l : ℕ) :
  (S.partialAmplitude l k).im = k * ‖S.partialAmplitude l k‖ ^ 2
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.norm_partialAmplitude_le`

`|f_l| ≤ |tan δ_l|/k`, in the form without a quotient.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.norm_partialAmplitude_le
  (S : PhyslibColdAtoms.Scattering.ShortRange) {l : ℕ} {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t)
  (hC : S.waveCos l k ≠ 0) (h : |S.waveSin l k| ≤ t * |S.waveCos l k|) :
  ‖S.partialAmplitude l k‖ ≤ t / k
```

Hypotheses:

- `hk : 0 < k`
- `ht : 0 ≤ t`
- `hC : S.waveCos l k ≠ 0`
- `h : |S.waveSin l k| ≤ t * |S.waveCos l k|`

## D. A bound that does not see the inside

### `PhyslibColdAtoms.Scattering.ShortRange.GrowsAtEdge`

The wave `l` **grows at the edge**: `R u_l'(R)/u_l(R) ≥ 1`, or `u_l(R) = 0` as at a hard core.
Written without a quotient.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.GrowsAtEdge (S : PhyslibColdAtoms.Scattering.ShortRange)
  (l : ℕ) (k : ℝ) : Prop
```

Definition:

```lean
def GrowsAtEdge (l : ℕ) (k : ℝ) : Prop :=
  S.radial l k S.range ^ 2 ≤ S.radial l k S.range * (S.range * S.radialSlope l k S.range)
```

### `PhyslibColdAtoms.Scattering.ShortRange.abs_waveSin_le`

**The phase shift of a wave that grows at the edge**, for `l + 1` in place of `l`:
`|tan δ_l| ≤ (kR)^{2l+1}/((2l+1)!!(2l-1)!!)` for `kR ≤ 1`. The potential does not occur.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.abs_waveSin_le (S : PhyslibColdAtoms.Scattering.ShortRange)
  {l : ℕ} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range) (hkR : k * S.range ≤ 1)
  (h : S.GrowsAtEdge (l + 1) k) :
  S.waveCos (l + 1) k ≠ 0 ∧
    |S.waveSin (l + 1) k| ≤
      (k * S.range) ^ (2 * l + 3) / (↑(2 * l + 3).doubleFactorial * ↑(2 * l + 1).doubleFactorial) *
        |S.waveCos (l + 1) k|
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `h : S.GrowsAtEdge (l + 1) k`

### `PhyslibColdAtoms.Scattering.ShortRange.norm_partialAmplitude_le_of_grows`

**The amplitude of a wave that grows at the edge.** For `l ≥ 1` (here `l + 1`) and `kR ≤ 1`,
`|f_l| ≤ (kR)^{2l+1}/((2l+1)!!(2l-1)!! k)`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.norm_partialAmplitude_le_of_grows
  (S : PhyslibColdAtoms.Scattering.ShortRange) {l : ℕ} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range)
  (hkR : k * S.range ≤ 1) (h : S.GrowsAtEdge (l + 1) k) :
  ‖S.partialAmplitude (l + 1) k‖ ≤
    (k * S.range) ^ (2 * l + 3) / (↑(2 * l + 3).doubleFactorial * ↑(2 * l + 1).doubleFactorial) / k
```

Hypotheses:

- `hk : 0 < k`
- `hR : 0 < S.range`
- `hkR : k * S.range ≤ 1`
- `h : S.GrowsAtEdge (l + 1) k`

## E. The p-wave again

### `PhyslibColdAtoms.Scattering.ShortRange.partialAmplitude_one`

For `l = 1` the general amplitude is that of `PWave`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.partialAmplitude_one
  (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) :
  S.partialAmplitude 1 k = S.pAmplitude k
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`
