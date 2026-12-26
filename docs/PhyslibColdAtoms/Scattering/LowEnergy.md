# Phase shift, amplitude and cross-section at low energy

Module `PhyslibColdAtoms.Scattering.LowEnergy`, source [`PhyslibColdAtoms/Scattering/LowEnergy.lean`](../../../PhyslibColdAtoms/Scattering/LowEnergy.lean).

## Overview

At wave number `k` the s-wave outside a short-range potential is `u ∝ sin(kr + δ)`. Written as an
incoming plane wave plus a scattered spherical wave it is `sin(kr)/k + f e^{ikr}`, which fixes the
amplitude `f`. At low energy everything is set by the scattering length `a`.

## Key results

* `u_eq_sin`, `phaseShift_unique` : the phase shift `δ(k)` exists and is unique up to multiples of
  `π`.
* `amplitude_wave`, `eq_amplitude` : the amplitude `f(k)` exists and is unique;
  `amplitude_eq_exp` : `f = e^{iδ} sin δ / k`; `amplitude_eq_inv` : `f = 1/(k cot δ - ik)`.
* `im_amplitude` : `Im f = k |f|²` (optical theorem for the s-wave); `crossSection_le` :
  `σ ≤ 4π/k²`.
* `tendsto_tan_phaseShift` : `tan δ / k → -a`; `tendsto_k_cot` : **`k cot δ → -1/a`**.
* `tendsto_amplitude`, `tendsto_crossSection` : **`f → -a` and `σ → 4πa²`** as `k → 0`;
  `tendsto_crossSection_bosons` : `8πa²` for two identical bosons.
* `tendsto_k_cot_resonance`, `tendsto_crossSection_resonance` : at a zero-energy resonance
  `k cot δ → 0` and `k²σ → 4π`, the largest value allowed.

### `PhyslibColdAtoms.Scattering.average_plane_wave`

The plane wave `e^{ikz}` averaged over directions is `sin(kr)/(kr)`: its s-wave part.

```lean
theorem PhyslibColdAtoms.Scattering.average_plane_wave {x : ℝ} (hx : x ≠ 0) :
  1 / 2 * ∫ (c : ℝ) in -1..1, Complex.exp (Complex.I * ↑x * ↑c) = ↑(Real.sin x / x)
```

Hypotheses:

- `hx : x ≠ 0`

## A. The phase shift

### `PhyslibColdAtoms.Scattering.ShortRange.sinPart`

`k` times the coefficient of `cos kr` in the outside wave.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.sinPart (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sinPart (k : ℝ) : ℝ :=
  k * S.u k S.range * Real.cos (k * S.range) - S.p k S.range * Real.sin (k * S.range)
```

### `PhyslibColdAtoms.Scattering.ShortRange.cosPart`

`k` times the coefficient of `sin kr` in the outside wave.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.cosPart (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cosPart (k : ℝ) : ℝ :=
  k * S.u k S.range * Real.sin (k * S.range) + S.p k S.range * Real.cos (k * S.range)
```

### `PhyslibColdAtoms.Scattering.ShortRange.k_mul_u`

The outside wave: `k u = C sin kr + S cos kr`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.k_mul_u (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ}
  (hk : k ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
  k * S.u k r = S.cosPart k * Real.sin (k * r) + S.sinPart k * Real.cos (k * r)
```

Hypotheses:

- `hk : k ≠ 0`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.sq_add_sq_eq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.sq_add_sq_eq (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : S.cosPart k ^ 2 + S.sinPart k ^ 2 = (k * S.u k S.range) ^ 2 + S.p k S.range ^ 2
```

### `PhyslibColdAtoms.Scattering.ShortRange.sq_add_sq_pos`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.sq_add_sq_pos (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) : 0 < S.cosPart k ^ 2 + S.sinPart k ^ 2
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.phaseShift`

**The s-wave phase shift** `δ(k)`, chosen in `(-π, π]`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.phaseShift (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def phaseShift (k : ℝ) : ℝ := Complex.arg ⟨S.cosPart k, S.sinPart k⟩
```

### `PhyslibColdAtoms.Scattering.ShortRange.outerNorm`

Size of the outside wave times `k`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.outerNorm (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def outerNorm (k : ℝ) : ℝ := ‖(⟨S.cosPart k, S.sinPart k⟩ : ℂ)‖
```

### `PhyslibColdAtoms.Scattering.ShortRange.outerNorm_sq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.outerNorm_sq (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : S.outerNorm k ^ 2 = S.cosPart k ^ 2 + S.sinPart k ^ 2
```

### `PhyslibColdAtoms.Scattering.ShortRange.outerNorm_pos`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.outerNorm_pos (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) : 0 < S.outerNorm k
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.outerNorm_mul_cos`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.outerNorm_mul_cos
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  S.outerNorm k * Real.cos (S.phaseShift k) = S.cosPart k
```

### `PhyslibColdAtoms.Scattering.ShortRange.outerNorm_mul_sin`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.outerNorm_mul_sin
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  S.outerNorm k * Real.sin (S.phaseShift k) = S.sinPart k
```

### `PhyslibColdAtoms.Scattering.ShortRange.u_eq_sin`

**Outside the range the wave is a shifted sine**: `u = A sin(kr + δ)` with `A ≠ 0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_eq_sin (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ}
  (hk : k ≠ 0) :
  S.outerNorm k / k ≠ 0 ∧
    ∀ (r : ℝ), S.range ≤ r → S.u k r = S.outerNorm k / k * Real.sin (k * r + S.phaseShift k)
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.coeffs_eq_zero`

Two numbers are fixed by the outside wave: if `A sin kr + B cos kr` vanishes for all large `r`,
then `A = B = 0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.coeffs_eq_zero {k : ℝ} (hk : k ≠ 0) (R : ℝ) {A B : ℂ}
  (h : ∀ (r : ℝ), R ≤ r → A * ↑(Real.sin (k * r)) + B * ↑(Real.cos (k * r)) = 0) : A = 0 ∧ B = 0
```

Hypotheses:

- `hk : k ≠ 0`
- `h : ∀ (r : ℝ), R ≤ r → A * ↑(Real.sin (k * r)) + B * ↑(Real.cos (k * r)) = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.phaseShift_unique`

**The phase shift is unique** up to a multiple of `π`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.phaseShift_unique
  (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ} (hk : k ≠ 0) {A «δ» : ℝ} (hA : A ≠ 0)
  (h : ∀ (r : ℝ), S.range ≤ r → S.u k r = A * Real.sin (k * r + «δ»)) :
  ∃ n, «δ» = S.phaseShift k + ↑n * Real.pi
```

Hypotheses:

- `hk : k ≠ 0`
- `hA : A ≠ 0`
- `h : ∀ (r : ℝ), S.range ≤ r → S.u k r = A * Real.sin (k * r + «δ»)`

## B. The amplitude

### `PhyslibColdAtoms.Scattering.ShortRange.jost`

`C - iS`, the factor between `k u` and the wave with a unit incoming plane wave.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.jost (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def jost (k : ℝ) : ℂ := S.cosPart k - Complex.I * S.sinPart k
```

### `PhyslibColdAtoms.Scattering.ShortRange.normSq_jost`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.normSq_jost (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : ‖S.jost k‖ ^ 2 = S.cosPart k ^ 2 + S.sinPart k ^ 2
```

### `PhyslibColdAtoms.Scattering.ShortRange.jost_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.jost_ne_zero (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) : S.jost k ≠ 0
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.amplitude`

**The s-wave scattering amplitude** `f(k)`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.amplitude (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def amplitude (k : ℝ) : ℂ := (S.sinPart k / k : ℝ) / S.jost k
```

### `PhyslibColdAtoms.Scattering.ShortRange.amplitude_wave`

Outside the range a multiple of the radial wave is `sin(kr)/k + f e^{ikr}`: divided by `r`, the
s-wave part of a plane wave plus a scattered spherical wave.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.amplitude_wave (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
  ↑(S.u k r) / S.jost k =
    ↑(Real.sin (k * r) / k) + S.amplitude k * Complex.exp (Complex.I * ↑(k * r))
```

Hypotheses:

- `hk : k ≠ 0`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.eq_amplitude`

**The amplitude is unique**: no other number turns a multiple of the radial wave into
`sin(kr)/k + f e^{ikr}` outside the range.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eq_amplitude (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) {N f : ℂ}
  (h :
    ∀ (r : ℝ),
      S.range ≤ r →
        N * ↑(S.u k r) = ↑(Real.sin (k * r) / k) + f * Complex.exp (Complex.I * ↑(k * r))) :
  f = S.amplitude k
```

Hypotheses:

- `hk : k ≠ 0`
- `h : ∀ (r : ℝ), S.range ≤ r → N * ↑(S.u k r) = ↑(Real.sin (k * r) / k) + f * Complex.exp (Complex.I * ↑(k * r))`

### `PhyslibColdAtoms.Scattering.ShortRange.jost_eq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.jost_eq (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : S.jost k = ↑(S.outerNorm k) * Complex.exp (-(Complex.I * ↑(S.phaseShift k)))
```

### `PhyslibColdAtoms.Scattering.ShortRange.amplitude_eq_exp`

`f = e^{iδ} sin δ / k`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.amplitude_eq_exp (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) :
  S.amplitude k = Complex.exp (Complex.I * ↑(S.phaseShift k)) * ↑(Real.sin (S.phaseShift k) / k)
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.amplitude_eq_inv`

`f = 1/(k cot δ - ik)`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.amplitude_eq_inv (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) (hs : S.sinPart k ≠ 0) :
  S.amplitude k = 1 / (↑(k * Real.cot (S.phaseShift k)) - Complex.I * ↑k)
```

Hypotheses:

- `hk : k ≠ 0`
- `hs : S.sinPart k ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.im_amplitude`

**Optical theorem** for the s-wave: `Im f = k |f|²`. No atoms are lost.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.im_amplitude (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) : (S.amplitude k).im = k * ‖S.amplitude k‖ ^ 2
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.crossSection`

**Total s-wave cross-section** `σ = 4π |f|²` of two distinguishable atoms.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.crossSection (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def crossSection (k : ℝ) : ℝ := 4 * Real.pi * ‖S.amplitude k‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.ShortRange.crossSectionBosons`

Cross-section of two identical bosons: the amplitudes for angles `θ` and `π - θ` add up, `2f`,
and only half of the directions are different: `σ = 2π |2f|² = 8π |f|²`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.crossSectionBosons
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def crossSectionBosons (k : ℝ) : ℝ := 2 * Real.pi * ‖2 * S.amplitude k‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.ShortRange.crossSectionBosons_eq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.crossSectionBosons_eq
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  S.crossSectionBosons k = 2 * S.crossSection k
```

### `PhyslibColdAtoms.Scattering.ShortRange.crossSection_eq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.crossSection_eq (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) :
  S.crossSection k = 4 * Real.pi * ((S.sinPart k / k) ^ 2 / (S.cosPart k ^ 2 + S.sinPart k ^ 2))
```

### `PhyslibColdAtoms.Scattering.ShortRange.crossSection_le`

**Unitarity bound**: `σ ≤ 4π/k²`, whatever the potential.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.crossSection_le (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) : S.crossSection k ≤ 4 * Real.pi / k ^ 2
```

Hypotheses:

- `hk : k ≠ 0`

## C. The limit of low energy

### `PhyslibColdAtoms.Scattering.ShortRange.exists_low_energy_bound`

Value and slope of the wave at a point move by at most `C k²` for `|k| ≤ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.exists_low_energy_bound
  (S : PhyslibColdAtoms.Scattering.ShortRange) {r : ℝ} (hr : S.core ≤ r) :
  ∃ C, ∀ (k : ℝ), |k| ≤ 1 → |S.u k r - S.u 0 r| + |S.p k r - S.p 0 r| ≤ k ^ 2 * C
```

Hypotheses:

- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_u_p`

Value and slope of the wave at a point are continuous in the wave number.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_u_p (S : PhyslibColdAtoms.Scattering.ShortRange)
  {r : ℝ} (hr : S.core ≤ r) : (Continuous fun k => S.u k r) ∧ Continuous fun k => S.p k r
```

Hypotheses:

- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_cosPart`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_cosPart
  (S : PhyslibColdAtoms.Scattering.ShortRange) : Continuous S.cosPart
```

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_sinPart`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_sinPart
  (S : PhyslibColdAtoms.Scattering.ShortRange) : Continuous S.sinPart
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_of_sq_bound`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_of_sq_bound {f : ℝ → ℝ} {l C : ℝ}
  (h : ∀ (k : ℝ), |k| ≤ 1 → |f k - l| ≤ k ^ 2 * C) : Filter.Tendsto f (nhds 0) (nhds l)
```

Hypotheses:

- `h : ∀ (k : ℝ), |k| ≤ 1 → |f k - l| ≤ k ^ 2 * C`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_u`

The wave at low energy tends to the zero-energy wave.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_u (S : PhyslibColdAtoms.Scattering.ShortRange)
  {r : ℝ} (hr : S.core ≤ r) : Filter.Tendsto (fun k => S.u k r) (nhds 0) (nhds (S.u 0 r))
```

Hypotheses:

- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_p`

So does its slope.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_p (S : PhyslibColdAtoms.Scattering.ShortRange)
  {r : ℝ} (hr : S.core ≤ r) : Filter.Tendsto (fun k => S.p k r) (nhds 0) (nhds (S.p 0 r))
```

Hypotheses:

- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_sin_mul_div`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_sin_mul_div (R : ℝ) :
  Filter.Tendsto (fun k => Real.sin (k * R) / k) (nhdsWithin 0 {0}ᶜ) (nhds R)
```

### `PhyslibColdAtoms.Scattering.ShortRange.cosPart_zero`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.cosPart_zero (S : PhyslibColdAtoms.Scattering.ShortRange) :
  S.cosPart 0 = S.p 0 S.range
```

### `PhyslibColdAtoms.Scattering.ShortRange.sinPart_zero`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.sinPart_zero (S : PhyslibColdAtoms.Scattering.ShortRange) :
  S.sinPart 0 = 0
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_cosPart`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_cosPart
  (S : PhyslibColdAtoms.Scattering.ShortRange) :
  Filter.Tendsto S.cosPart (nhds 0) (nhds (S.p 0 S.range))
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_sinPart`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_sinPart
  (S : PhyslibColdAtoms.Scattering.ShortRange) :
  Filter.Tendsto S.sinPart (nhdsWithin 0 {0}ᶜ) (nhds 0)
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_sinPart_div`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_sinPart_div
  (S : PhyslibColdAtoms.Scattering.ShortRange) :
  Filter.Tendsto (fun k => S.sinPart k / k) (nhdsWithin 0 {0}ᶜ)
    (nhds (S.u 0 S.range - S.p 0 S.range * S.range))
```

### `PhyslibColdAtoms.Scattering.ShortRange.sub_eq_neg_mul`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.sub_eq_neg_mul (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hp : S.p 0 S.range ≠ 0) :
  S.u 0 S.range - S.p 0 S.range * S.range = -(S.p 0 S.range * S.scatteringLength)
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_tan_phaseShift`

`tan δ / k → -a`: at low energy the phase shift is `-ka`, up to a multiple of `π`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_tan_phaseShift
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) :
  Filter.Tendsto (fun k => Real.tan (S.phaseShift k) / k) (nhdsWithin 0 {0}ᶜ)
    (nhds (-S.scatteringLength))
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_k_cot_aux`

`k cot δ` tends to `u'(R)/(u(R) - R u'(R))`, with `u` the zero-energy wave.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_k_cot_aux
  (S : PhyslibColdAtoms.Scattering.ShortRange) (h0 : S.u 0 S.range - S.p 0 S.range * S.range ≠ 0) :
  Filter.Tendsto (fun k => k * Real.cot (S.phaseShift k)) (nhdsWithin 0 {0}ᶜ)
    (nhds (S.p 0 S.range / (S.u 0 S.range - S.p 0 S.range * S.range)))
```

Hypotheses:

- `h0 : S.u 0 S.range - S.p 0 S.range * S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_k_cot`

**`k cot δ → -1/a`** as `k → 0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_k_cot (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hp : S.p 0 S.range ≠ 0) (ha : S.scatteringLength ≠ 0) :
  Filter.Tendsto (fun k => k * Real.cot (S.phaseShift k)) (nhdsWithin 0 {0}ᶜ)
    (nhds (-1 / S.scatteringLength))
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `ha : S.scatteringLength ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_k_cot_resonance`

At a zero-energy resonance `k cot δ → 0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_k_cot_resonance
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range = 0) :
  Filter.Tendsto (fun k => k * Real.cot (S.phaseShift k)) (nhdsWithin 0 {0}ᶜ) (nhds 0)
```

Hypotheses:

- `hp : S.p 0 S.range = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_jost`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_jost (S : PhyslibColdAtoms.Scattering.ShortRange) :
  Filter.Tendsto S.jost (nhdsWithin 0 {0}ᶜ) (nhds ↑(S.p 0 S.range))
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_amplitude`

**`f → -a`** as `k → 0`: at low energy the amplitude is one real number, the same for every
potential with the same scattering length.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_amplitude
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) :
  Filter.Tendsto S.amplitude (nhdsWithin 0 {0}ᶜ) (nhds ↑(-S.scatteringLength))
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection`

**`σ → 4πa²`** as `k → 0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) :
  Filter.Tendsto S.crossSection (nhdsWithin 0 {0}ᶜ) (nhds (4 * Real.pi * S.scatteringLength ^ 2))
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_bosons`

`σ → 8πa²` for two identical bosons.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_bosons
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) :
  Filter.Tendsto S.crossSectionBosons (nhdsWithin 0 {0}ᶜ)
    (nhds (8 * Real.pi * S.scatteringLength ^ 2))
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_resonance`

**At a resonance** the cross-section reaches the unitarity bound: `k²σ → 4π`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_resonance
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range = 0) :
  Filter.Tendsto (fun k => k ^ 2 * S.crossSection k) (nhdsWithin 0 {0}ᶜ) (nhds (4 * Real.pi))
```

Hypotheses:

- `hp : S.p 0 S.range = 0`
